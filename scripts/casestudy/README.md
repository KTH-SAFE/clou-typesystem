# Real-world case study: Clou's OpenSSL/libsodium Spectre bugs

This harness reproduces the paper's real-world evaluation: running the
value-sensitive containment engine on the Spectre v1/v4 vulnerabilities that Clou
originally discovered in OpenSSL (the [`nmosier/clou-bugs`](https://github.com/nmosier/clou-bugs)
corpus), on the same source revisions, and checking that our single linear typing
pass flags each documented transmitter.

## Running

```sh
export LCM_BUILD=$PWD/build-clean            # dir containing src/libclou.so
scripts/casestudy/fetch_libs.sh              # clone openssl @065121ff + libsodium 1.0.20
scripts/casestudy/configure_libs.sh          # generate headers (no full make)
scripts/casestudy/validate_openssl.sh        # analyze each bug, report detection
```

The fetched sources land under `$LCM_BUILD/{openssl,libsodium-stable}` and are
gitignored -- they are never committed.

## Result

| Bug | Function | Kind | Documented transmitter | Detected |
|---|---|---|---|---|
| `TXT_DB_create_index` | idem | v1 data | `db->index[field]` | yes |
| `ts_check_status_info` | idem | v1 data | tainted `status_text` deref | yes |
| `SSL_get_shared_sigalgs` | idem | v1 data | `s->shared_sigalgs[idx]` | yes |
| `ssl_has_cert` | idem | v1 ctrl | `s->cert->pkeys[idx]` | yes |
| `HASH_FINAL` | `SHA256_Final` | v4 sbb | `p[n] = 0x80` | yes |
| `HASH_UPDATE` | `SHA256_Update` | v4 sbb | `memcpy(p+n, ...)` | yes |
| `EVP_PKEY_asn1_get0` | via `asn1_find` | v1 data | caller derefs OOB read | inter-procedural |

**6 of 7** OpenSSL bugs are detected at the exact documented transmitter, each
typed `<L,H>` (architecturally public address, transiently secret-dependent),
with no solver query. `EVP_PKEY_asn1_get0` is inter-procedural: its leak requires
an attacker-controlled call site that the in-library callers (which iterate a
bounded loop counter) never exercise; the Clou SMT detector reports no
transmitter there either, so this is a shared reporting boundary, not a soundness
gap.

## Constant-time crypto (precision)

The same sound configuration that detects the bugs above reports **zero**
transmitters on constant-time crypto -- the "no false positives on CT code" half
of the evaluation:

```sh
scripts/casestudy/precision_crypto.sh
```

| Case | Function | Transmitters | Time |
|---|---|---|---|
| tea | `encipher` | 0 | <1 s |
| Poly1305 | `crypto_onetimeauth_poly1305_tweet` | 0 | ~1 s |
| Salsa20 (core) | `crypto_core_salsa20_tweet` | 0 | ~4 min |

Register elimination is what makes the Salsa20 core (2060 nodes, fully unrolled)
tractable at all -- without it the over-approximate `rf`/`rfx` graph build does
not terminate.  Salsa20/Poly1305 use the vendored public-domain TweetNaCl targets
in `crypto/` (see `crypto/NOTICE`); tea is `test/tea/` from the repo.

## Important: the invocation matters

Detection only works with Clou's case-study configuration:

```
--aa=transient --fast --batch --functions=<list> --callees  <spectre-mode>
```

Analysing a translation unit with a bare `-f<regex>` (and no
`--functions/--fast/--batch`) makes **both** the containment engine and the SMT
oracle report nothing on these functions -- that setup does not establish the
threat model, and the empty result is misleading.  `analyze.sh` encodes the
correct invocation; use it rather than calling the pass directly.

## Engine modes

`analyze.sh` runs the containment engine in its **sound** configuration
(`CLOU_AXTYPES_UNGATED=1`, register elimination on).  The default *gated* seed
policy is precision-optimised and misses bugs whose out-of-bounds index is not
itself attacker-tainted, so it must not be used for the soundness/detection
claim.  Set `ENGINE=smt` to run the Clou SMT detector as an oracle instead.

## Soundness

Detection here complements the differential fuzzer (`scripts/soundness/`), which
establishes the general soundness property: across thousands of random
Spectre-shaped functions, a clean Clou-SMT oracle finds no leak the containment
engine misses.
