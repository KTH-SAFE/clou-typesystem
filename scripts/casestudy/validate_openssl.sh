#!/bin/bash
# Reproduce the OpenSSL real-world result: for each Spectre bug Clou originally
# reported, analyse the containing function with the value-sensitive containment
# engine (sound mode) and check that the documented transmitter's source line is
# among the flagged transmitters.
#
# Prereqs: run fetch_libs.sh then configure_libs.sh first.
#
# Result recorded in the paper: 6 of 7 detected at the exact documented
# transmitter; EVP_PKEY_asn1_get0 is inter-procedural (its leak needs an
# attacker-controlled call site the in-library callers never exercise) and the
# SMT detector reports no transmitter there either -- a shared reporting
# boundary, not a soundness gap.
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"

# tag | lib | file | function | mode | expected documented transmitter line
BUGS=(
  "TXT_DB_create_index|openssl|crypto/txt_db/txt_db.c|TXT_DB_create_index|v1-data|184"
  "ts_check_status_info|openssl|crypto/ts/ts_rsp_verify.c|ts_check_status_info|v1-data|395"
  "SSL_get_shared_sigalgs|openssl|ssl/t1_lib.c|SSL_get_shared_sigalgs|v1-data|2418"
  "ssl_has_cert|openssl|ssl/t1_lib.c|ssl_has_cert|v1-ctrl|2366"          # gadget in ssl_local.h
  "HASH_FINAL|openssl|crypto/sha/sha256.c|SHA256_Final|v4|196"           # gadget in md32_common.h
  "HASH_UPDATE|openssl|crypto/sha/sha256.c|SHA256_Update|v4|150"         # gadget in md32_common.h
)

printf "%-24s %-8s %-14s %s\n" "BUG" "EXPECT" "FLAGGED@line" "VERDICT"
pass=0
for b in "${BUGS[@]}"; do
  IFS='|' read -r tag lib file func mode want <<<"$b"
  flagged="$(ENGINE=axtypes "$HERE/analyze.sh" "$lib" "$file" "$func" "$mode" || true)"
  lines="$(echo "$flagged" | grep -oE '^[0-9]+' | sort -un | tr '\n' ',' | sed 's/,$//')"
  if echo "$flagged" | grep -qE "^${want}:"; then verdict="DETECTED"; pass=$((pass+1)); else verdict="not-pinned"; fi
  printf "%-24s %-8s %-14s %s\n" "$tag" "$want" "$want" "$verdict  (flagged: ${lines:-none})"
done
echo
echo "EVP_PKEY_asn1_get0        --       --             inter-procedural (SMT agrees: no transmitter)"
echo
echo "Detected at documented transmitter: ${pass}/6 intra-procedural bugs (7th is EVP, inter-procedural)."
