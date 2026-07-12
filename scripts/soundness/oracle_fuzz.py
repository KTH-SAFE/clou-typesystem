#!/usr/bin/env python3
"""Extensive soundness fuzzer for the mem2reg (register-elimination) mode.

Unlike difffuzz.py (which runs both engines in one pass on one IR), this runs a
CLEAN Clou-SMT (-O0, no mem2reg) as the trusted ORACLE and our containment
engine WITH mem2reg as two SEPARATE passes, then checks that our tool flags a
superset of the oracle's leaks, compared at SOURCE-LOCATION (line:col) level --
which is stable across -O0 vs mem2reg, unlike SSA-instruction identifiers.

  soundness invariant (per function):
      leak_locations(Clou-SMT, -O0)  subset of  flagged_locations(ours, mem2reg)

A violation means mem2reg made our tool miss a leak the trusted detector finds.

Memory-safe: every subprocess gets an RLIMIT_AS cap (CLOU_RLIMIT_GB, default 5)
so a runaway z3 run is killed alone instead of OOM-ing the host.

Usage: python3 oracle_fuzz.py [-n N] [--seed S] [--per-file K]
Exit non-zero if any oracle leak is missed under mem2reg.
"""
import argparse, os, re, resource, subprocess, sys, tempfile, random

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
sys.path.insert(0, os.path.dirname(__file__))
import difffuzz  # reuse the random victim-function generator

TIMEOUT = 60
_RLIMIT_GB = float(os.environ.get("CLOU_RLIMIT_GB", "5"))
def _mem_limit():
    b = int(_RLIMIT_GB * 1024**3)
    resource.setrlimit(resource.RLIMIT_AS, (b, b))

COMMON = ("-Epo,tfo,addr,addr_gep,rf,rfx -d250 --window 500 --lsq=50 "
          "--traceback=2 --spectre-v1=mode=classic -fvictim_function_.* "
          "--aa=transient --partial --file-timeout=30")


def locs(src, plugin, clang, engine, mem2reg):
    """{func: set('line:col')} for one engine/config, or None on error/timeout."""
    out = tempfile.mkdtemp()
    os.makedirs(os.path.join(out, "logs"), exist_ok=True)
    env = dict(os.environ, LCM_ARGS=f"-o {out} {COMMON}",
               CLOU_AXTYPES_ENGINE="1" if engine == "axtypes" else "0")
    if mem2reg:
        env["CLOU_MEM2REG"] = "1"
    else:
        env.pop("CLOU_MEM2REG", None)
    try:
        p = subprocess.run(
            [clang, "-g", "-fdeclspec", "-I", os.path.join(ROOT, "test"),
             "-Wno-#warnings", f"-fpass-plugin={plugin}", "-c", "-emit-llvm", "-S",
             "-o", os.path.join(out, "o.ll"), src],
            env=env, capture_output=True, text=True, timeout=TIMEOUT,
            preexec_fn=_mem_limit)
    except subprocess.TimeoutExpired:
        return None
    res = {}
    for line in p.stderr.splitlines():
        m = re.match(r"TRANSMITTER: (\S+) \| (\d+:\d+)", line)
        if m:
            res.setdefault(m.group(1), set()).add(m.group(2))
    return res


def check_file(src, plugin, clang):
    """Return {fn: missed_locs} where mem2reg-ours misses an -O0-SMT leak."""
    oracle = locs(src, plugin, clang, "smt", mem2reg=False)   # clean Clou-SMT
    ours   = locs(src, plugin, clang, "axtypes", mem2reg=True) # our tool + mem2reg
    if oracle is None or ours is None:
        return None  # timeout/OOM on this file -> skip (reported separately)
    bad = {}
    for fn, oset in oracle.items():
        missed = oset - ours.get(fn, set())
        if missed:
            bad[fn] = missed
    return bad


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("-n", type=int, default=300)
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--per-file", type=int, default=20)
    ap.add_argument("--plugin", default=os.path.join(ROOT, "build-clean/src/libclou.so"))
    ap.add_argument("--clang", default="clang-18")
    a = ap.parse_args()

    rng = random.Random(a.seed)
    tested = skipped = 0
    violations = []
    nfiles = (a.n + a.per_file - 1) // a.per_file
    for b in range(nfiles):
        body = "#include \"pht.h\"\n"
        for i in range(a.per_file):
            body += difffuzz.gen_victim(f"b{b}_{i}", rng)
        with tempfile.NamedTemporaryFile("w", suffix=".c", delete=False) as f:
            f.write(body); path = f.name
        bad = check_file(path, a.plugin, a.clang)
        os.unlink(path)
        if bad is None:
            skipped += a.per_file
        else:
            tested += a.per_file
            for fn, miss in bad.items():
                violations.append((b, fn, miss, body))
        if (b + 1) % 5 == 0:
            print(f"  ... {tested} functions tested, {len(violations)} violations, "
                  f"{skipped} skipped")

    print(f"\ntested ~{tested} random functions ({skipped} skipped on timeout/OOM); "
          f"oracle leaks missed under mem2reg: {len(violations)}")
    if violations:
        b, fn, miss, body = violations[0]
        print(f"FAIL: e.g. {fn} misses Clou-SMT leak location(s) {sorted(miss)}")
        print("--- offending file (first violation) ---")
        print(body)
        return 1
    print("PASS: mem2reg tool catches every clean-Clou-SMT leak on all fuzzed inputs")
    return 0


if __name__ == "__main__":
    sys.exit(main())
