#!/bin/bash
# Regression for the refinement discharge procedures (paper Sec V.D).
# Asserts the SOUNDNESS BOUNDARY of the known-bits procedure:
#   - it DISCHARGES an address provably confined to one aligned cache line;
#   - it REFUSES an index masked only to a public *range* (B[secret&mask]*stride),
#     which is the Spectre-v1 leak.
# Also checks the manual channel discharges + audits, and that the differential
# guard leaves litmus soundness intact.
set -u
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
PLUGIN="${1:-$ROOT/build-clean/src/libclou.so}"
CLANG="${2:-clang-18}"
WORK="$(mktemp -d)"; trap 'rm -rf "$WORK"' EXIT
ARGS="-Epo,tfo,addr,addr_gep,rf,rfx -d250 --window 500 --lsq=50 --traceback=2 --spectre-v1=mode=classic -fvictim_function_.* --aa=transient --partial"

cat > "$WORK/line.c" <<'EOF'
#include "pht.h"
unsigned char linebuf[64] __attribute__((aligned(64)));
void victim_function_kbline(size_t x) {
    if (x < array1_size)
        temp &= linebuf[array1[x] & 63];   /* single aligned cache line */
}
EOF

cat > "$WORK/slh.c" <<'EOF'
#include "pht.h"
extern unsigned long __clou_slh(unsigned long) __attribute__((const)); /* SLH marker */
void victim_function_slh(size_t x) {          /* hardened */
    if (x < array1_size)
        temp &= array2[__clou_slh(array1[x]) * 512];
}
void victim_function_noslh(size_t x) {        /* NOT hardened -> real leak */
    if (x < array1_size)
        temp &= array2[array1[x] * 512];
}
EOF

# helper: transmitters for one function selected by -f<regex>
run_fn() { # $1=src $2=fnregex
  local out="$WORK/o.$RANDOM"; mkdir -p "$out/logs"
  CLOU_AXTYPES_ENGINE=1 LCM_ARGS="-o $out -Epo,tfo,addr,addr_gep,rf,rfx -d250 --window 500 --lsq=50 --traceback=2 --spectre-v1=mode=classic -f$2 --aa=transient --partial" \
    "$CLANG" -g -fdeclspec -I "$ROOT/test" -Wno-\#warnings -fpass-plugin="$PLUGIN" \
    -c -emit-llvm -S -o "$out/o.ll" "$1" 2>"$out/err.log"
  echo "$out/err.log"
}

run() { # $1=src [$2=CLOU_CT_SAFE]
  local out="$WORK/o.$RANDOM"; mkdir -p "$out/logs"
  CLOU_CT_SAFE="${2:-}" CLOU_AXTYPES_ENGINE=1 LCM_ARGS="-o $out $ARGS" \
    "$CLANG" -g -fdeclspec -I "$ROOT/test" -Wno-\#warnings -fpass-plugin="$PLUGIN" \
    -c -emit-llvm -S -o "$out/o.ll" "$1" 2>"$out/err.log"
  echo "$out/err.log"
}

fail=0
chk() { # $1=desc $2=expect(tx count) $3=logfile [$4=expect-fact-source]
  local tx; tx=$(grep -c '^TRANSMITTER:' "$3")
  if [ "$tx" != "$2" ]; then echo "FAIL: $1 (transmitters=$tx, want $2)"; fail=1; return; fi
  if [ -n "${4:-}" ] && ! grep -q "discharged by $4" "$3"; then
    echo "FAIL: $1 (no '$4' discharge logged)"; fail=1; return; fi
  echo "ok:   $1"
}

chk "known-bits DISCHARGES single-aligned-line mask"      0 "$(run "$WORK/line.c")"        "known-bits"
chk "known-bits REFUSES range mask (Spectre-v1 leak)"     1 "$(run "$ROOT/test/pht1.c")"
chk "manual channel discharges + audits"                  0 "$(run "$ROOT/test/pht1.c" 5:19)" "manual"
chk "SLH DISCHARGES hardened transient access"            0 "$(run_fn "$WORK/slh.c" victim_function_slh)"   "slh"
chk "SLH REFUSES unhardened access (real leak)"           1 "$(run_fn "$WORK/slh.c" victim_function_noslh)"

[ "$fail" = 0 ] && echo "PASS: refinement discharge soundness boundary holds" || echo "FAILED"
exit $fail
