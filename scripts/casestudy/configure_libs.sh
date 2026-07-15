#!/bin/bash
# Configure the fetched OpenSSL / libsodium trees so their generated headers
# exist and individual translation units can be compiled through the Clou pass.
# We do NOT run a full `make`; the case study compiles only the handful of TUs
# that contain the bug functions (see analyze.sh / validate_openssl.sh).
set -euo pipefail

LCM_BUILD="${LCM_BUILD:-$(cd "$(dirname "${BASH_SOURCE[0]}")/../../build-clean" && pwd)}"

echo "[configure] OpenSSL"
cd "$LCM_BUILD/openssl"
./Configure CC=clang-18 CFLAGS="-g -O0" no-asm no-tests
make -j"$(nproc)" build_generated

echo "[configure] libsodium"
cd "$LCM_BUILD/libsodium-stable"
./configure --disable-asm CC=clang-18 \
  CPPFLAGS="-UHAVE_INLINE_ASM -UHAVE_EMMINTRIN_H -UHAVE_C_VARARRAYS -UHAVE_ALLOCA -g -Wno-cpp" \
  CFLAGS="-O0 -g"

echo "[configure] done"
