# Leakage containment by typing

Code and proofs for *Leakage Containment by Typing* by Hamed Nemati.

The paper checks leakage containment with a type system over the execution
graphs of leakage containment models (LCMs), and shows that under its adequacy
assumptions containment gives speculative constant-time for a chosen observer.
This repository has the Isabelle/HOL development of that result and an
implementation of the type system as a detection engine in Clou, a Spectre
analyser for LLVM IR.

The tag `submitted-2026-10` is the version submitted for review. Since then the
engine keeps only the `rfx` pairs that can carry a value, and `mechanization/`
has one more theory, `LCM_Merged`. `docs/type-system.md` describes the current
behaviour.

## What is where

| Path | Contents |
|---|---|
| `mechanization/` | Isabelle/HOL session `LCM_Types`: the calculus, least typing, soundness and examples. See its README. |
| `src/axtypes/` | The type checker: event and observation typing, refinement, the containment check. |
| `src/aeg/axtypes_engine.cc` | Builds the typed graph from Clou's AEG, seeds it, discharges refinement facts and reports transmitters. |
| `tools/axtypes/` | The same calculus in Python, with unit tests. |
| `scripts/litmus-table.sh` | Kocher PHT and STL litmus suites, type engine against Clou's SMT detector. |
| `scripts/casestudy/` | The OpenSSL bugs and constant-time crypto. |
| `scripts/soundness/` | Mutation tests and differential fuzzing against the SMT detector. |
| `docs/type-system.md` | Options, seed policies, refinement and limits. |

The rest of the tree is Clou, ported from LLVM 12 to LLVM 18. It now loads into
clang as a new pass manager plugin (`-fpass-plugin`). Clou's own benchmark
scripts (`run-bench.sh`, `table.sh`) are unchanged and not used here.

## Building

You need LLVM/Clang 18. On Ubuntu 24.04:

    sudo apt install clang-18 llvm-18-dev libz3-dev libprotobuf-dev protobuf-compiler \
        libgoogle-perftools-dev libgdbm-dev libboost-dev cmake
    mkdir build-clean && cd build-clean
    CC=clang-18 CXX=clang++-18 cmake -DCMAKE_BUILD_TYPE=RelWithDebInfo \
        -DLLVM_DIR=/usr/lib/llvm-18/lib/cmake/llvm -DCMAKE_CXX_FLAGS="-fPIC" ..
    make -j$(nproc) clou mon axtypes_test

The pass ends up in `build-clean/src/libclou.so`, which is where the scripts
look for it. The `Dockerfile` installs the same packages on Ubuntu 24.04 if you
would rather work in a container.

The proofs need Isabelle2025-2. From the top of the repository:

    isabelle build -c -D mechanization

## Running it on a file

Clou runs inside clang and reads its options from `LCM_ARGS`. With
`CLOU_AXTYPES_ENGINE=1` the type engine does the detection; without it Clou's
SMT detector runs as before. From the top of the repository:

    CLOU_AXTYPES_ENGINE=1 \
    LCM_ARGS="-o out -Epo,tfo,addr,addr_gep,rf,rfx -d250 --window 500 --lsq=50 \
              --traceback=2 --aa=transient --partial \
              --spectre-v1=mode=classic -fvictim_function_.*" \
    clang-18 -g -fdeclspec -fpass-plugin=build-clean/src/libclou.so \
        -c -emit-llvm -S -o pht1.ll test/pht1.c

Every flagged access is printed on stderr as a `TRANSMITTER:` line with its
source line and column. For `test/pht1.c` that is the probe at 5:19. Clou also
leaves an empty file called `log` in the current directory.

`docs/type-system.md` covers the other switches: seed policies, register
elimination, refinement facts and the comparison options.

## Reproducing the results in the paper

Litmus suites, i.e., the PHT and STL rows of the comparison table:

    scripts/litmus-table.sh

The totals should read 14 transmitters for the SMT detector and 14 for the type
engine on PHT, 3 and 3 for PHT example 10 in control mode, and 16 and 32 on STL,
with no SMT location missed.

Constant-time crypto. tea, Poly1305 and the Salsa20 core should all come out
leak-free:

    scripts/casestudy/precision_crypto.sh

The OpenSSL bugs Clou found. This fetches OpenSSL and libsodium, so it needs
network access:

    export LCM_BUILD=$PWD/build-clean
    scripts/casestudy/fetch_libs.sh
    scripts/casestudy/configure_libs.sh
    scripts/casestudy/validate_openssl.sh

It should flag the documented transmitter of all seven bugs.
`scripts/casestudy/analyze.sh` runs either engine on a single function, see
`scripts/casestudy/README.md`.

Soundness tests against the SMT detector:

    python3 scripts/soundness/metamorphic.py
    python3 scripts/soundness/oracle_fuzz.py -n 1000 --seed 1
    python3 scripts/soundness/oracle_fuzz.py -n 500 --seed 1 --mode branch-predicate

The fuzzing numbers in the paper come from seeds 1 to 7 with 1000 functions in
address mode and seeds 1 to 4 with 500 functions in control mode. The fuzzers
keep a directory per run under `$TMPDIR`, so point it at a disk with some room
for long runs.

Unit tests:

    (cd build-clean && ctest)
    (cd tools/axtypes && PYTHONPATH=. python3 -m unittest discover -s tests)

## Clou

The analyser this work builds on is Clou, by Nicholas Mosier, Hanna Lachnitt,
Hamed Nemati and Caroline Trippel at Stanford University, described in
[Axiomatic Hardware-Software Contracts for Security](https://doi.org/10.1145/3470496.3527412)
(ISCA 2022). The original code is at <https://github.com/nmosier/clou>. Clou's
licence (BSD 3-Clause) is in `LICENSE`. If you use the Clou part of this
repository, please cite that paper as well.
