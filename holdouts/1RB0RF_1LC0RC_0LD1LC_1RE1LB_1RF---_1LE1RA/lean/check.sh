#!/bin/bash
# Never.lean takes about a minute (native_decide on an automaton of 156,979 states).
# Check this machine's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Blank.lean Rules.lean Transfer.lean Transducers.lean Shield.lean ShieldProof.lean Sweeps.lean Words.lean Cert.lean Build.lean WallData.lean Never.lean
