#!/bin/bash
# The run from blank tape through loop 4 (RunLoops.lean).  The 14 chain files Run00.lean ... Run13.lean are generated,
# not committed: trace the run (c/run_trace.cpp, about a minute), write the chain (py/run_chain.py, about 6 minutes),
# then check everything (about 45 minutes, one core, a few GB of memory).  LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
T=$(mktemp -d)
g++ -O2 -o "$T/run_trace" ../c/run_trace.cpp
"$T/run_trace" 8437000000 6 > "$T/tr.txt"
python3 ../py/run_chain.py "$T/tr.txt" . > /dev/null
rm -rf "$T"
../../../tools/lean/check.sh . Machine.lean Blank.lean BPieces.lean Blocks.lean VisitRules.lean MainLoop.lean Pass.lean Rounds.lean PassForm.lean Merge.lean AddBlock.lean RunLib.lean $(cat files.txt) RunLoops.lean
