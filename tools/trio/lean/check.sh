#!/bin/bash
# Check the proofs about the clock and about full blocks. Uses LEAN and LEANLIB as tools/lean/check.sh does.
cd "$(dirname "$0")" && exec bash ../../lean/check.sh "$PWD" FullBlock.lean Clock.lean Prefix3.lean Digits3.lean Block3.lean ZCount.lean Long4.lean Layers.lean Uni.lean Wipe.lean Compact.lean Runs.lean Width.lean Bound.lean Words.lean Behind.lean Digits.lean Pass.lean NewBlock.lean OpenRun.lean Lead.lean Passage.lean
