#!/bin/bash
# Check the proof about full blocks. Uses LEAN and LEANLIB as tools/lean/check.sh does.
cd "$(dirname "$0")" && exec bash ../../lean/check.sh "$PWD" FullBlock.lean
