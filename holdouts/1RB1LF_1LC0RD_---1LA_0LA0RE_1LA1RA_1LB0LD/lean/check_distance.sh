#!/bin/bash
# How far a halt is from the empty tail (HaltDistance.lean): kernel only, about 3 minutes, 2 GB.  Run check.sh first.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . HaltTable.lean HaltDistance.lean
