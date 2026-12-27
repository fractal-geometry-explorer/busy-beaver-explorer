#!/bin/bash
# The last step of the proof that the machine never halts (TailNever.lean): the search over 94 million claims by
# native_decide, with TailSearch.lean compiled (tools/lean/check_native.sh).  About 45 minutes on 4 cores, 4 GB.
# TailNever.lean is not in check.sh because of this.  Run check.sh first.
set -e
cd "$(dirname "$0")"
./check.sh > /dev/null
../../../tools/lean/check_native.sh . "TailSearch.lean" TailNever.lean
