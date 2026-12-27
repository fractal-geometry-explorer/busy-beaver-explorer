#!/bin/bash
# The long run (ListFar.lean, about 40 minutes), with compiled code loaded. The other files are checked by check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Blank.lean Halt.lean Rules.lean ListProg.lean Far.lean" ListFar.lean
