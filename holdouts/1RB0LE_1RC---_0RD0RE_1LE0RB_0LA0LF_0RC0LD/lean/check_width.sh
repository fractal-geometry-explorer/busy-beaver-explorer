#!/bin/bash
# The long run of Width.lean (WidthRunBig.lean, 10^6400 steps), with compiled code loaded for native_decide
# (tools/lean/check_native.sh).  Run check.sh first: it makes the certificate that the run rests on.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Rules.lean Exec.lean Pieces.lean Decode.lean ExecData.lean Data.lean OrbitCore.lean Width.lean" WidthRunBig.lean
