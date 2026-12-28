#!/bin/bash
# The long run (SpanRun.lean, native_decide with compiled code loaded); some minutes. Not part of check.sh.
set -e
cd "$(dirname "$0")"
ulimit -s unlimited || true
../../../tools/lean/check_native.sh . "Machine.lean Span.lean" SpanRun.lean
