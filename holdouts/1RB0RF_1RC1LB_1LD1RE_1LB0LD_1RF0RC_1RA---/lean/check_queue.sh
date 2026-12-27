#!/bin/bash
# Check the long run on the queue (QueueRun.lean) with compiled code loaded: about 3 minutes and 7 GB.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Rebuild.lean Queue.lean" QueueRun.lean
