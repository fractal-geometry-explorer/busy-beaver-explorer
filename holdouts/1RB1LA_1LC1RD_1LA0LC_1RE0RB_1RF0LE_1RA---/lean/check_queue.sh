#!/bin/bash
# Check the long run on the queue (QueueRun.lean) with compiled code loaded: about 2 minutes, 4.6 GB.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean RoundMap.lean RoundMapCheck.lean Queue.lean" QueueRun.lean
