#!/bin/bash
# Check the long run (RoundLong.lean: 10^10000 steps without a halt) with compiled code loaded; about 3 minutes.
# LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Rounds.lean Letters.lean Gears.lean Counter.lean Ports.lean PortsGen.lean Safe.lean Timed.lean RoundRun.lean" RoundLong.lean
