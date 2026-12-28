#!/bin/bash
# The long zone check: ZoneLong.lean (the zone table for R = 302, by native_decide), with compiled code loaded
# (tools/lean/check_native.sh).  usage: check_zone.sh
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Sea.lean SeaRun.lean Zones.lean ZoneRun.lean" ZoneLong.lean
