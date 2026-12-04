#!/bin/bash
# The long evaluation (Far2.lean: 30,000,000 events by native_decide, about 9 minutes), kept out of check.sh.
set -e
cd "$(dirname "$0")"
./check.sh
../../../tools/lean/check.sh . Machine.lean Blank.lean Rules.lean EventRules.lean Events.lean Far.lean Far2.lean
