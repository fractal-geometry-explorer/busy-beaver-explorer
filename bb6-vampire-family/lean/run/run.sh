#!/bin/bash
# The full Lean proof that the three machines of the vampire family's orbit O2 halt:
#   1RB0LA_0RC0RB_1LD1LA_1LC1RE_1RF0RD_1LC---, 1RB0RE_1RC---_0RD0RC_1LE1LF_1LD1RA_1RC0LF,
#   1RB0RF_1LC---_1RD0LC_0RE0RD_1LF1LC_1LE1RA.
# usage: bb6-vampire-family/lean/run/run.sh smoke     # minutes: tests the setup (expects false after 2^28 passes)
#        bb6-vampire-family/lean/run/run.sh halt      # the long run: ~256 GB of memory, ~4 days on one core
# Needs Lean 4.34.0 (scripts/setup-lean.sh), a C compiler, and nothing else; run from anywhere in the repository.
set -e
MODE=${1:-smoke}
cd "$(dirname "$0")/.."
ROOT="$(cd ../.. && pwd)"
[ -f /etc/profile.d/lean.sh ] || bash "$ROOT/scripts/setup-lean.sh"
. /etc/profile.d/lean.sh
MODS="Core/Machine.lean Core/Rules.lean Core/Defs.lean Core/Ctx.lean"
for v in VLC VLA VRB; do MODS="$MODS $v/Machine.lean $v/Rules.lean $v/Map.lean"; done
MODS="$MODS $(ls Machines/*.lean | tr '\n' ' ') Orbits.lean"
MODS="$MODS Adic/Basic.lean Adic/Link.lean Adic/VLC.lean Adic/VLA.lean Adic/VRB.lean Adic/Machines.lean OrbitsAdic.lean"
case "$MODE" in
  smoke) FILE=run/Smoke.lean ;;
  halt)  FILE=run/Halt.lean ;;
  *) echo "usage: $0 smoke|halt"; exit 2 ;;
esac
set -o pipefail
echo "start $(date -u)  mode $MODE  memory: $(free -g | awk '/Mem/ {print $2}') GB"
if [ -x /usr/bin/time ]; then T="/usr/bin/time -v"; else T=""; fi
$T "$ROOT/tools/lean/check_native.sh" . "$MODS" "$FILE" 2>&1 | tee "run/$MODE.log"
echo "end $(date -u)"
