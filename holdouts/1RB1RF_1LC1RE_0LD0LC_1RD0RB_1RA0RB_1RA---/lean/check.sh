#!/bin/bash
# Check this machine's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Blank.lean Rules.lean Macro.lean Transients.lean Collide.lean Abstract.lean CollideQ.lean Full.lean Sim.lean Bound.lean XRules_1.lean XRules_2.lean XRules_3.lean XRules_4.lean XRules_5.lean XRules_6.lean XRules_7.lean XRules.lean XRules2_1.lean XRules2_2.lean XRules2_3.lean XRules2_4.lean XRules2_5.lean XRules2_6.lean XRules2_7.lean XRules2.lean XMap_1.lean XMap_2.lean XMap.lean XRace.lean Races.lean Cascade.lean Fuel.lean PowTac.lean RowsBase.lean RowsA0.lean RowsA1.lean RowsB0.lean RowsB1.lean RowsC0.lean RowsC1.lean RowsD0.lean RowsD1.lean RowsF0.lean RowsF1.lean RowsG00.lean RowsG10.lean RowsX.lean Step3a.lean Step3w.lean Step3x.lean Step3y.lean Long.lean RoundMap.lean Runs.lean Rounds.lean
