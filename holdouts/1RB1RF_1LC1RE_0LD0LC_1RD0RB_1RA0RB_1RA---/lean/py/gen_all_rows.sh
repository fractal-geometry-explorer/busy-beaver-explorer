#!/bin/bash
# Regenerate the per-arm fact files Rows*.lean from the pattern lines of XRace.lean's *_total lemmas.
# Statements: py/st/*.txt (T is the parity of the run of 2s: 0 for xg0*, 1 for xg1*). Run from the lean folder.
set -e
cd "$(dirname "$0")/.."
mk() { # FAM NARGS NAME STMT NEXTRA SEDEXPR OUT [NIMPL]
  (echo "import RowsBase"; echo "set_option linter.unusedSimpArgs false"; echo "set_option maxHeartbeats 0"
   echo "namespace H65140"; echo "open TM"; echo
   python3 py/gen_rows2.py $1 $2 $3 <(sed "$6" py/st/$4.txt) $5 $8; echo; echo "end H65140") > $7
}
for p in 0 1; do
  if [ $p = 0 ]; then T='s/ + T//g'; else T='s/ + T/ + 1/g'; fi
  mk xg${p}1A 3 xg${p}1A_rows ACD 1 "s/XF/xg${p}1A/; s/CJ/C = 1 :: List.replicate n 1 ∧ j = 2/; $T" RowsA$p.lean
  mk xg${p}1B 3 xg${p}1B_rows B 1 "s/XF/xg${p}1B/; $T" RowsB$p.lean
  mk xg${p}1C 3 xg${p}1C_rows ACD 1 "s/XF/xg${p}1C/; s/CJ/C = [] ∧ j = 4/; $T" RowsC$p.lean
  mk xg${p}1D 3 xg${p}1D_rows ACD 1 "s/XF/xg${p}1D/; s/CJ/C = 3 :: List.replicate n 1 ∧ j = 2/; $T" RowsD$p.lean
  mk xg${p}1F 3 xg${p}1F_rows F 1 "s/XF/xg${p}1F/; $T" RowsF$p.lean
  mk xg${p}0 2 xg${p}0_rows G0 1 "s/XF/xg${p}0/; $T" RowsG${p}0.lean
done
mk xanu 2 xanu_rows X 0 's/XX//' RowsX.lean 3
