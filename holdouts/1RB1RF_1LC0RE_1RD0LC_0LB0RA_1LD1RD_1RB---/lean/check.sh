#!/bin/bash
# Check this machine's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Blank.lean Rules.lean Counter.lean Counter2.lean Model.lean Charge.lean Charge2.lean \
  Frame.lean OldCharge.lean Budget.lean Fast.lean FastOk.lean Data49669.lean Ckpt49669.lean \
  Seg49669_1.lean Seg49669_2.lean Seg49669_3.lean Seg49669_4.lean Seg49669_5.lean Seg49669_6.lean Seg49669_7.lean \
  Seg49669_8.lean OldCharge49669.lean
