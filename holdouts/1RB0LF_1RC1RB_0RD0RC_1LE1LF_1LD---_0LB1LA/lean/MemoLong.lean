import MemoRun

/-!
# 1RB0LF_1RC1RB_0RD0RC_1LE1LF_1LD---_0LB1LA: no halt in the first 10^5000 steps

About 8,300 phases of the fast run of `MemoRun.lean`, with exact integers. About 12 minutes with compiled code loaded
(`check_long.sh`), so this file is not in `check.sh`.
-/

namespace H116372.Memo

open TM

theorem blank_runs_long : ∃ c, steps (10 ^ 5000) init = some c := count_sound 25000 (by native_decide)

end H116372.Memo
