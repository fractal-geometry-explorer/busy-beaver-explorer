"""Write lean/WallRun.lean, lean/WallRunFar.lean and lean/check_far.sh for the machines of family F05: the proved lazy
run of tools/lean/TM/WallBlocks.lean, carried over to each machine's own table and start state.

Three more machines (DETOUR) run the table 1RB0LC_0RC0RB_1LD0RE_0LE0LB_1LA1RF_0LD---, which WallBlocks.lean covers too.

usage: python3 gen_wallrun.py            all forty machines, and the three with the detour
       python3 gen_wallrun.py MACHINE    one machine
"""
import glob
import os
import re
import stat
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
HOLD = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, HERE)
import frames  # noqa: E402

FAR = 2000   # the exponent of the long run; its last visit has at least 0.71 times as many blocks (5 = 10^0.699, and the
             # last block grows like 5^k)

TEXT = '''import Machine
import TM.WallBlocks

/-!
# @M@: a long run without a halt, on lazy block lists

Written by `py/gen_wallrun.py` in the folder of 1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---; do not edit by hand.

This machine is the marker counter of `tools/lean/TM/WallBlocks.lean` @HOW@ (frame-A table `@FA@`), started in state @S@ (`step_wall`,
`init_wall`).  So a run of the lazy block lists there is a run of this machine (`bound_of_wall`).
`wall_kernel` is checked by Lean's kernel alone; `wall_native` uses `native_decide`, as does the long run in
`WallRunFar.lean`.
-/

namespace @NS@

open TM

@WV@

/-- Frame-A state to this machine's state. -/
def wsig : WB.St → St
@SIG@
/-- A frame-A configuration as a configuration of this machine@MIR@. -/
def wimg (c : Cfg WB.St) : Cfg St := @IMG@

theorem cons_head_tail' (s : Tape) : cons (s 0) (tail s) = s := by
  funext n; cases n <;> rfl

/-- One step of the machine is one step of the frame-A table. -/
theorem step_wall (c : Cfg WB.St) : TM.step trans (wimg c) = (TM.step (WB.trans wv) c).map wimg := by
  obtain ⟨l, r, q⟩ := c
  cases q <;> cases h : r 0 <;> simp [TM.step, wimg, trans, WB.trans, wv,@DET@ wsig, h@CHT@]

theorem steps_wall (n : Nat) (c : Cfg WB.St) :
    TM.steps trans n (wimg c) = (TM.steps (WB.trans wv) n c).map wimg := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    unfold TM.steps
    rw [step_wall]
    cases TM.step (WB.trans wv) c with
    | none => rfl
    | some c' => exact ih c'

/-- The run from blank tape is the image of the frame-A run from blank tape in state @S@. -/
theorem init_wall : wimg ⟨blank, blank, .@S@⟩ = init := by
@INIT@

/-- A bounded run of the lazy block lists is a bounded run of this machine. -/
theorem bound_of_wall {K N m f k : Nat} (h : WB.runs wv K N m f k (WB.start .@S@) = true) :
    ∃ c, steps N init = some c := by
  obtain ⟨d, hd⟩ := WB.bound h
  refine ⟨wimg d, ?_⟩
  rw [← init_wall]
  show TM.steps trans N _ = _
  rw [steps_wall]
  exact congrArg (Option.map wimg) hd

/-- **No halt in the first 10^@KER@ steps** from blank tape (kernel). -/
theorem wall_kernel : ∃ c, steps (10 ^ @KER@) init = some c :=
  bound_of_wall (K := 0) (m := 1000) (f := 100) (k := 100) (by decide +kernel)

/-- **No halt in the first 10^100 steps** from blank tape (`native_decide`). -/
theorem wall_native : ∃ c, steps (10 ^ 100) init = some c :=
  bound_of_wall (K := 60) (m := 10000) (f := 200) (k := 10000) (by native_decide)

end @NS@
'''

FARTEXT = '''import WallRun

/-!
# @M@: no halt in the first 10^@FAR@ steps

Written by `py/gen_wallrun.py` in the folder of 1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---; do not edit by hand.
The run of `WallRun.lean` taken further, checked by `check_wall_far.sh` with compiled code loaded (about @MIN@ minutes).
-/

namespace @NS@

theorem wall_far : ∃ c, steps (10 ^ @FAR@) init = some c :=
  bound_of_wall (K := @KFAR@) (m := 1000000) (f := 200) (k := 10 ^ 9) (by native_decide)

end @NS@
'''

SH = '''#!/bin/bash
# The long bounded run (WallRunFar.lean, about @MIN@ minutes), with compiled code loaded for native_decide.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean WallRun.lean" WallRunFar.lean
'''
KER = 12

# machine, frame, frame-A start state; the table with the detour E1 = 1RF, F0 = 0LD, D1 = 0LB
FADET = "1RB0LC_0RC0RB_1LD0RE_0LE0LB_1LA1RF_0LD---"
DETOUR = [("1RB0LC_0RC0RB_1LD0RE_0LE0LB_1LA1RF_0LD---", "A", "A"), ("1RB0LC_0RC0RE_1RD1LF_1LE0RA_0LA0LE_0RB---", "B", "C"),
          ("1RB1LF_1LC0RD_0LD0LC_1RE0LA_0RA0RC_0RE---", "G", "E")]
FARDET = 5000


def texts(machine):
    det = [(fr, FADET, st) for m, fr, st in DETOUR if m == machine]
    fr, fa, st = det[0] if det else frames.info(machine)
    far = FARDET if det else FAR
    ns = re.search(r"^namespace (H\d+)", open(os.path.join(HOLD, machine, "lean", "Machine.lean")).read(), re.M).group(1)
    cells = fa.split("_")
    d1, f0 = cells[3][3:], cells[5][:3]
    mp = frames.frame_map(fr)
    mir = fr != "A"
    if det:
        how = "with the detour: `E` on a 1 is `1RF`, and `F`\ncomes back on a 0"
        wv = "/-- The table with the detour. -/\ndef wv : WB.Var := .det"
    else:
        how = "with `D` writing %s on a 1 and `F` doing %s\non a 0" % (d1[0], f0)
        wv = "/-- The cell `D` writes on a 1, and `F` on a 0, in frame A. -/\ndef wv : WB.Var := ⟨%s, (%s, .%s, .%s)⟩" % (
            "true" if d1[0] == "1" else "false", "true" if f0[0] == "1" else "false", f0[1], f0[2])
    rep = {
        "M": machine, "FA": fa, "S": st, "NS": ns, "HOW": how, "WV": wv, "DET": " WB.Var.det," if det else "",
        "SIG": "".join("  | .%s => .%s\n" % (s, mp[s]) for s in frames.STATES),
        "MIR": ", its mirror image" if mir else "",
        "IMG": "⟨tail c.r, cons (c.r 0) c.l, wsig c.st⟩" if mir else "⟨c.l, c.r, wsig c.st⟩",
        "CHT": ", cons_head_tail'" if mir else "",
        "INIT": "  show (⟨blank, cons false blank, .A⟩ : Cfg St) = ⟨blank, blank, .A⟩\n  rw [cons_false_blank]" if mir else "  rfl",
        "KER": str(KER), "FAR": str(far), "KFAR": str(far * 71 // 100), "MIN": "20" if det else "two",
    }

    def fill(t):
        return re.sub(r"@([A-Z0-9]+)@", lambda m: rep[m.group(1)], t)
    return fill(TEXT), fill(FARTEXT), fill(SH)


def main(argv):
    for m in argv or [row[0] for row in frames.FAMILY + DETOUR]:
        d = os.path.join(HOLD, m, "lean")
        a, b, c = texts(m)
        open(os.path.join(d, "WallRun.lean"), "w").write(a)
        open(os.path.join(d, "WallRunFar.lean"), "w").write(b)
        sh = os.path.join(d, "check_wall_far.sh")
        open(sh, "w").write(c)
        os.chmod(sh, os.stat(sh).st_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)
        print(m)


if __name__ == "__main__":
    main(sys.argv[1:])
