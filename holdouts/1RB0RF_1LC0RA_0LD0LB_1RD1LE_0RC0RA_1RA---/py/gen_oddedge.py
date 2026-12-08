"""Generate lean/OddEdge.lean: a wall born from a pair at -1 that is the last pair of a zone at the tape's right edge,
in 1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RA---.

In R2 form the zone's tape right of its pairs is the odd pair `(10)^(x+1) 1001 (01)^(y+5) 00101001 (01)^(q+2) 001010`
and then the tape's last blocks before blank tape, in one of three shapes (`ODR`, `ODR2`, `ODR1`):
`(10)^(e+4) (01)^(f+5)`, `(10)^2 (01)^(f+5)`, or `(10)^(e+4) 1`. The zone's two right turns there (after pass R2,
and after pass R3, where pass L3 turns at the odd pair) are found by running the machine symbolically
(`bbtools.symtm`) and proved with `symtm.prove`; there is no hypothesis on the right end. Composed with the first half
of `wall_cycle` (passes over any pairs `ws`), the zone's anchor `H W (n+1) (a+3) (b+1)` reaches the first anchor of a
new wall, whose zone is empty: what is right of it is `(10)^k 1` and blank tape, the right-edge shape of `wr2_gen`.

usage: python3 py/gen_oddedge.py lean/OddEdge.lean
"""
import os
import re
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', 'tools', 'py'))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from bbtools.symtm import prove, tokens, left_term, right_term, Config, run, TouchContext  # noqa: E402
from gen_cycle import S, m, lchain, rchain, ltoks  # noqa: E402

s21, s23, s32 = S['R2L2'], S['L2R3'], S['R3L3']
sp = ' '.join
ODD = '(10)^x+1 1 0 0 1 (01)^y+5 0 0 1 0 1 0 0 1 (01)^q+2 0 0 1 0 1 0'
# name suffix -> (tail, variables, new second block (symtm, Lean), right of the new anchor (symtm, Lean))
VARS = {
    '': ('(10)^e+4 (01)^f+5 0^inf', 'x y q e f', ('e+4', 'e + 4'), ('(10)^f+8 1 0^inf', 'rep (f + 8) [true, false] (cons true blank)')),
    '2': ('1 0 1 0 (01)^f+5 0^inf', 'x y q f', ('2', '2'), ('(10)^f+8 1 0^inf', 'rep (f + 8) [true, false] (cons true blank)')),
    '1': ('(10)^e+4 1 0^inf', 'x y q e', ('e+5', 'e + 5'), ('(10)^3 1 0^inf', 'rep 3 [true, false] (cons true blank)')),
}
F21 = '(fun pq : Nat × Nat => (pq.1 + 2, pq.2 + 1))'
F11 = '(fun pq : Nat × Nat => (pq.1 + 1, pq.2 + 1))'
F32 = '(fun pq : Nat × Nat => (pq.1 + 3, pq.2 + 2))'
ROT = """  have rot : ∀ (x y : Bool) (n : Nat) (t : Tape), cons x (rep n [y, x] t) = rep n [x, y] (cons x t) := by
    intro x y n t
    simpa using rep_rotate n [x] [y, x] [x, y] rfl t"""


def nsteps(text):
    return re.search(r'steps \((.*?)\) ⟨', text).group(1)


def gen_args(text, name):
    binders = text.split(name, 1)[1].split(':')[0]
    return [v for v in binders.replace('(', ' ').replace(')', ' ').split() if v not in ('t',)]


def variant(s, tail, vs, Bn, Rt):
    R0 = f'{ODD} {tail}'
    st1 = f't {sp(s21)} A> {R0}'
    c = Config.parse(st1)
    try:
        run(m, c, lambda c: False, max_moves=10 ** 7)
        raise RuntimeError('no touch')
    except TouchContext:
        pass
    assert 'ABCDEF'[c.state] == 'B'
    r = list(c.right)
    r[0] = 0
    R1 = ltoks(r)
    head = '0 ' + sp(s23) + ' '
    assert R1.startswith(head), R1
    R1 = R1[len(head):]
    g1, _ = prove(m, f'oe1{s}_gen', st1, f't B> {head}{R1}', count_first=True)
    st2 = f't {sp(s32)} F> {R1}'
    en2 = f't {sp(s32)} (10)^x 0 (10)^y+7 1 1 0 0 (10)^q+4 (01)^{Bn[0]} {sp(s21)} A> {Rt[0]}'
    g2, fin2 = prove(m, f'oe2{s}_gen', st2, en2, count_first=True)
    LE, RE = ltoks(fin2.left), ltoks(fin2.right)
    a1, a2 = ' '.join(gen_args(g1, f'oe1{s}_gen')), ' '.join(gen_args(g2, f'oe2{s}_gen'))
    return g1, g2, f"""
/-- The tape right of the zone's pairs: the odd pair, the last blocks, blank tape. -/
def ODR{s} ({vs} : Nat) : Tape := {right_term(tokens(R0))}

/-- What pass L2 leaves right of the zone's pairs after the right turn. -/
def OR1{s} ({vs} : Nat) : Tape := {right_term(tokens(R1))}

theorem oe1{s} ({vs} : Nat) : ∀ t, steps ({nsteps(g1)}) ⟨U_R2 ({lchain(s21, 't')}), ODR{s} {vs}, .A⟩
    = some ⟨t, cons false ({rchain(s23, f'OR1{s} {vs}')}), .B⟩ := by
  intro t
  have h := oe1{s}_gen {a1.replace('Nat Tape', '').replace('Nat', '').strip()} t
  simp only [ODR{s}, OR1{s}, U_R2] at h ⊢
  exact h

theorem oe2{s} ({vs} : Nat) (t : Tape) :
    ∃ k, steps k ⟨U_R3 ({lchain(s32, 't')}), OR1{s} {vs}, .F⟩
      = some ⟨U_R2 (HZ (OW x t) (y + 7) (q + 4) ({Bn[1]})), {Rt[1]}, .A⟩ := by
{ROT}
  have h := oe2{s}_gen {a2.replace('Nat Tape', '').replace('Nat', '').strip()} t
  simp only [OR1{s}, U_R3] at h ⊢
  have hz : U_R2 (HZ (OW x t) (y + 7) (q + 4) ({Bn[1]})) = {left_term(tokens(LE))} := by
    simp only [HZ, HZ0, OW, U_R2, rep_succ, rep_zero, app_cons, app_nil, rot]
  have hr : {Rt[1]} = {right_term(tokens(RE))} := by
    simp only [rep_succ, rep_zero, app_cons, app_nil, rot]
  rw [hz, hr]
  exact ⟨_, h⟩

/-- A wall born from the zone's last pair at -1, at the tape's right edge: from the zone's anchor to the new wall's
first anchor. -/
theorem odd_edge{s} (W : Tape) (n a b {vs} : Nat) (ws : List (Nat × Nat)) :
    ∃ k, steps k ⟨U_R2 (H W (n + 1) (a + 3) (b + 1)), inL_R2 (ws.map {F32}) (ODR{s} {vs}), .A⟩
      = some ⟨U_R2 (HZ (OW x (inL_L3 ws.reverse (KW1 W n a b))) (y + 7) (q + 4) ({Bn[1]})), {Rt[1]}, .A⟩ := by
  have e0 : ws.map {F32} = (ws.map {F21}).map {F11} := by
    simp only [List.map_map, Function.comp_def]
  rw [e0]
  have e1 := pass_R2 ((ws.map {F21}).map {F11}) (H W (n + 1) (a + 3) (b + 1)) (ODR{s} {vs})
  rw [H_KW0, glueL_R2_L2] at e1
  have e2 := oe1{s} {vs} (inL_L2 (ws.map {F21}).reverse (KW0 W n a b))
  have e3 := pass_L2 ((ws.map {F21}).reverse) (KW0 W n a b) ({rchain(s23, f'OR1{s} {vs}')})
  rw [glueL_L2_R3, List.reverse_reverse] at e3
  obtain ⟨k4, e4⟩ := wt1 W n a b (inL_R3 (ws.map {F21}) (OR1{s} {vs}))
  have e5 := pass_R3 (ws.map {F21}) ({lchain(s32, 'KW1 W n a b')}) (OR1{s} {vs})
  rw [glueL_R3_L3] at e5
  obtain ⟨k6, e6⟩ := oe2{s} {vs} (inL_L3 ws.reverse (KW1 W n a b))
  exact ⟨_, steps_seq trans e1 (steps_seq trans e2 (steps_seq trans e3 (steps_seq trans e4
    (steps_seq trans e5 e6))))⟩
"""


def main(path):
    gens, parts = [], []
    for s, (tail, vs, Bn, Rt) in VARS.items():
        g1, g2, p = variant(s, tail, vs, Bn, Rt)
        gens += [g1, g2]
        parts.append(p)
    Wn = f'cons false (rep x [false, true] ({lchain(s32, "t")}))'
    text = f"""import WallCycle
import Death

/-!
# A wall born from a pair at -1 at the tape's right edge

Generated by `py/gen_oddedge.py` (`python3 py/gen_oddedge.py lean/OddEdge.lean`); do not edit by hand.

When a zone's last pair is at -1 (the odd pair `(10)^(x+1) 1001 (01)^(y+5) 00101001 (01)^(q+2) 001010`) and only the
tape's last blocks follow before blank tape (`ODR`: `(10)^(e+4) (01)^(f+5)`; `ODR2`: `(10)^2 (01)^(f+5)`; `ODR1`:
`(10)^(e+4) 1`), the two right turns of the zone's next lap are proved without hypotheses (`oe1*`, `oe2*`): after
pass R2 the head comes back in pass L2 form, and after pass R3 pass L3 turns at the odd pair; the next start of pass
R2 is the first anchor of a new wall. `odd_edge*` composes them with the first half of `wall_cycle`: from the zone's
anchor `H W (n+1) (a+3) (b+1)` with any pairs `ws` to the new wall's first anchor `(y+7, q+4, B)`, whose frozen left
part is the old zone in pass L3 form; right of it is `(10)^k 1` and blank tape, the edge shape of `wr2_gen`. In the
blank-tape run this is the birth of 7 of the 20 walls born from a pair at -1 before step 2·10^10 (`odd_edge`:
20,361,884, 388,598,478 and 1,614,964,015, all three with first anchor (34, 6, 291), 319,349,532 and 1,920,088,621;
`odd_edge2`: 1,920,065,109; `odd_edge1`: 312,380,644). The other 13 have a pair right of the odd one (`OddIn.lean`).
-/

set_option linter.unusedSimpArgs false

namespace H118323
open TM

{chr(10).join(gens)}

/-- The frozen left part of the new wall. -/
def OW (x : Nat) (t : Tape) : Tape := {Wn}
{''.join(parts)}
end H118323
"""
    with open(path, 'w') as f:
        f.write(text)


if __name__ == '__main__':
    main(sys.argv[1])
