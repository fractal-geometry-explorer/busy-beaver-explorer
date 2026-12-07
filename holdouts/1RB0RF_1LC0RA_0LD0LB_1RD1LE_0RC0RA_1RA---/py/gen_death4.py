"""Generate lean/Death4.lean: the deaths of walls that `Death.lean` to `Death3.lean` leave out, as the census of the
blank-tape run (`py/wall_census.py`) finds them in 1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RA---:

* the counter runs out while the first block is short: `death_` covers first block `m >= 10`; here the same three
  turns are proved for `m = a + 5` and for `m = 2, 3, 4` (`death_c{T}_{V}`); at `m = 1` and `m = 0` the death goes
  another way and is not covered;
* the first block runs out while the counter is 0 or 1: `death_first` needs a counter of at least 2; here the last
  pass is proved for counter 0 and 1 (`death_f{T}_{n}`).

Each for the three ways a wall is born (T = 0, p, t: first block 0, 1, 2; the enclosing zone frozen in pass L2, L3,
L4). The local turns are found by running the machine symbolically (`bbtools.symtm`), then proved with `symtm.prove`;
the zone's passes and glue are those of `Drift.lean`, `Glue.lean`, `WallCycle.lean` and `Death2.lean`. The dying
zone's right turns are hypotheses.

usage: python3 py/gen_death4.py lean/Death4.lean
"""
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', 'tools', 'py'))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from bbtools.symtm import prove, tokens, left_term, right_term, Config, run, TouchContext  # noqa: E402
from gen_cycle import S, m, lchain, rchain, ltoks  # noqa: E402
from gen_wallcycle import strip_unroll  # noqa: E402
from gen_birth import _strip_front  # noqa: E402

F21 = '(fun pq : Nat × Nat => (pq.1 + 2, pq.2 + 1))'
F11 = '(fun pq : Nat × Nat => (pq.1 + 1, pq.2 + 1))'
F12 = '(fun pq : Nat × Nat => (pq.1 + 1, pq.2 + 2))'
F14 = '(fun pq : Nat × Nat => (pq.1 + 1, pq.2 + 4))'
F03 = '(fun pq : Nat × Nat => (pq.1, pq.2 + 3))'
F46 = '(fun pq : Nat × Nat => (pq.1 + 4, pq.2 + 6))'
PULL = """  have pull : ∀ (x y : Bool) (n : Nat) (s : Tape), rep n [x, y] (cons x (cons y s)) = cons x (cons y (rep n [x, y] s)) :=
    fun x y n s => (rep_rotate n [x, y] [x, y] [x, y] rfl s).symm"""
s21, s23, s32, s34, s44 = S['R2L2'], S['L2R3'], S['R3L3'], S['L3R4'], S['R4L4']
S6 = '001010'
sp = ' '.join
E3s = 'W 1 0 0 1 0 1 (01)^b+1 0 0 1 0 1 0 1 0 1 0 1 0 1 (01)^a'

# counter death variants: name -> (block of the first block in the symbolic run, Lean term, uses a)
VARS = {'g': ('(10)^a+5', 'a + 5', True), '2': ('1 0 1 0', '2', False), '3': ('1 0 1 0 1 0', '3', False),
        '4': ('1 0 1 0 1 0 1 0', '4', False)}

# birth types: frozen pass, word of the frozen pass, the frozen tape in the run and in Lean
TYPES = {
    '0': dict(S=s21, after=s23, Wc='(01)^x 0', Wf='(01)^x+1 0 0', inner='inL_L2 A.reverse (K1 c d)',
              Wc_lean=lambda Y: f'W0 x ({Y})', Wp_lean=lambda Y: f'cons false (rep x [true, false] ({Y}))',
              Wf_lean=lambda Y: f'W0 (x + 1) ({Y})', unf='W0'),
    'p': dict(S=s32, after=s34, Wc='(10)^x+1', Wf='(10)^x+2 0', inner='inL_L3 A.reverse (K2 c d)',
              Wc_lean=lambda Y: f'W0p (x + 1) ({Y})', Wp_lean=lambda Y: f'rep (x + 1) [false, true] ({Y})',
              Wf_lean=lambda Y: f'W0p (x + 2) ({Y})', unf='W0p'),
    't': dict(S=s44, after='00', Wc='(01)^x 0', Wf='(01)^x+1 0 0', inner='inL_L4 A.reverse (K3 c d)',
              Wc_lean=lambda Y: f'W0 x ({Y})', Wp_lean=lambda Y: f'cons false (rep x [true, false] ({Y}))',
              Wf_lean=lambda Y: f'W0 (x + 1) ({Y})', unf='W0'),
}


def lt(s):
    return left_term(tokens(s))


def rt(s):
    return right_term(tokens(s))


def go(s):
    c = Config.parse(s)
    try:
        run(m, c, lambda c: False, max_moves=10 ** 6)
    except TouchContext:
        return c
    raise RuntimeError('no touch: ' + s)


def zone_turn(start, word):
    """A turn at the wall: run to the touch, return the end string and the left part without `word`."""
    c = go(start)
    st = 'ABCDEF'[c.state]
    left = ltoks(strip_unroll(c.left[1:], word))
    return f'W {left} {sp(word)} {st}> T', 'W ' + left, st


def through(start, after):
    """The last pass: runs through the dead wall to the context Y; returns the end string and the rest X (tokens
    after `0 after` on the right)."""
    c = go(start)
    r = list(c.right)
    r[0] = 0
    assert 'ABCDEF'[c.state] == 'B'
    rest = _strip_front(r, '0' + after)
    return 'Y B> ' + sp(map(str, r)), ltoks(rest)


def main(path):
    gens, defs, thms = [], [], []
    # counter death, zone side
    zone = {}
    for v, (blk, mterm, usea) in VARS.items():
        st1 = f'W 0 1 1 0 0 {blk} (01)^b+10 B> 0 {sp(s23)} T'
        e1, d1, x1 = zone_turn(st1, s32)
        assert x1 == 'F', (v, x1)
        gens.append(prove(m, f'cd1{v}_gen', st1, e1)[0])
        st2 = f'{d1} B> 0 {sp(S6)} T'
        e2, d2, x2 = zone_turn(st2, s21)
        assert x2 == 'A', (v, x2)
        gens.append(prove(m, f'cd2{v}_gen', st2, e2)[0])
        zone[v] = (d1, d2)
        ab = 'a b' if usea else 'b'
        abin = '(a b : Nat)' if usea else '(b : Nat)'
        args1 = ('a b' if usea else 'b')
        defs.append(f"""
def CD1{v} (W : Tape) {abin} : Tape := {lt(d1)}

def CD2{v} (W : Tape) {abin} : Tape := {lt(d2)}

theorem cd1{v} (W : Tape) {abin} (T : Tape) :
    ∃ k, steps k ⟨HZ0 (cons false W) 0 ({mterm}) (b + 10), cons false ({rchain(s23, 'T')}), .B⟩ = some ⟨U_R3 ({lchain(s32, f'CD1{v} W {ab}')}), T, .F⟩ := by
{PULL}
  have h := cd1{v}_gen {args1} W T
  simp only [HZ0, CD1{v}, U_R3, rep_zero, rep_succ, app_cons, app_nil, pull] at h ⊢
  exact ⟨_, h⟩

theorem cd2{v} (W : Tape) {abin} (T : Tape) :
    ∃ k, steps k ⟨CD1{v} W {ab}, cons false ({rchain(S6, 'T')}), .B⟩ = some ⟨U_R2 ({lchain(s21, f'CD2{v} W {ab}')}), T, .A⟩ := by
{PULL}
  have h := cd2{v}_gen {args1} W T
  simp only [CD1{v}, CD2{v}, U_R2, rep_succ, app_cons, app_nil, pull] at h ⊢
  exact ⟨_, h⟩
""")
    for k, t in TYPES.items():
        after = t['after']
        Y = lchain(t['S'], t['inner'])
        for v, (blk, mterm, usea) in VARS.items():
            d1, d2 = zone[v]
            st3 = d2.replace('W', 'Y ' + sp(t['S']) + ' ' + t['Wc'], 1) + f' B> 0 {sp(s23)} T'
            e3, X = through(st3, after)
            gens.append(prove(m, f'cd3{k}{v}_gen', st3, e3)[0])
            ab = 'a b' if usea else 'b'
            abin = '(a b : Nat)' if usea else '(b : Nat)'
            vs = sorted(set(['x', 'b'] + (['a'] if usea else [])))
            defs.append(f"""
def XC{k}{v} (x {'a ' if usea else ''}b : Nat) (T : Tape) : Tape := {rt(X)}

theorem cd3{k}{v} (x {'a ' if usea else ''}b : Nat) (Y T : Tape) :
    ∃ k, steps k ⟨CD2{v} ({t['Wp_lean'](lchain(t['S'], 'Y'))}) {ab}, cons false ({rchain(s23, 'T')}), .B⟩
      = some ⟨Y, cons false ({rchain(after, f"XC{k}{v} x {ab} T")}), .B⟩ := by
{PULL}
  have h := cd3{k}{v}_gen {' '.join(vs)} Y T
  simp only [CD2{v}, XC{k}{v}, rep_succ, app_cons, app_nil, pull] at h ⊢
  exact ⟨_, h⟩
""")
            WS2 = f'(ws.map {F21}).map {F11}'
            US = f'ws.map {F03}'
            T3 = f'inL_R3 ({US}) R3'
            Wst = t['Wc_lean'](Y)
            Wp = t['Wp_lean'](Y)
            Xc = f'XC{k}{v} x {ab} ({T3})'
            thms.append(f"""
/-- Death by counter, first block {mterm}, wall born from first block {dict(zip('0pt', '012'))[k]}. -/
theorem death_c{k}{v} (c d x {'a ' if usea else ''}b : Nat) (A ws : List (Nat × Nat)) (R0 R1 R2 R3 : Tape) (k1 k2 k3 : Nat)
    (h1 : ∀ t, steps k1 ⟨U_R2 ({lchain(s21, 't')}), R0, .A⟩ = some ⟨t, cons false ({rchain(s23, 'R1')}), .B⟩)
    (h2 : ∀ t, steps k2 ⟨U_R3 ({lchain(s32, 't')}), R1, .F⟩ = some ⟨t, cons false ({rchain(S6, 'R2')}), .B⟩)
    (h3 : ∀ t, steps k3 ⟨U_R2 ({lchain(s21, 't')}), R2, .A⟩ = some ⟨t, cons false ({rchain(s23, 'R3')}), .B⟩) :
    ∃ k, steps k ⟨U_R2 (HZ ({Wst}) 0 ({mterm}) (b + 10)), inL_R2 ({WS2}) R0, .A⟩ = some {tail_end(k, Xc)} := by
  have e1 := pass_R2 ({WS2}) (HZ ({Wst}) 0 ({mterm}) (b + 10)) R0
  rw [HZ, glueL_R2_L2 (ws.map {F21})] at e1
  have e2 := h1 (inL_L2 (ws.map {F21}).reverse (HZ0 ({Wst}) 0 ({mterm}) (b + 10)))
  have e3 := pass_L2 (ws.map {F21}).reverse (HZ0 ({Wst}) 0 ({mterm}) (b + 10)) ({rchain(s23, 'R1')})
  rw [glueL_L2_R3, List.reverse_reverse] at e3
  obtain ⟨k4, e4⟩ := cd1{v} ({Wp}) {ab} (inL_R3 (ws.map {F21}) R1)
  have e5 := pass_R3 (ws.map {F21}) ({lchain(s32, f'CD1{v} ({Wp}) {ab}')}) R1
  rw [glueL_R3_L3 ws] at e5
  have e6 := h2 (inL_L3 ws.reverse (CD1{v} ({Wp}) {ab}))
  have e7 := pass_L3 ws.reverse (CD1{v} ({Wp}) {ab}) ({rchain(S6, 'R2')})
  rw [glueL_L3_R2, List.map_reverse, List.reverse_reverse] at e7
  obtain ⟨k8, e8⟩ := cd2{v} ({Wp}) {ab} (inL_R2 (ws.map {F14}) R2)
  have q : ws.map {F14} = ({US}).map {F11} := by simp only [List.map_map, Function.comp_def]
  have e9 := pass_R2 (({US}).map {F11}) ({lchain(s21, f'CD2{v} ({Wp}) {ab}')}) R2
  rw [glueL_R2_L2 ({US}), ← q] at e9
  have e10 := h3 (inL_L2 ({US}).reverse (CD2{v} ({Wp}) {ab}))
  have e11 := pass_L2 ({US}).reverse (CD2{v} ({Wp}) {ab}) ({rchain(s23, 'R3')})
  rw [glueL_L2_R3, List.reverse_reverse] at e11
  obtain ⟨k12, e12⟩ := cd3{k}{v} x {ab} ({t['inner']}) ({T3})
{tail_steps(k, Xc)}
  exact ⟨_, steps_seq trans e1 (steps_seq trans e2 (steps_seq trans e3 (steps_seq trans e4
    (steps_seq trans e5 (steps_seq trans e6 (steps_seq trans e7 (steps_seq trans e8
    (steps_seq trans e9 (steps_seq trans e10 (steps_seq trans e11 (steps_seq trans e12
    (steps_seq trans e13 e14))))))))))))⟩
""")
        # first-block death with counter 0 or 1
        for n in (0, 1):
            st3 = E3s.replace('W', 'Y ' + sp(t['S']) + ' ' + t['Wf'] + (' 1 0' if n else ''), 1) + ' B> 0 0 0 T'
            e3, X = through(st3, after)
            gens.append(prove(m, f'fe3{k}{n}_gen', st3, e3)[0])
            defs.append(f"""
def XF{k}{n} (x b a : Nat) (T : Tape) : Tape := {rt(X)}

theorem fe3{k}{n} (x b a : Nat) (Y T : Tape) :
    ∃ k, steps k ⟨E3g (rep {n} [false, true] ({t['Wf_lean'](lchain(t['S'], 'Y'))})) b a, cons false (cons false (cons false T)), .B⟩
      = some ⟨Y, cons false ({rchain(after, f"XF{k}{n} x b a T")}), .B⟩ := by
{PULL}
  have h := fe3{k}{n}_gen a b x Y T
  simp only [E3g, XF{k}{n}, {t['unf']}, rep_zero, rep_succ, app_cons, app_nil, pull] at h ⊢
  exact ⟨_, h⟩
""")
            Wst = t['Wf_lean'](Y)
            Wfull = f'rep {n} [false, true] ({Wst})'
            YS = f"(a + 2, c' + 3) :: (rs.map {F11}).map {F12}"
            USf = f"(unrep c' rs).map {F11}"
            R1x = f"inL_R1 ((unrep c' rs).map {F46}) R3"
            Xf = f'XF{k}{n} x b a ({R1x})'
            thms.append(f"""
/-- Death when the first block runs out, counter {n}, wall born from first block {dict(zip('0pt', '012'))[k]}. -/
theorem death_f{k}{n} (c d x b a c' : Nat) (A rs : List (Nat × Nat)) (R0 R1 R2 R3 : Tape) (k1 k2 k3 : Nat)
    (h1 : ∀ t, steps k1 ⟨U_R2 ({lchain(s21, 't')}), R0, .A⟩ = some ⟨t, cons false ({rchain(s23, 'R1')}), .B⟩)
    (h2 : ∀ t, steps k2 ⟨U_D (rep (lastq c' rs + 1 + 2) [false, true] ({lchain(s32, 't')})), R1, .A⟩ = some ⟨t, cons false ({rchain(s34, 'R2')}), .B⟩)
    (h3 : ∀ t, steps k3 ⟨U_R4 ({lchain(s44, 't')}), R2, .A⟩ = some ⟨t, cons false (cons false (cons false (R3))), .B⟩) :
    ∃ k, steps k ⟨U_R2 (HZ ({Wst}) {n} 0 (b + 3)), inL_R2 (({YS}).map {F11}) R0, .A⟩ = some {tail_end(k, Xf)} := by
  have e1 := pass_R2 (({YS}).map {F11}) (HZ ({Wst}) {n} 0 (b + 3)) R0
  rw [HZ, glueL_R2_L2 ({YS})] at e1
  have e2 := h1 (inL_L2 ({YS}).reverse (HZ0 ({Wst}) {n} 0 (b + 3)))
  have e3 := pass_L2 ({YS}).reverse (HZ0 ({Wst}) {n} 0 (b + 3)) ({rchain(s23, 'R1')})
  rw [glueL_L2_R3, List.reverse_reverse] at e3
  obtain ⟨k4, e4⟩ := ge1 ({Wfull}) b (inL_R3 ({YS}) R1)
  obtain ⟨k5, e5⟩ := pass_D ({YS}) (Z1g ({Wfull}) b) R1
  simp only [outL_D] at e5
  rw [oDg, glueD (rs.map {F11}) (c' + 1), unrep_map, lastq_map] at e5
  have e6 := h2 (inL_L3 ({USf}).reverse (E2g ({Wfull}) b a))
  have e7 := pass_L3 ({USf}).reverse (E2g ({Wfull}) b a) ({rchain(s34, 'R2')})
  rw [glueL_L3_R4, List.reverse_reverse] at e7
  obtain ⟨k8, e8⟩ := ge2 ({Wfull}) b a (inL_R4 ({USf}) R2)
  have e9 := pass_R4 ({USf}) ({lchain(s44, f'E3g ({Wfull}) b a')}) R2
  rw [glueL_R4_L4 (unrep c' rs)] at e9
  have e10 := h3 (inL_L4 (unrep c' rs).reverse (E3g ({Wfull}) b a))
  have e11 := pass_L4 (unrep c' rs).reverse (E3g ({Wfull}) b a) (cons false (cons false (R3)))
  rw [glueL_L4_R1, List.map_reverse, List.reverse_reverse] at e11
  obtain ⟨k12, e12⟩ := fe3{k}{n} x b a ({t['inner']}) ({R1x})
{tail_steps(k, Xf)}
  exact ⟨_, steps_seq trans e1 (steps_seq trans e2 (steps_seq trans e3 (steps_seq trans e4
    (steps_seq trans e5 (steps_seq trans e6 (steps_seq trans e7 (steps_seq trans e8
    (steps_seq trans e9 (steps_seq trans e10 (steps_seq trans e11 (steps_seq trans e12
    (steps_seq trans e13 e14))))))))))))⟩
""")
    head = """import Cycle
import WallCycle
import Birth
import Death
import Death2
import Death3

/-!
# The remaining deaths of walls that the blank-tape run shows

Generated by `py/gen_death4.py` (`python3 py/gen_death4.py lean/Death4.lean`); do not edit by hand.

`death`, `death_p` and `death_t` cover a wall whose counter runs out while its first block is at least 10;
`death_first`, `death_first_p` and `death_first_t` one whose first block runs out while its counter is at least 2.
The census of the blank-tape run (`py/wall_census.py`) also shows a counter running out with first block 6, 4 or 2
and a first block running out with counter 1. Here:

* `death_c{T}{V}`: the counter runs out with first block `a + 5` (V = g) or 2, 3, 4 (V = 2, 3, 4): the same three
  turns at the wall as in `death`, then the last pass runs through;
* `death_f{T}{n}`: the first block runs out with counter `n` = 0 or 1: the same lap as `death_first`, with the last
  pass through a shorter counter.

T = 0, p, t is how the wall was born (first block 0, 1, 2), which decides the enclosing zone's frozen pass (L2, L3,
L4) and so where the last pass ends: at the start of pass R3, R4 or R1 of the enclosing zone. The dying zone's right
turns are hypotheses. A counter running out with first block 1 or 0 goes another way and is not covered.
-/

namespace H118323
open TM

"""
    with open(path, 'w') as f:
        f.write(head + '\n'.join(gens) + '\n' + ''.join(defs) + ''.join(thms) + '\nend H118323\n')


def tail_end(k, X):
    if k == '0':
        return f"⟨U_R3 ({lchain(s32, 'K2 c d')}), inL_R3 A ({X}), .F⟩"
    if k == 'p':
        return f"⟨U_R4 ({lchain(s44, 'K3 c d')}), inL_R4 A ({X}), .A⟩"
    return f"⟨U_R1 (K4 c d), inL_R1 (A.map {F46}) ({X}), .B⟩"


def tail_steps(k, X):
    if k == '0':
        return f"""  have e13 := pass_L2 A.reverse (K1 c d) ({rchain(s23, X)})
  rw [glueL_L2_R3 A.reverse, List.reverse_reverse] at e13
  obtain ⟨k14, e14⟩ := lturn1 c d (inL_R3 A ({X}))"""
    if k == 'p':
        return f"""  have e13 := pass_L3 A.reverse (K2 c d) ({rchain(s34, X)})
  rw [glueL_L3_R4 A.reverse, List.reverse_reverse] at e13
  obtain ⟨k14, e14⟩ := lturn2 c d (inL_R4 A ({X}))"""
    return f"""  have e13 := pass_L4 A.reverse (K3 c d) (cons false (cons false ({X})))
  rw [glueL_L4_R1 A.reverse, List.map_reverse, List.reverse_reverse] at e13
  obtain ⟨k14, e14⟩ := lturn3 c d (inL_R1 (A.map {F46}) ({X}))"""


if __name__ == '__main__':
    main(sys.argv[1])
