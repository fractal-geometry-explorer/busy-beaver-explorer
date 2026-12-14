"""A stalled 1110 that halts: the odd arrival with the budget running out in its one bad round, for all six R03
cursor-core machines.  Writes lean/StallHalt.lean into each of the six folders.

usage: python3 stallhalt.py lean [MACHINE...]    write and print the proofs (symtm), all six by default
       python3 stallhalt.py scan                 which odd arrivals k | a "0" 1 | 1 "110" T halt (tok.py rounds,
                                                 k = 0..7, a = 0..9, three tails), for each of the three tables

The odd arrival `m+2 | a "0" 1 | 1 "110" R` (py/oddarrival.py) makes `| 1 "1110"` three rounds later.  If the first
run is exactly 2 when it starts, the birth of the next cursor falls in the third round, the 1110 stays where it is,
and the new cursor is born in the first run with the rest of the run as its gap:

    E0 = 1RB   2 | a "0" 1 | 1 "110" T  ->  1 | a+5 "10" ..  ->  | a+7 "00" ..  ->  4 "1" a+5 | 1 "1110" T
    E0 = 1RD   2 | a "0" 1 | 1 "110" T  ->  ...                                  ->  3 "1" a+6 | 1 "1110" T
    E0 = 1LC   2 | a "0" 1 | 1 "110" T  ->  ...  ->  1 "110" a+7 | 1 "1110" T     ->  6 "1" a+5 | 1 "1110" T

(`stall_birth`).  The new cursor walks through the first run two pairs per double round (`first_two`, `walk`).  When
that gap is even (a odd for 1RB and 1LC, a even for 1RD) it reaches the separator as `"1" |`, crosses it, and meets
the stalled 1110 as `| 4 "0" 1 "1110"`: when T starts with a separator, that round halts (`stall_end`, the shape of
`collide_halt`).  Proved here for T = (| 1)^(k+1), the tail the run from blank tape keeps at the right end:

    stall_halts j k :  2 | 2j+1 "0" 1 | 1 "110" (| 1)^(k+1)  halts       (1RB, 1LC; 2j for 1RD)

So "the odd arrival cannot meet a stalled 1110" is not a local fact: the coincidence is a legal tape of the core and
halts.  What the run from blank tape has never shown is its two ingredients together: a stalled `"110"` directly before
a separator, and a budget of exactly 2 pairs at the start of an odd arrival.
"""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.join(HERE, '../../..')
sys.path.insert(0, os.path.join(ROOT, 'tools/py'))
sys.path.insert(0, HERE)
from core import MACH, ren

START = '0^inf A> (01)^2 00110 (01)^{a} 0 01 00110 01 110 {T}'
TAIL = '(0011001)^k+1 0^inf'
BIRTH = {  # E0: (a as a function of j, first run after the birth, gap after the birth = 2(j + G))
 '1RB': ('2*j+1', 4, 3),
 '1RD': ('2*j', 3, 3),
 '1LC': ('2*j+1', 6, 3),
}


def lean(m):
    from bbtools.symtm import prove, run, Config, Machine, cfg_term, Halted
    e0, st, ns = MACH[m]
    q = 'A' if st == 'A' else 'C'
    a, c, g = BIRTH[e0]
    s0 = START.format(a=a, T=TAIL)
    birth_end = f'0^inf A> (01)^{c} 1 (01)^2*j+{2 * g} 00110 01 1110 {TAIL}'
    out = []
    t, f = prove(m, 'stall_birth', ren(s0, st), ren(birth_end, st), rotate=True, max_seg=40, count_first=True,
                 doc=f'The odd arrival with a budget of 2: 2 | {a} "0" 1 | 1 "110" (| 1)^(k+1) -> {c} "1" 2j+{2 * g} | 1 "1110" (| 1)^(k+1).')
    out.append(t); print(m[:30], 'stall_birth', f.steps)
    birth_fin = f
    t, f = prove(m, 'first_two', ren('0^inf A> (01)^m 1 (01)^b+2 R', st), ren('0^inf A> (01)^m+4 1 (01)^b R', st),
                 rotate=True, max_seg=40, doc='A cursor 1 in the first run, two rounds: m "1" b+2 -> m+4 "1" b.')
    out.append(t); print(m[:30], 'first_two', f.steps)
    prove_first = f
    # the round that halts: find where the run stops (F reading 1), then prove the run up to there
    se = ren(f'0^inf A> (01)^m+4 1 00110 01 1110 {TAIL}', st)
    tr = []
    try:
        run(Machine.parse(m), Config.parse(se), lambda x: False, rotate=True, trace=tr)
        raise SystemExit('no halt')
    except Halted:
        pass
    fin = tr[-1][2]
    t, f = prove(m, 'stall_end', se, fin, rotate=True, max_seg=40, count_first=True,
                 doc='The new cursor meets the stalled 1110: m+4 "1" | 1 "1110" (| 1)^(k+1) reaches state F reading 1.')
    out.append(t); print(m[:30], 'stall_end', f.steps)
    S0 = cfg_term(Config.parse(ren(s0, st)))
    TT = 'rep (k + 1) [false, false, true, true, false, false, true] blank'
    RR = 'cons false (cons false (cons true (cons true (cons false (cons false (cons true (cons true (cons true (cons true (cons false (' + TT + ')))))))))))'
    W = lambda mm, bb, R='R': f'⟨blank, rep ({mm}) [false, true] (cons true (rep ({bb}) [false, true] ({R}))), .{q}⟩'

    proof = f'''

/-- Re-bracketing: `(01)^n 01 = 01 (01)^n`. -/
theorem rp (n : Nat) (s : Tape) :
    rep n [false, true] (cons false (cons true s)) = cons false (cons true (rep n [false, true] s)) :=
  (rep_rotate n [false, true] [false, true] [false, true] rfl s).symm

/-- Re-bracketing: `0 (10)^n = (01)^n 0`. -/
theorem rq (n : Nat) (s : Tape) :
    cons false (rep n [true, false] s) = rep n [false, true] (cons false s) :=
  rep_rotate n [false] [true, false] [false, true] rfl s

/-- `first_two` with its end in the form of its start. -/
theorem first_two' (b m : Nat) (R : Tape) : ∃ t, steps t {W('m', 'b + 2')} = some {W('m + 4', 'b')} := by
  have h := first_two b m R
  simp only [rp, rq] at h
  exact ⟨_, h⟩

/-- `walk`: `first_two` n times. -/
theorem walk (n : Nat) : ∀ (m b : Nat) (R : Tape), ∃ t, steps t {W('m', 'b + 2 * n')} = some {W('m + 4 * n', 'b')} := by
  induction n with
  | zero => intro m b R; exact ⟨0, by simp [steps_zero]⟩
  | succ n ih =>
    intro m b R
    obtain ⟨t1, h1⟩ := ih (m + 4) b R
    obtain ⟨t0, h0⟩ := first_two' (b + 2 * n) m R
    have e1 : b + 2 * (n + 1) = (b + 2 * n) + 2 := by omega
    have e2 : m + 4 * (n + 1) = m + 4 + 4 * n := by omega
    rw [e1, e2]
    exact ⟨_, steps_seq trans h0 h1⟩

/-- `stall_birth` with its end in the form of `walk`. -/
theorem stall_birth' (j k : Nat) : ∃ t, steps t {S0} = some {W(str(c), f'2 * j + {2 * g}', RR)} := by
  have h := stall_birth j k
  simp only [rp, rq] at h
  exact ⟨_, h⟩

/-- The odd arrival with a budget of exactly 2 pairs halts: `2 | {a} "0" 1 | 1 "110" (| 1)^(k+1)` halts for all j, k. -/
theorem stall_halts (j k : Nat) :
    Halts trans {S0} := by
  obtain ⟨t0, hb⟩ := stall_birth' j k
  obtain ⟨t, hw⟩ := walk (j + {g}) {c} 0 ({RR})
  have e1 : (0 : Nat) + 2 * (j + {g}) = 2 * j + {2 * g} := by omega
  have e2 : {c} + 4 * (j + {g}) = (4 * j + {c + 4 * g - 4}) + 4 := by omega
  rw [e1, e2] at hw
  exact ⟨_, _, steps_seq trans hb (steps_seq trans hw (stall_end k (4 * j + {c + 4 * g - 4}))), rfl⟩
'''
    head = f'''import Machine

/-!
# A stalled 1110 that halts ({m})

Generated by `py/stallhalt.py` in the folder of `1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA---` (with
`tools/py/bbtools/symtm.py`); do not edit by hand.  States in this machine's own letters (the core's state A is .{q}).

The odd arrival `m+2 | a "0" 1 | 1 "110" R` makes `| 1 "1110"` three rounds later (`odd_zero`, `odd_ten`,
`odd_meet`).  With a first run of exactly 2 pairs the cursor's birth falls in that third round, so the 1110 stays,
and the new cursor meets it two pairs behind a separator.  `stall_halts`: this tape halts, for every length, when a
separator follows the 110 (here the tail `(| 1)^(k+1)` of the run from blank tape) and the parity of a fits.  So the
known route to a halt is a legal tape of the core; the run from blank tape has never shown a `"110"` directly before
a separator, nor an odd arrival with a budget of 2.
-/

set_option linter.unusedSimpArgs false

namespace {ns}.Stall

open TM

'''
    d = os.path.join(ROOT, 'holdouts', m, 'lean')
    open(os.path.join(d, 'StallHalt.lean'), 'w').write(head + '\n\n'.join(out) + proof + f'\nend {ns}.Stall\n')


def scan():
    import engine
    from scan import parse
    from tok import round_
    for e0 in ('1RB', '1RD', '1LC'):
        engine.T[('E', 0)] = (1, 1 if e0[1] == 'R' else -1, e0[2])
        for k in range(8):
            row = []
            for a in range(10):
                h = ''
                for tail in ['| 3 | 11 | 1', '| 1 | 1 | 1', '3 | 11 | 1']:
                    t = parse((f'{k} ' if k else '') + f'| {a} "0" 1 | 1 "110" {tail}')
                    for _ in range(300):
                        t, _s = round_(t)
                        if t is None: break
                    h += 'H' if t is None else '.'
                row.append(h)
            print(e0, f'k={k}', ' '.join(row))


if __name__ == '__main__':
    if sys.argv[1] == 'scan':
        scan()
    else:
        for m in (sys.argv[2:] or list(MACH)):
            lean(m)
