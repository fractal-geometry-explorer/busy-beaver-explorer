"""The R03 cursor core: one rule library for the six holdouts on the three tables
1RB0LC_1RC0RA_1LA0LD_1LE0RB_?1LF_0LA--- (E0 = 1RB, 1LC or 1RD), each started in A or in B.

usage: python3 core.py lean [MACHINE ...]   write lean/Core.lean and lean/CoreSeps.lean in each machine's folder
       python3 core.py split               the A-to-A case split of the three tables (which rules differ)
       python3 core.py halts E0 [L]        `scan.py halts` on the table with this E0 (1RB, 1LC or 1RD): every round
                                           that halts starts from a tape holding 001111 (or starting with 000111)

Frame.  Rules are written in the frame of 37843 (this folder).  The three machines 1RB0RC_1LC0LD_1RA0LB_1LE0RA_?1LF_0LC---
are the same three tables with the states renamed A->C, B->A, C->B (D, E, F kept, no mirror), started in this frame's
state B; their Lean files state every rule in their own letters (`A>` becomes `C>`).

What the split shows (`split`): from a configuration in state A the next one in state A is given by the same nine rules
R1, R2, L1..L7 in all three tables; only the rule for `001 A>1` differs, because only there does E read 0:
    E0 = 1RB   L8   001 A>1 -> 10 A>0 0
    E0 = 1RD   L8   001 A>1 -> 10 A>1 1          (the head does not turn: it goes on left)
    E0 = 1LC   L8*  x 0 (001)^(j+1) A>1 -> A>x 111 (011)^j 00, 11 (001)^(j+1) A>1 -> 000 A>1 ..., halts on 1101 (001)^j A>1
At the level of rounds this changes only the *birth* of a cursor, the round in which the first run is empty:
    E0 = 1RB   | a+2 ...  ->  4 "1" a ...
    E0 = 1RD   | a+1 ...  ->  3 "1" a ...
    E0 = 1LC   | a ...    ->  1 "110" a ...
(the rest of the round as usual).  Walking rounds, crossings, collisions and the halting collision are the same.
"""
import sys, os
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.join(HERE, '../../..')
sys.path.insert(0, os.path.join(ROOT, 'tools/py'))

MACH = {  # machine: (E0 in this frame, start state in this frame, Lean namespace)
 '1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA---': ('1RB', 'A', 'H37843'),
 '1RB0LC_1RC0RA_1LA0LD_1LE0RB_1LC1LF_0LA---': ('1LC', 'A', 'H44840'),
 '1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RD1LF_0LA---': ('1RD', 'A', 'H14847'),
 '1RB0RC_1LC0LD_1RA0LB_1LE0RA_1RA1LF_0LC---': ('1RB', 'B', 'H86275'),
 '1RB0RC_1LC0LD_1RA0LB_1LE0RA_1LB1LF_0LC---': ('1LC', 'B', 'H95984'),
 '1RB0RC_1LC0LD_1RA0LB_1LE0RA_1RD1LF_0LC---': ('1RD', 'B', 'H54407'),
}
REN = {'A': 'C', 'B': 'A', 'C': 'B', 'D': 'D', 'E': 'E', 'F': 'F'}   # this frame -> the 1RB0RC_... frame

COMMON = [
 ('R1', 'L A> 0 1 R', 'L 1 0 A> R', 'A reads 01: flip the pair and go on to the right.'),
 ('R2', 'L A> 0 0 1^k 0 R', 'L 1 0^k A> 1 1 R', 'A reads 00 1^k 0: the ones are erased and the head turns (it now reads a 1).'),
 ('L1', 'L 1 0 A> 1 R', 'L A> 1 1 0 R', 'A reads 1 with 10 on its left: cross the pair to the left.'),
 ('L2', 'L 1 0 1 0 1 A> 1 R', 'L A> 1 0 1 1 0 0 R', 'Left of the head 10101.'),
 ('L3', 'L 1 1 1 A> 1 R', 'L A> 1 1 0 1 R', 'Left of the head 111.'),
 ('L4', 'L 1 1 0 1 A> 1 R', 'L F> 1 1 1 0 0 R', 'Left of the head 1101: four steps later the machine is in state F reading 1 and halts.'),
 ('L5', 'L 0 0 A> 1 R', 'L A> 0 1 0 R', 'Left of the head 00: the head turns to the right.'),
 ('L6', 'L 0 0 1 0 1 A> 1 R', 'L A> 0 0 1 1 0 0 R', 'Left of the head 00101: turn to the right.'),
 ('L7', 'L 0 1 1 A> 1 R', 'L A> 0 1 0 1 R', 'Left of the head 011: turn to the right.'),
]
VARIANT = {
 '1RB': [('L8', 'L 0 0 1 A> 1 R', 'L 1 0 A> 0 0 R', 'Left of the head 001: turn to the right (E reads 0 and goes right).')],
 '1RD': [('L8', 'L 0 0 1 A> 1 R', 'L 1 0 A> 1 1 R', 'Left of the head 001: the head does not turn (E reads 0, 1RD); L1 comes next.')],
 '1LC': [
  ('L8z', 'L 0 0 (001)^j+1 A> 1 R', 'L A> 0 1 1 1 (011)^j 0 0 R', 'Left of the head 0 0 (001)^(j+1): the head runs left over the 001 blocks and turns.'),
  ('L8o', 'L 1 0 (001)^j+1 A> 1 R', 'L A> 1 1 1 1 (011)^j 0 0 R', 'Left of the head 1 0 (001)^(j+1): the head runs left over the 001 blocks.'),
  ('L8c', 'L 1 1 0 0 1 A> 1 R', 'L 0 0 0 A> 1 1 0 R', 'Left of the head 11001.'),
  ('L8d', 'L 1 1 (001)^j+2 A> 1 R', 'L 0 0 0 A> 1 1 1 1 (011)^j 0 0 R', 'Left of the head 11 (001)^(j+2).'),
  ('L8e', 'L 0 0 1 0 1 (001)^j+1 A> 1 R', 'L A> 0 0 1 1 0 (110)^j 1 1 0 0 R', 'Left of the head 00101 (001)^(j+1): turn to the right.'),
  ('L8f', 'L 1 0 1 0 1 (001)^j+1 A> 1 R', 'L A> 1 0 1 1 0 (110)^j 1 1 0 0 R', 'Left of the head 10101 (001)^(j+1).'),
  ('L4j', 'L 1 1 0 1 (001)^j+1 A> 1 R', 'L F> 1 1 1 (011)^j+1 0 0 R', 'Left of the head 1101 (001)^(j+1): the machine reaches state F reading 1 and halts.'),
 ],
}
PASSES = [
 ('pass_run', 'L A> (01)^a R', 'L (10)^a A> R', 'The right pass over a run.'),
 ('pass_sep', 'L A> 00110 R', 'L 11010 A> R', 'The right pass over a separator.'),
 ('back_run', 'L (10)^a A> 1 R', 'L A> 1 (10)^a R', 'The left pass over a run.'),
 ('back_sep', 'L 1010 11010 A> 1 R', 'L A> 1 0110 0 1010 R', 'The left pass over a separator: two pairs move from its left to its right.'),
 ('left_end', '0^inf (10)^j A> 1 R', '0^inf A> 0 1 0 (10)^j R', 'The left pass reaches the left end: the first run gains a pair and a new round starts.'),
 ('round_one', '0^inf A> (01)^m+2 00110 (01)^a 1 R', '0^inf A> (01)^m+1 00110 (01)^a+2 0 R', 'Cursor 1 behind one separator: m | a "1" -> m-1 | a+2 "0".'),
 ('round_zero', '0^inf A> (01)^m+2 00110 (01)^a 0 (01)^b+2 R', '0^inf A> (01)^m+1 00110 (01)^a+4 1 (01)^b R', 'Cursor 0 behind one separator: m | a "0" b -> m-1 | a+4 "1" b-2.'),
 ('first_one', '0^inf A> (01)^m 1 R', '0^inf A> (01)^m+1 0 R', 'Cursor 1 in the first run: m "1" -> m+1 "0".'),
 ('first_zero', '0^inf A> (01)^m+1 0 (01)^b+2 R', '0^inf A> (01)^m+4 1 (01)^b R', 'Cursor 0 in the first run: m "0" b -> m+3 "1" b-2.'),
 ('zero_sep', '0^inf A> (01)^m+1 0 01 00110 R', '0^inf A> (01)^m+5 10 R', 'Cursor 0 one pair before a separator: m "0" 1 | -> m+4 "10".'),
 ('onezero', '0^inf A> (01)^m+1 10 01 R', '0^inf A> (01)^m+2 00 01 R', 'Cursor 10 -> 00.'),
 ('zerozero', '0^inf A> (01)^m+2 00 01 R', '0^inf A> (01)^m+1 00110 01 1 R', 'Cursor 00 becomes a separator and a cursor 1 one pair behind it.'),
 ('zero_at_sep', '0^inf A> (01)^m+2 0 00110 R', '0^inf A> (01)^m+1 00110 01 110 R', 'Cursor 0 right before a separator crosses it.'),
 ('annihilate', '0^inf A> (01)^m+2 00110 (01)^a 11 (01)^b 00110 R', '0^inf A> (01)^m+1 00110 (01)^a+b+3 00110 R', 'Two cursors 1 next to each other vanish.'),
 ('merge_zero', '0^inf A> (01)^m+2 00110 (01)^a 0 (01)^2 0 R', '0^inf A> (01)^m+1 00110 (01)^a+4 10 R',
  'Two cursors 0 two pairs apart merge: m+2 | a "0" 2 "0" R -> m+1 | a+4 "10" R.'),
 ('zero_one', '0^inf A> (01)^m+2 00110 (01)^a+2 0 01 1 (01)^b+1 R', '0^inf A> (01)^m+1 00110 (01)^a+2 00110 (01)^2 0 (01)^b R',
  'A cursor 0 one pair behind a cursor 1: m+2 | a+2 "0" 1 "1" b+1 R -> m+1 | a+2 | 2 "0" b R (a new separator).'),
 ('one_one', '0^inf A> (01)^m+2 00110 (01)^a 1 01 1 R', '0^inf A> (01)^m+1 00110 (01)^a+2 0 01 1 R',
  'A cursor 1 one pair behind a cursor 1: m+2 | a "1" 1 "1" R -> m+1 | a+2 "0" 1 "1" R.'),
 ('collide_halt', '0^inf A> (01)^m+2 00110 (01)^a+2 0 01 1110 00110 0^inf',
  '0^inf (10)^m+2 1 1 0 1 (01)^a+2 0 F> 1 1 1 0 0 0 1 1 0 0 1 0 0 1 1 0 0 1 0^inf',
  'A cursor 0 one pair before the word 1110 and a separator: the first round reaches state F reading 1.'),
 ('odd_zero', '0^inf A> (01)^m+2 00110 (01)^a 0 01 00110 01 110 R', '0^inf A> (01)^m+1 00110 (01)^a+5 10 01 110 R',
  'Odd arrival, first round: m+2 | a "0" 1 | 1 "110" R -> m+1 | a+5 "10" 1 "110" R (the separator is eaten).'),
 ('odd_ten', '0^inf A> (01)^m+2 00110 (01)^a 10 01 110 R', '0^inf A> (01)^m+1 00110 (01)^a+2 00 01 110 R',
  'Odd arrival, second round: m+2 | a "10" 1 "110" R -> m+1 | a+2 "00" 1 "110" R.'),
 ('odd_meet', '0^inf A> (01)^m+2 00110 (01)^a+2 00 01 110 R', '0^inf A> (01)^m+1 00110 (01)^a+2 00110 01 1110 R',
  'Odd arrival, third round: m+2 | a+2 "00" 1 "110" R -> m+1 | a+2 | 1 "1110" R (the tape holds 1111).'),
 ('move_1110', '0^inf A> (01)^m+2 00110 (01)^a+2 00110 01 1110 R', '0^inf A> (01)^m+1 00110 (01)^a+2 00110 (01)^4 10 R',
  'A moving 1110 walks on: m+2 | a+2 | 1 "1110" R -> m+1 | a+2 | 4 "10" R.'),
]
BIRTH = {
 '1RB': [('birth_one', '0^inf A> 00110 (01)^a+2 1 R', '0^inf A> (01)^4 1 (01)^a+2 0 R', 'Birth (first run empty) with a cursor 1 next: | a+2 "1" R -> 4 "1" a+2 "0" R.'),
         ('birth_zero', '0^inf A> 00110 (01)^a+2 0 (01)^b+2 R', '0^inf A> (01)^4 1 (01)^a+4 1 (01)^b R', 'Birth with a cursor 0 next: | a+2 "0" b+2 R -> 4 "1" a+4 "1" b R.')],
 '1RD': [('birth_one', '0^inf A> 00110 (01)^a+1 1 R', '0^inf A> (01)^3 1 (01)^a+2 0 R', 'Birth (first run empty) with a cursor 1 next: | a+1 "1" R -> 3 "1" a+2 "0" R.'),
         ('birth_zero', '0^inf A> 00110 (01)^a+1 0 (01)^b+2 R', '0^inf A> (01)^3 1 (01)^a+4 1 (01)^b R', 'Birth with a cursor 0 next: | a+1 "0" b+2 R -> 3 "1" a+4 "1" b R.')],
 '1LC': [('birth_one', '0^inf A> 00110 (01)^a 1 R', '0^inf A> 01 110 (01)^a+2 0 R', 'Birth (first run empty) with a cursor 1 next: | a "1" R -> 1 "110" a+2 "0" R.'),
         ('birth_zero', '0^inf A> 00110 (01)^a 0 (01)^b+2 R', '0^inf A> 01 110 (01)^a+4 1 (01)^b R', 'Birth with a cursor 0 next: | a "0" b+2 R -> 1 "110" a+4 "1" b R.')],
}


def ren(s, st):
    if st == 'A': return s
    return s.replace('A>', 'C>')    # F> stays F>


def lean(m):
    from bbtools.symtm import prove
    e0, st, ns = MACH[m]
    q = 'A' if st == 'A' else 'C'     # the core's state A in this machine's letters
    rules = COMMON + VARIANT[e0] + PASSES + BIRTH[e0]
    out = []; starts = {}
    from bbtools.symtm import cfg_term, Config
    for nm, s, e, doc in rules:
        t, f = prove(m, nm, ren(s, st), ren(e, st), rotate=True, doc=doc, max_seg=40)
        print(m[:12], nm, 'OK', f.steps); sys.stdout.flush()
        out.append(t); starts[nm] = cfg_term(Config.parse(ren(s, st)))
    frame = ('the frame of the core (this machine is the core table started in A)' if st == 'A' else
             "this machine's own letters: the core's state A is this machine's C (rename A->C, B->A, C->B); the machine "
             "starts in the core's state B")
    l8 = {'1RB': '`L8`: `001 A>1 -> 10 A>0 0`', '1RD': '`L8`: `001 A>1 -> 10 A>1 1` (no turn)',
          '1LC': '`L8z`, `L8o`, `L8c`, `L8d`, `L8e`, `L8f` (the head runs left over blocks `001`) and `L4j`, the halting family `1101 (001)^j A>1`'}[e0]
    head = f'''import Machine

/-!
# The R03 cursor core on {m}

Generated by `py/core.py` in the folder of `1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA---` (with
`tools/py/bbtools/symtm.py`); do not edit by hand.  States are written in {frame}.

The six holdouts `1RB0LC_1RC0RA_1LA0LD_1LE0RB_?1LF_0LA---` and `1RB0RC_1LC0LD_1RA0LB_1LE0RA_?1LF_0LC---` are three
tables (E0 = 1RB, 1LC, 1RD in the core frame) started in two states.  Seen only in the core's state A, all of them are
the same rewriting system except for the rule at `001 A>1`, where state E reads 0.  This table (E0 = {e0}): the nine
common rules `R1`, `R2`, `L1`..`L7` and {l8}.  Then the passes, the rounds of the cursor picture (walking, crossing a
separator, collisions, the odd arrival), which are the same in all six, and `birth_one`, `birth_zero`: the round in
which the first run is empty and the first separator becomes a new cursor, the one round that differs.
`collide_halt`: a tape of the core's form that halts.
-/

namespace {ns}.Core

open TM

'''
    tail = f'''

/-- The core's halting pattern: state {q} reading 1 with `1101` on its left halts. -/
theorem bad_halts (L R : Tape) :
    Halts trans ⟨cons true (cons false (cons true (cons true L))), cons true R, .{q}⟩ :=
  ⟨4, _, L4 L R, rfl⟩

/-- Two cursors that halt: `m+2 | a+2 "0" 1 "1110" |` halts, for all `m` and `a`. -/
theorem collide_halts (a m : Nat) :
    Halts trans ⟨blank, rep (m + 2) [false, true] (cons false (cons false (cons true (cons true (cons false
      (rep (a + 2) [false, true] (cons false (cons false (cons true (cons true (cons true (cons true (cons false
      (cons false (cons false (cons true (cons true (cons false blank)))))))))))))))))), .{q}⟩ :=
  ⟨_, _, collide_halt a m, rfl⟩

end {ns}.Core
'''
    if e0 == '1LC':
        tail = f'''

/-- The halting family of this table: state {q} reading 1 with `1101 (001)^(j+1)` on its left halts, for every j
(`bad_halts` below is j = 0 removed: `1101` alone). -/
theorem bad_halts_succ (j : Nat) (L R : Tape) :
    Halts trans {starts['L4j']} :=
  ⟨_, _, L4j j L R, rfl⟩
''' + tail
    d = os.path.join(ROOT, 'holdouts', m, 'lean')
    open(os.path.join(d, 'Core.lean'), 'w').write(head + '\n\n'.join(out) + tail)
    # the separator lists, ported from this folder's Seps.lean
    src = open(os.path.join(HERE, '../lean/Seps.lean')).read()
    src = src.replace('import Rules', 'import Core').replace('namespace H37843', f'namespace {ns}.Core') \
             .replace('end H37843', f'end {ns}.Core')
    src = src.replace('# Rounds of 1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA--- with any number of separators',
                      f'# Rounds of {m} with any number of separators (ported from 37843 by py/core.py)')
    if st != 'A':
        import re
        src = re.sub(r'(?<![\w])\.A(?![\w])', '.C', src)
    open(os.path.join(d, 'CoreSeps.lean'), 'w').write(src)


def split():
    from itertools import product
    sys.path.insert(0, HERE)
    import engine
    for e0 in ('1RB', '1LC', '1RD'):
        M = f'1RB0LC_1RC0RA_1LA0LD_1LE0RB_{e0}1LF_0LA---'
        print('==', M)
        os.system(f'python3 {os.path.join(HERE, "split.py")} {M}')


if __name__ == '__main__':
    if sys.argv[1] == 'split':
        split()
    elif sys.argv[1] == 'halts':
        sys.path.insert(0, HERE)
        import engine
        e0 = sys.argv[2]
        engine.T[('E', 0)] = (1, 1 if e0[1] == 'R' else -1, e0[2])
        import scan
        sys.exit(scan.cmd_halts(int(sys.argv[3]) if len(sys.argv) > 3 else 10))
    elif sys.argv[1] == 'lean':
        for m in (sys.argv[2:] or list(MACH)[1:]):
            lean(m)
