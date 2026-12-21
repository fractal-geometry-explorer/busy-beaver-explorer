# Group D notes (21 November 2026)

Machines: 1RB1LF_1LC1RB_1LE1LD_1LB0RD_1LF---_1LA0LA, 1RB1LF_1LC1RB_1LF1LD_1LE0RD_1LB---_1LA0LA,
1RB---_1LC0LC_1RD1LB_1LE1RD_0LA1LF_1LD0RF, 1RB0RE_1LC1LF_1RA1LD_0LB---_1RF1LE_0LB0RA,
1RB0RB_0LC1RA_1RD1LC_1LA1LE_1LF0LD_---0LA.

## 1RB0RB_0LC1RA_1RD1LC_1LA1LE_1LF0LD_---0LA (outside proof, busycoq PR 64)
Read /mnt/project-files/busycoq-prs/64/verify/Halt_1RB0RB_0LC1RA.v (15,177 lines, not compiled here).
Claim: HALTS from blank. Records 0^inf W 01 1 B> 0^inf, W over {a=11, b=01}; one sweep = 3-state right-to-left
transducer (Sim356.sweep); at the left edge: grow / halt (D on `0 1` at the blank edge) / level end (shifted rewrite).
Level 1 starts at step 589,507 with tail b^518; a long run b^(12q+12+r) acts like b^r delayed by 4^(q+1); 25 levels
with symbolic run lengths, residues mod powers of 3 carried; the reduced word of level 25 halts (theorem `halt`).
Halting step: a tower of 4s of height ~25, never computed.
Cross-check (py/pr64_sweep.py test): the transcribed sweep agrees with direct simulation at all 766 records to step
700,000, including the 10 level ends up to step 589,507.

## 1RB---_1LC0LC_1RD1LB_1LE1RD_0LA1LF_1LD0RF (main effort)
Engine: holdouts/1RB---_1LC0LC_1RD1LB_1LE1RD_0LA1LF_1LD0RF/py/units.py (+ c/pbvis.c, c/tailsim.c).
- Round start = B on leftmost visited cell, cells from head 0 1^7 0. Tape there = P (w1)^n1 L1 ... (wK)^nK LK.
- A round = symbolic run (symtm) on a window P + first d units + CTX, counts x_i + 12; cached by literals.
  Exact for all counts; checked: 500 rounds one by one and 13,000 rounds with jumps vs direct sim (tape+step).
- Counter jump: per-unit hit records (literal -> literal', delta n, coefficient of n in steps; stop/carry),
  checked consistent; base-4 arithmetic gives rounds until a carry leaves the known units; closed-form sums.
- Event at step ~1.3689e15 (16 digits): a carry out of the young end crushes the chain from the right:
  walls of units 3..8 become solid blocks 1^(6n), F erases them -> blank stretches (0)^634415 etc.,
  and a NEW counter (same prefix 0 1^7 0 ...) grows in front of a blank stretch (inner round starts, B with
  >= 2000 zeros on the left). Engine now runs the inner counter with the stretch as its left end and checks that
  it never grows over it (Driver); merges are whole-tape hybrid runs (symbolic + tailsim.c).
- 10:15 jump exactness: hit records are now keyed by (unit, word, literal, P + carry-input states of the units
  below) for carries too; before every jump each kind of round it uses (depth d, units below at carry inputs, unit
  d-1 at each stop position) is run symbolically and compared with the records (words, literals, count changes,
  step coefficients), counts must stay >= T0 throughout. `py/units.py test 3e8 300 13000` still agrees with direct.
- 10:15 the reset is passed: inner counter grows in front of blank stretches of 2464, 9880, 39620, 158588,
  634412, 2538650 cells (x4 each), events at 1.36886e15 .. 1.36915e15. At 1.369159e15 the inner counter's own
  overflow (walls -> (011111)^n blocks) needs whole-tape rounds with long concrete parts (tailsim).
- 12:20 final for 1RB---: wall words of 8 cells and blocks of >= 1000 ones are units too; full rounds cut the blank
  stretch to 5000 cells behind an opaque context (exact: a touch reruns with the whole left part).
  Events: 1.369158701312906e15 (stretch 2,538,650), then a 3rd counter eats a (10101110)^66076 wall, crosses into
  a 40,619,638-cell stretch at 1,372,272,818,760,694; a 1^10154845 block is erased at 1,372,272,828,957,492.
  No halt up to 1,372,272,966,263,488. Stuck: the next whole-tape round (21 units, all written out, ~3.5M cells)
  ran > 2e11 concrete steps = the crush of the whole chain into 1-blocks. Needs symbolic rules
  (101011)^n -> 1^(6n) and C/B over 1^n. Bound unchanged (msim 2.48e15 is higher).
  Check: `py/units.py test 3e8 300 150000`: 150,000 rounds with jumps to step 182,496,543,407 agree with direct.
## Twins and 1RB0RE: not worked on (unchanged); bounds as in their READMEs.
