# 1RB0RE_0LC0RF_1LD1LC_1RA0LD_0RD1RE_---0LB (id 180438): notes, 13 November 2026

Status: **open**. No growth cycle. The level structure is exact and mostly proved symbolically, but two level types
contain a binary counter, and the closed-set check stops there. Folder: `holdouts/1RB0RE_0LC0RF_1LD1LC_1RA0LD_0RD1RE_---0LB/`
(worktree `/home/user/wt-a`, branch g09-a, not committed by me beyond the coordinator's WIP commit).

## 1. Halting condition (from the table, by hand)

F is entered only from B reading 1 (B writes 0, moves right). If F then reads 1 it writes 0 and steps left onto the
0 that B wrote, in state B, and B on 0 goes on. So the machine halts iff `B> 1 0` occurs, and B is entered on the
move right from A reading 0 or the move left from F: **it halts iff a configuration `A> 0 1 0` occurs** (A on a 0,
the next two cells 1 then 0). `A> 0 0` and `A> 0 1 1` are turn-arounds.

## 2. Structure

* Sample: `0^inf D> 0 0 1^5 (00111)^a X 0^inf` (D on a new leftmost cell). One visit = one sweep right and back:
  a+1 and X -> f(X); f does not depend on a (2,076 cases compared).
* Recycle: at some X the block `(00111)^a` is rewritten `(10111)^a`; a level starts:
  `0^inf D> 0 0 1^5 100 (10111)^b T 0^inf`. Level = (b, tail T).
* Short tails P = `100 1111 0 1111 00 111`, Q = `100 1111 0 1111 0 111`, R = `100 1111 0 11111 0 111`,
  S = `100 1111 0 1111 00 1`.

Level map (b -> b', next tail), for all b above a small bound:

| tail | b mod 4 = 0 | 1 | 2 | 3 |
|---|---|---|---|---|
| P | (9b+10)/2, P | (9b+11)/2, Q | (9b+10)/2, R | (9b+9)/2, S |
| Q | (9b+12)/2, P | (9b+13)/2, Q | (9b+12)/2, R | (9b+11)/2, S |

R: b' = b+4, tail `100 1^5 000 111 (001)^(b-3) 100 1111 00 1111 0 1^5 0 111` (nested: next level is 18k0+14k1+c).
S: b odd -> 2b+4, tail `(100111)^m`, m = (b+7)/2; b even -> 2b+3, tail `100 1^5 (001111)^m 0 111`, m = (b+4)/2.

## 3. The real run (hsim2, exact accelerated simulation, cell-checked against plain simulation at 5.00e10 steps)

No halt in 5,608,376,993,382,856 steps (5.6e15; 540 s). Levels (step, b, tail):
3,870: 13 | 64,858: 77 | 168,596: 83 nested | 4,433,865: 670 R | 10,851,172: 674 nested (001)^667 |
285,193,236: 5,397 S | 1,750,755,956: 10,798 (100111)^2702 | 3.77e10: 62,092 Q | 7.66e11: 279,420 P |
1.55e13: 1,257,395 P | 3.14e14: 5,658,282 S | 1.92e15: 11,316,567 `100 1^5 (001111)^2829143 0 111`.

**No recurring configuration with one or two growing counts.** b mod 4 picks the next tail, the multiplier is 9/2
on P and Q, 2 on S, and after an S level the next map depends on the binary digits of m (below). So there is no
C(r) -> C(r + const) cycle of the kind found for the sibling 65826; this is Collatz-like with a counter inside.

## 4. Do neighbouring classes halt? (tested first, as asked)

No halt found anywhere:
* every residue of b mod 4 for P and Q, both parities for S, R: symbolic, all b (closure.py), next level always exists;
* random level starts of the 14 types that occur, counts in [20,36) x1500 per type and [20,150) x300 per type:
  the 14 types map into themselves, no halt (plain simulation, scratch `bfs2.py`);
* tail (100111)^m with b = 400, m = 1..69: every one reaches a next level (types among the 14; b' from 1,205 to 2,657);
* small counts 1..19, 4 rounds x 250 per type (about 740 type shapes turn up, the set does not close at small
  counts): no halt, none ran out of the step budget.

## 5. Symbolic closure (py/closure.py; trusted level, not Lean)

Method: symbolic run (bbtools.symtm) from a level start with every block count LB+k, k >= 0 free; cycle detection
on samples; every cycle re-run with all changing counts free and stored only if it reproduces itself; jumps of
n = min floor(v/|d|) cycles; lazy residue splits; zero splits. Assumptions recorded in the file's docstring: the
counts are >= the listed lower bounds; a jump never takes a count below 0; a symbolic step that would depend on an
unknown count raises instead of guessing; a halt raises.

Result (61 s): 14 types, 91 cases pass, 2 fail. NOT CLOSED.
Twelve types pass for every count. The two that fail are `(10111)^b 1 (011110)^m 0111` (= tail (100111)^m, type 4)
and `(10111)^b 100 1^5 000 11 (100)^c 11 0 1111 00 (110011)^m 11 0 111` (type 10), for m beyond the first two values.

## 6. Why: a binary counter (py/counter.py, plain simulation)

In a level with tail (100111)^m, after the grow phase the samples read
`0 0 1^5 (00111)^a (100)^c J (100111)^k`, J a string of words `100` (digit 0) and `11100` (digit 1). (100)^c J is a
binary number V with a fixed number of digits; k goes down by one as V goes up by one, from V = 0, k = m to
V = m-1, k = 1 (checked for six (b, m), m up to 100). Then the digits are consumed from the right.
An increment takes more visits the more carries it has, so no sample shape repeats with constant steps: that is the
"phase with no linear cycle". The outcome of the level depends on the digits of m: with b = 400, m = 1..69 the next
b' jumps between about 3b and 6.6b and the next tail between nine shapes with no visible rule.

## 7. Mutation tests and validation

* levelmap.py: every visit of 4 x 16 concrete levels (b = 12..27) is an instance of a Lean one-visit rule, and the
  closed formulas match plain simulation. ALL OK.
* closure.py results for P, Q, R, S agree with those formulas (same a, b coefficients and constants).
* closure.py refused spurious cycles in development (cycle must be seen twice in a row and re-run with free counts).
  No separate mutated-table run was made for closure.py. (Not done: mutation test of the kind in the 65826 notes.)
* hsim2 vs plain: state and 399,483 cells equal at 50,000,050,596 steps.

## 8. Lean

`lean/check.sh`: ALL CHECKED, 43 s. Machine.lean, Blank.lean (generated), Rules.lean (`grow`, `pour`),
Visits.lean (120 one-visit rules: entering each of P, Q, R, S levels, the 14-visit drain cycle, the four endings
by c mod 4, the S pour). No Cycle.lean: there is no growth cycle to feed `nonhalting_of_growth_cycle`.

## 9. What a proof would need

A closed set that allows an arbitrary binary string between the blocks: nodes with a free word J in {100, 11100}*,
rules "sweep across any J", "increment with j carries" (j free), and the phase that consumes the digits. That is a
regular-language (CTL-style) invariant rather than a finite set of count-parametrised shapes. Until then the
machine is a Collatz-like holdout: no halt in 5.6e15 steps, twelve levels.
