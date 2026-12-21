# 1RB0RC_0RC1RC_0LD0RA_1LE0LF_0LA1LC_---1LA (id 65826): closed-set notes (13 Nov 2026)

Code: `holdouts/<M>/py/closure/` (accel.py engine, cycle.py claim + checker + mutations, classes.py, check_events.py),
`holdouts/<M>/c/events.c`. Outputs here: check.txt, mutate.txt, classes.txt.

## Result in one line
The closed set is a single node with one free count: C(r), r odd >= 65, maps to C(r + 321,042,928). Blank tape
reaches C(16,797,709) at step 1,818,198,163,340,705. No BFS was needed: the real orbit is a growth cycle. Level:
trusted (tool not verified). Decision left "open" in status.json.

    C(r) = E> 0 (1011001)^59 1011 00000 1101100110110 (011)^16 001101100110 (011)^r    (state E left of the tape)
    period: 116,320,154 events (E at the left end), 650373336347246654 + 4382930856 (r - 65) steps

## First test (item 4): do classes halt?  Yes.
- C-pattern with 61 instead of 59 left words, r odd >= 65: halts for the whole class at event 85, step
  1772276 + 5220 (r - 65). Confirmed by plain bit-level simulation at r = 65, 67, 71 (exact step).
- C(r), r even >= 64: halts for the whole class at event 21,362,421 (step 21481836136725388 + 804932736 (r - 64)).
- Earlier numeric sampling: tapes of the run with their large counts replaced by small ones of the same parity halt
  in 1.5-2.5 % of trials.
- Other neighbours (classes.txt): no halt within a 2-million-move budget; not decided.
So a domain "all counts >= c per (node, parity)" cannot close. Can the real run reach a halting class? No: it is on
the cycle above, r stays odd (increment even), the left part returns exactly.

## Nodes and lemma A (periodic cycles), all modulus 2
Checkpoint = event = state E moves left onto the leftmost visited cell (or beyond). 13 cycle rules were needed;
three kinds (the others are collect/expand with inert cars `(0110110110110)^k` or other fixed zones in between):

| node (tape at the event) | cycle | counts |
|---|---|---|
| `0 (1011001)^p (101)^5 10 (011)^q 0 (011)^r 0`-type (collect) | 2 events | p + 2, q - 2, r + 0 |
| `0 (1011001)^p 1011 0^5 110110011010 (101)^m 1000 (011)^r 0`-type (expand) | 4 events | p - 2, m + 14, r + 0 |
| `0 (1011001)^p 1011 0^5 1101100110110 (011)^16 001101100110 (011)^r 0` (drain) | 72 events | p - 52, r + 414 |

Each rule: start shape with large counts b_i + 2 x_i, one symbolic run, end = start with b_i + D_i + 2 x_i, steps
affine in x. Full list with bases and step forms: `accel.py prove` prints it. Collect and expand (plain zones) are
also in Lean: collect2/collect_n, expand4/expand_n.

## Lemma B / the irregular zones
Not decoded and not tabulated by remainder. Inside the period the engine simulates them event by event with all
counts concrete except r; they total 5.4 million engine moves between 24 jumps. This works because inside the
period every count except r has one fixed value: there is one class per visit, not a family.

One period, from the jump log (event, phase, repetitions):
expand x123, collect x1010, expand x1034, collect x7393, expand x7414, collect x52035, expand x52054,
collect x364515, expand x364504, collect x2551643, expand x2551756, collect x17862428, drain x687017
(p 35,724,983 -> 99, r + 284,425,038), then expand x110, collect x911, expand x932, collect x6661, expand x6680,
collect x46897, expand x46886, collect x328317, expand x328430, collect x2299146, drain x88429
(p 4,598,419 -> 111), back to C.

## Every assumption the symbolic run makes
- Variables: one, x >= 0, r = 65 + 2x. (Also checked with r = 129 + 2x, 77 + 16x, 141 + 16x: same increment, step
  forms agree where the families overlap.)
- A count is a number or c + a x. `ge(n, k)`: answered only if c >= k; `div(n, k)`: only if k divides a;
  `dec`: only if c >= 2. Otherwise the run stops (Undecided). In the checked run: 68,760 comparisons (smallest
  margin 1), 31,698 halvings, 7,858 decrements, none undecided (counts include the proofs of the 13 rules).
- Rule application to numbers: precondition n_i >= b_i and n_i = b_i mod 2 for every count, and the number of
  repetitions N is the largest for which the shrinking counts stay >= b_i before each application (extreme point
  checked: n_i - (N - 1)|D_i| >= b_i). Application to a count with x: only if c >= b, parity right for all x, and the
  rule does not shrink that count.
- No threshold is guessed. BIG = 64 and TBASE = 40 only decide which counts are made variables when a rule is
  *proposed*; a rule's validity is its own symbolic run.
- Closure arithmetic: increment 321,042,928 is even and positive; steps > 0.

## Validation (item 6)
- Word-level engine vs plain C simulator: all 24,646 events of the first 10^10 steps, same step count and CRC32 of
  the tape (check_events.py --plain); with cycle rules on, the 1,284 events not jumped over also agree.
- Step polynomial vs three consecutive periods of the numeric run (events 6,086,451 / 122,406,605 / 238,726,759 /
  355,046,913): exact.
- Numeric runs from C(65), C(67), C(79): return at event 116,320,154 with the predicted r and step count.
- Each of the 13 rules re-run on numbers by the engine without cycle rules at 5 points: pass.
- Symbolic halting prediction for the 61-word class vs bit-level simulation: exact.

## Mutation tests (mutate.txt): 17 defects, 17 reported
Claim: r even; 58 / 61 left words; inner block 15 / 18; one zone cell flipped; increment +2 / -414; one event
fewer; 72 events fewer; step constant +1; step slope +2; modulus 1. Engine: rule increments off by 2; rules without
lower bound; two transition-table flips. Weakness: five of them are reported only as "no return within the move
budget" or "a jump passes the claimed event", i.e. as a failure to confirm, not as a located error.
A defect that cannot be caught this way: making `ge` answer without asking does not change the result on the true
claim (the run never needs it). That is the part a verified executor would replace.

## What did not close / is not done
- No Lean or Rocq proof of the two computed facts (cycle; arrival from blank). Lean has only the implication
  (Cycle.lean) and collect/expand.
- The drain rule and the 10 rules with inert zones are not in Lean.
- The general map of the irregular zones (lemma B for all classes) is unknown and not needed.

## What a formal replay needs
A verified symbolic executor for tapes of cells and repeats with counts c + a x (steps, cross_r/cross_l with a
carried word of up to 5 cells and one or two copies, re-bracketing); 13 rule theorems with iteration; the period and
the arrival cut at checkpoints (5.4 M + 4.9 M engine moves). Hours of CPU with native_decide / vm_compute.
