# 1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA--- : closed-set attempts (22 Nov 2026)

Goal: prove that in the relaxed run (budget may run out at any round; see py/relax.py in the repo) no "110"/"1110"
cursor word ever stands directly before a separator.

Files here: absim.py (parity abstraction of a round, checked on 1,450 real rounds), cps2.py, cps3.py (n-gram
closed-set search over token windows; runs > 4 pairs kept as E/O; gaps of inert units; T = tail (| 1)* end).
Run: NG=4 CL=4 MR=6 python3 cps3.py 300   (or NG=6 CL=5 MR=8).

What happens: no halt is ever found, but the search never closes. The blocker is rounds whose head must travel
to the next turning cursor (after an annihilation, or a window without an active cursor): the n-gram language
allows arbitrarily long continuations of passable cursor words ("1" after a run 1, "11", "10" in some contexts),
so extending the window enumerates exponentially many paths (over 300,000 windows for one round with 4-grams).
6-grams fix some of this but need ~5 tokens of lookahead beyond every change, which is just as costly.

What would likely work: model the head's sweep as a finite transducer (head state at each token boundary) instead
of enumerating continuations, so a long pass is a reachability question on the n-gram graph; or state the
invariant on a finite set of local token windows and prove each local rule (symtm) instead of a global closure.

## Transducer attempt (22 Nov 2026, later)

Code: transducer/ (tr3.py: tokens, H, abstract segment simulation; tr4.py: the closure; dec.py: concrete check of the
decomposition; reach.py: how far left a round's change reaches).  Run: `PYTHONHASHSEED=0 python3 tr4.py 300` (NG=6, K=4).

1. **Tokens that cannot shift.** The old tokens (runs, `|`, cursor words) re-parse a chain of stalled `"1"` cursors
   (`| 1 "1" | 1 "1" ...` = (0011)^k) differently after any change at its left end, so no window ever closes.  New
   tokens: maximal runs (01)^n and the cell words between them (always 1^a 0^b).  This split is canonical and local.
   The separator parser H (greedy 00110 over these tokens) is a small automaton (`h_scan`, `h_sepruns`).
2. **Where a round changes the tape** (reach.py, relaxed runs): never past the separator before the first cursor; the
   first change is the run right before the cursor token (or inside it).
3. **A round can change several places.** After a collision the head may go on to the next cursor in the same round,
   e.g. `4 "0" 1 "110" 3 | 9 | 3 | 9 | 1 "110" 3` -> `10 | 9 | 3 | 9 | 4 "0" 3`, and `"0" 1 "110"` units in a row
   collapse into one run.  Decomposition (dec.py): a segment starts at the run before the cursor (not a separator's
   middle run), is simulated as `50 | segment`; if the head leaves it to the right in state A at a run's end, its change
   is read with a stand-in turn after it (`| 2 "1" 4` -> `| 4 "0" 4`) and the next segment starts at that (shared,
   already new) run.  Checked: 3,673 relaxed rounds agree with the real round, 0 disagree (the other 5,294 rounds start
   at the left end and are simulated whole).
4. **Closure (tr4.py)** reaches 2,246 6-grams by iteration 6 with no halt and no 110/1110 before a separator, then
   slows down: the n-gram language invents chains such as `O "0" 1 "1110" E "0" 1 "110" E "0" 1 "110" ...` (never seen in
   96,000 relaxed rounds; 2,990 distinct 6-grams there).  On those the head goes on in state A but the left part is not
   in pass form (it carries a merge: `5 "0" 1 "1110" 8 "0" 1 "110" 8 "0" 1 "110" 8 | 5` -> `5 | 29 | 5`), so the
   stand-in check fails and the segment grows along every n-gram path.
5. Two-automaton SAT CTL (tools/py/satctl.py) on the plain machine: UNSAT at (nL, nR) = (3,6) ... (10,20), (10,30),
   (4,40), (6,30), (8,24); (12,24) and (12,40) did not finish in 50 minutes.

Next steps that look right: give the transducer an "open run" state (the head carries a merge into the run it is
building, so the segment's output is final except for its last run, which stays abstract E/O), or make the language
more precise than n-grams (a DFA learned from the relaxed runs, refined on counterexamples) so these chains are not
invented in the first place.

## Crossing-sequence transducer (23 Nov 2026)

The round is now exact: `py/sweep.py` in the repo (PR #490); scratch versions in transducer/ (xs.py, comp.py token
n-grams, comp2.py segment n-grams, back.py backward DFA search, segstat.py).  The stray-0 "carry" was a second sweep
(the head bounces off a 0 left in the passed tape), which crossing sequences handle with no special state.
Forward n-gram closures (token 6/8-grams, segment 3/4-grams, K=2 or 4): no halt and no 110/1110 before a separator,
but each doubles per round past 200,000-400,000 grams.  Cause: in the relaxed run many cursors can stall in one
segment (up to 4 seen in 48,000 relaxed rounds), and the combinations multiply.  Backward search with DFAs (back.py):
the subset construction of the first preimage passed 1.3 million states.
Ideas left: a hand-made abstraction of cursor clusters (cursor kinds and gap parities only), or proving the target
for the real run (budget sizes) instead of the relaxed one.

## The relaxed target is false (23 Nov 2026, later)

**Exhaustive relaxed search** (relaxed/bfs2.py): from the tape `4`, every choice of cut or no cut at every round start,
cuts only when the first run is followed by a separator (in the real run the budget only ever runs out as `1 | ...`;
checked to 100,000 rounds; relax.py also cut when a cursor was in the first run, which never happens for real).
Tapes deduplicated, pruned at 400 tokens.  To 92 rounds: 4,774,767 tapes, **no halt**, but 882 with `"110" |` and
19 with `"1110" |`.  Example (8 rounds of choices):

    13 "0" | 1 "1"  ->  12 | 1 "110" 1 "1"  ->  11 | 4 "0" 1 "1"  ->  10 | 4 | | 1      ("0" 1 "1" at the tape's end)
    cut -> | 4 | | 1 | 1 | 1  ->  4 "1" 2 | | 1 ...  ->  9 "0" | | 1 ...  ->  8 | 1 "110" | 1 ...

and `"1110" |` from `9 "00" 1 "110" | 1` -> `8 | 1 "1110" | 1`.  So "no 110/1110 before a separator in the relaxed
run" is false.  Every example goes through a double separator `| |` (an empty run), made when a cursor collides
with the right end of a short tape (`"0" 1 "1" $` -> `| | 1`, `12 "1" 1 "10" | 1` -> `13 | | 1`).  The real run
never has `| |` (to 100,000 rounds) and its tape always ends `| 1` (2,828 of 2,866 explicit rounds; the rest early).
Random relaxed runs from the real tape at round 300 with heavy cuts (p = 0.3) also reach `| |` and `"110" |`, after
the cuts have eaten the tape down to a few tokens; with p = 0.05, or from round 3000, none in 40 x 3000 rounds.
No halt in 600 random relaxed runs (p = 0.1, 0.3, 4000 rounds) either.

**Why the n-gram closures were blowing up**: they started from the round-300 tape and add combinations that the
relaxed run does not produce.  Real relaxed runs (16 runs, 96,000 rounds) show 2,837 distinct 6-grams; the closure
had 86,000 at iteration 20, 83,000 of them never seen.  The first invented ones are short tape ends (`^ 6 "00" 1 $`)
and cursor chains with no separator (`"10" 3 "0" 4 "0" 1`).  Parity-only runs (K = 0, 1) are too coarse: the closures
then find halts or bad patterns quickly (K=1, 4-grams: bad at iteration 10; K=0, 5-grams: 32,000 halts at 11).

Consequences: an invariant for the relaxed run must allow `"110" |` (so it would have to forbid the halt itself, or
forbid `| |`, which needs a fact about the tape's right end), or the proof must use the real budget sizes.

Correction (same day): `| |` is not only a tape-end effect, and excluding it is not enough.  `"1" 1 "10" |` makes
`| |` in mid-tape (`12 "1" 1 "10" | 1 | 1 | 1` -> `13 | | 1 | 1 | 1`).  With every `| |` tape dropped
(relaxbfs.py ... nodouble, 85 rounds, 2,380,059 tapes) there are still 242 tapes with `"110" |`, from a walking "0"
merging with a stalled "10" before a separator (`4 | 15 "0" 2 "10" | 1` -> `3 | 19 "110" | 1`); no `"1110" |`, no halt.
Candidate target: no `"1110" |` in the relaxed run without `| |` (plus a real-run proof that `| |` never forms).
