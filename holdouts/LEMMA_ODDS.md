# Lemma odds: how close each board lemma comes to failing

*7 December 2026 (leads-50-20261207 item 38). Covers the 19 entries of the structural-lemma tier of
[ONE_LEMMA_AWAY.md](ONE_LEMMA_AWAY.md) at main 892e828, plus three entries that left the tier on 6-7 December.
Tools and raw output: [`tools/lemmaodds/`](../tools/lemmaodds/). The 46 board entries that had no class on
14 December are measured or classified in [the last section](#the-unmeasured-entries-14-december-2026).*

The question for each lemma: is it true for a structural reason (it holds on perturbed runs too, so a proof can
use a property shared by many tapes), or does the real run survive by luck of its own orbit (perturbed runs fail at
a steady rate per event, so the lemma is an orbit question in disguise, and may even be false)? The Pascal list
machine is the model case: its perturbed list orbits fail at 0.5 to 1% per crossing.

## Summary

| class | what the perturbations show | lemmas |
|---|---|---|
| **S** structural | perturbed runs of the lemma's own model never fail | five halt windows (2, with one junction), cursors with an even gap, carry after a long P2, collision cascade (growing margin) |
| **H** hazard | perturbed runs fail at a measurable rate per event; the real run survives by its orbit | Pascal list machine (4), carry signatures (2), charged pair, parity law of the 0-runs (large changes only), rule-102 end layer (6, was S until 26 December: a tiny constant rate) |
| **V** vanishing hazard | failure needs a coincidence whose chance falls fast with size; a probabilistic non-halter | lone 1 in the rule-102 bulk, phase orbit, overflow-cycle block lists (2, was S until 14 December), zone front (catch-up must match a growing margin), Pascal bulk 303 copy bits (2), collision cascades (6: one round counter value per size loses) |
| **M** mixed | huge margin in the run, but the model is not closed on generic inputs | round map potential below 2 |
| **F** false or moved | the statement fails, or a thread moved it out of the tier | B-overflow transients (false at w = 36), defect in one visit (moved to orbit tier), block rules (moved), inside 000 (moved), F05 plan (moved) |
| — | no odds: a certificate question | DeepMind's rules from the other start |

What this means for the next thread: the S lemmas are where a proof attempt is cheapest, because a proof may
quantify over all the tapes the perturbations reached. The H lemmas cannot be proved by a local invariant; at best
by a property of the orbit, and for the Pascal list machine, the carry signatures and the charged pair the
perturbed hazard is large enough that a halt is possible. The V lemmas are cryptids stated as lemmas.

## The generic test does not work (and why)

`tools/lemmaodds/pump.c` takes 30 tapes of the real run (from 10^8 to 2·10^8 steps), picks a repeated word
u^n (|u| ≤ 12, n ≥ 3) away from the head, makes it u^(n+k) for k = 1, -1, 2, 12, -12, 60, and runs 2·10^7
steps. Run on 198 machines (results/pump_screen.txt):

| class | machines | some pump halts | rate per trial |
|---|---|---|---|
| lemma tier (F05 left out) | 43 | 14 (33%) | 1.2% |
| orbit tier | 73 | 11 (15%) | 0.9% |
| one named piece missing | 10 | 3 (30%) | 1.7% |
| decided non-halters (outside Rocq or Lean proofs) | 71 | 19 (27%) | 1.6% |

Machines that are proved never to halt fail under pumps as often as the lemma machines. A pump of the tape leaves
the lemma's domain (the macro structure), so tape-level perturbation measures how fragile the encoding is, not
whether the lemma is structural. Every result below therefore perturbs the lemma's own model.

## Lemma by lemma

**The carry after a long P2 returns in C** (1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA---). Real run: 704 near misses
(E1 followed by F reading 0) and 149 P2 windows to 5.41·10^279 steps, 56 of them long, every one returned in C.
Perturbed: over all 2^16 left prefixes a long P2 returns in B about a third of the time. 0 of 56 against a
one-in-three chance per event has probability about 10^-10, so the real left words are not random: they are the
counter's own words, and a description of those words should prove the lemma. **S.**

**The Pascal list machine never fails** (four machines). Real: never broken in 2.35·10^8 list steps. Perturbed list
orbits fail at 0.5 to 1% per crossing. **H**, the one lemma on the board that may be false.

**DeepMind's rules, run from the other start** (1RB0LD_1LC1RE_1LA1RC_1RA0LC_0RF---_0LD1RB). The rules are fixed
facts about the table; what is missing is a run certificate from state C. There is no event to perturb. **—**

**The round map is total** (1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC---). Real: Λ = 1 + 3·2^-a, so the margin to 2
grows towards 1 (the inner weight is exactly 3.02353·2^-a from round 10). Perturbed: random words with Λ < 2 often
map to words with Λ ≥ 2, and adversarial parities grow the inner weight by 6/5 a round. **M**: the margin is
enormous on the orbit, but a proof needs the orbit's tree structure (the parities), not the potential alone.

**Every collision cascade ends before the word runs out** (six machines). Real: the cascade wins by at least 9.3
bits, the smallest margin in the first epoch (cascade at most 2^208 steps, epoch up to 2^3228). Perturbed
(`cascade_epochs.py` of 1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LC---, run on 7 December for the five other machines,
word sizes B = 4 to 8 or 9, 4 to 5 for 1RB1RF_..._1RA---, plus B = 4 to 12 already in the 0LC folder; results/cascade_sweep.txt): from an anomaly with every aligned counter (2^B − 1 values), 1 to 3
values per word size halt and every other value wins all its races. The value 2^(B−1) at the one-block word halts
for every machine and every B; the other losers differ by machine (11011110 for the 0RB/1RC pair, 11100010 for
1RB1RF_..._1RC---, 1010111 for 1RB1RF_..._1RE---, 101 at B = 4 for 1RB1RF_..._1RA---). The race is lost when the
counter's low part a at the anomaly reaches the word size B, i.e. when the counter shows a round number exactly at
an anomaly; in the run a looks like a coin-toss count (at most 18 while B grows past 1,200 in the 0LC machine).
So a random counter loses with chance about 2^(1−B) per anomaly, and B is now above 3,000. **V**, not S: no margin
argument can work, because one exact counter value per size always loses; what is left is an orbit condition (for
1RB1RF_..._1RE--- Lean already reduces non-halting to never meeting 2^(B−1)).

**No lone 1 is born in the rule-102 bulk** (1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB). Real: none from 8.5·10^6 to
5.2·10^13 steps. Perturbed: replacing words before the first defect with random words, 150 of 150 runs stay clear;
replacing all words between defects, 99 of 100; changing defects too, 92 to 94 of 100 (ctl-696 mutation tests). The
bulk behaves like independent coin-flip counters, and a halt needs a segment of at least 100 words all `110`:
chance about 2^-100 per trip. **V**.

**The rule-102 end layer never makes its halting pattern** (six machines). Perturbed adversarially: with both
parities allowed at every round trip (any bulk at all), 1,500,000 tails reached, 46 round trips deep, no halt
(`endlaws.py bfs`). It was classed **S** on that evidence, wrongly: 93 chosen bits do halt it (26 December, `py/endhalt.py`). The
search by breadth was too shallow, since a halt needs three defects close together. With fair bits the estimated chance is below
about 1 in 10^16 per return to the smallest right end, and it does not shrink. **H**.

**The five halt windows are never met** (two machines). Perturbed (window/NOTES.md items 25-29 in the project
folder): 1,000 random token words a.Y never halt, 1,199 of 1,200 random pure words flush, the real 160-cell prefix
with 2,000-token random tails always comes back pure; but random tapes with two junctions halt about half the time.
**S** for words with one junction, which is what the candidate invariant Inv(X) asks.

**Every carry comes back with a good signature** (two machines). Real: 0.7% of sweep turns reach the rough tail;
1,864 rough turns survived. Perturbed: steered runs with irregular phase lengths halt at 0.3 to 1% per reset, about
once per 8,600 rough turns; Lean now proves that the run's own tail halts when only the countdown X is changed
(NotTailOnly.lean). The true run's survival fits the same hazard per rough turn. **H**.

**Each round's defect dies within one visit** (1RB0LE_0LC0RA_1LE0RD_0RB---_0LF0LD_1LA0LF). Real: 3 or 4 visits
needed, 2^(k/2) available. Perturbed: on random digits a defect survives n words with chance 0.809^n, so 2^(-0.4k)
per round; a forced adversary kills the margin by round 219. Moved to the orbit tier on 7 December. **V / F**.

**Every B-overflow transient recovers** (1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC). New run (`bover_drive.py`, the
seam tracer): random block digits, t digits and G' at the end of E-mode, widths 9 to 13, blocks of 12 to 10,000
words: 1,140 of 1,140 reach a steady visit (final loop at most 3,246 bounces), the travelling `2 1` included. But
the transient tables of 7 December show that at w = 36 the travelling `2 1` reaches the far end of a block of
4·10^10 words and starts a new regime there, so the lemma as stated is false; the whole-tape model runs on to
w = 2,359 without a halt. **F**: the perturbations are right that the clean-up itself is robust; what fails is the
statement's "back to the same steady form".

**Every overflow cycle lands on another block list** (1RB1LE_1RC1LF_0RD1RD_1LE0RE_0LA0LB_---1LE). Perturbed: every
list of 1 to 4 blocks with small words (117,116 lists), 12,372 targeted run-outs and random lists, and 65,000 random
counter tapes: no halt. Coarser languages leak (30 of 20,000 random no-00 words halt; learned n-gram languages leak
0.5 to 2% of rounds). Was **S** on the list form. **V** since 14 December (README section of that date, `py/residues.py`): the open
statement is now "no overflow with a run of 16 or more" (EightLaw.lean, 14 December, runs 8 to 14; a run 12 or 14 halts only next to another run of 10 or more), and each timer's residue mod its decrement D(j) = 2·4^j is
fixed between refills and decides whether its run-out leaves a −1 timer. Lists of runs 2 and 4 with two, four or six
adjacent timers at residue D − 1 give a run 8, 12 or 16 in one cycle, and the machine halts from the run 16;
2,000 perturbed real vectors give 43 overflows with a run 6 in at most 28,000 cycles and no run of 8. So the lemma holds for the
real orbit by its residues, a coincidence of six neighbouring timers (for the statement and for a halt).

**The parity law of the 0-runs** (1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE). New run (`pump.c` restricted to this
machine's own grammar, results/parity_pump.jsonl): one block of 1s, one gap of 0s or one alternation changed by a
residue-keeping amount (±4 or ±12 cells, ±2 or ±4 copies of `01`): 0 of 800 halt within 2·10^7 steps. Changed by
+60 copies: 14 of 200 halt, all late (3·10^5 to 1.1·10^7 steps), all from blocks or gaps of length 2 mod 4 and
alternations. **H** for large changes, robust for small ones: the law is not a residue law alone, the sizes matter.

**Cursors always arrive with an even gap** (1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA---). Perturbed: 174 runs from
real snapshots with a run length or the budget changed (±1 to ±6, budget cut to 1 to 3), 2 to 3·10^9 steps each: no
halt; 600 random relaxed runs with heavy cuts: no halt; the relaxed search reaches `"110" |` but never `"1110" |`.
**S** (likely), with the relaxed language as the place to look for the invariant.

**Every pair of blocks stays neutral, or the charged pair is harmless** (1RB1RF_1LC0RE_1RD0LC_0LB0RA_1LD1RD_1RB---).
A charge on group i halts the model when group i runs out before its right neighbour, i.e. (at the plain decrement
rates) when n_i < 3·n_(i+1). New run (`charge_ratios.py`): in the real run at rounds 500, 2,000, 10,000, 30,000,
50,000 and 60,000, between 48% and 55% of the neighbouring pairs have n_i < 3·n_(i+1), and the median of
log10(n_i / 3n_(i+1)) is within 0.1 of 0. The real charge wins by a factor of about 1.6 in lifetime. So a charge
that lands on a random pair is close to a coin flip. **H**: whether the run halts depends on where the A phases put
their charges.

**No round's cascade halts at the word's right end** (three machines). The junk shapes are now classified in Lean
(lead16 patch: harmless iff the doubler's count is 2^j); the margin per j over 400,000 rounds is in
`py/junkmargin.py` of 1RB0LB_0RC0LD_1LD1RE_0LA0RF_1RB0RD_0RB---. Measured on 14 December (below): **H**.
For 1RB0LB_0RC0LD_1LD1RE_0LA0RF_1RB0RD_0RB--- (21 to 24 December), `11100` at the word end is a proved rule
(`vis_111e` in its `lean/Word.lean`). Its near-miss perturbations used to count every `111` met as a failure, and so
measured a hazard. They are rerun with the rule, and any other visit to `111` is simulated on the machine
(`c/nearmiss111.c`). Counts are changed by −2, −1, +1, +2, ×2 or ÷2 at one block start. 1.2M changed runs (depth 200,
20 rounds after, rounds to 200,000), 2.4M (depth 60, 30 rounds after, to 400,000) and 2.76M (depth 60, 4 rounds
after, to 460,000): no halt. That is **S** for this machine. A halt still needs a dangerous junk event, which the real
run has never had, followed by a count that stops exactly next to the junk or a junk `11` left inside the word.

**The phase orbit stays covered** (1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---). Perturbed: with residues free, a
halting tail is reachable in 108 phases; with residues random, 3·10^6 phases never halt. A halt needs 108 prescribed
residues mod 3 in a row. **V**.

**The zone never reaches the right end** (1RB0RE_1RC1RE_1LD1LC_0RB0LC_1RF0RB_---1RA). New run (`zone_pert.c`, the
bit model): from the real word at lap 200 or 2,000, one random bit of the first half flipped, or the whole first
1 to 45% of the word replaced by random bits, then 2,000 to 4,000 laps: 0 of 900 runs halt (2.0·10^6 laps in all),
and the smallest gap between the last copy-mode state and the word end stays at least 0.3 of the word (0.6 in the
real run). Small zones with short blocks do halt (`c/allwords.c`), so the danger is only at small sizes. Was **S**.
Moved to **V** on 9 December (brainstorm-20-dec09 item 15, the machine's README section "The zone front"): no
potential on a window of up to 16 bits at the zone front exists (an adversarial input drives the front 6 bits a lap,
exact), one flipped bit 1,000 places deep reaches the front within 128 laps, so no local invariant can work; but the
front's catch-up on the word's end is at most 94 bits in 10^6 laps and catch-ups get about half as frequent per 6 to
8 extra bits, while the margin grows by 1.16 bits a lap. A halt needs a catch-up of the size of the margin: **V**.

**The Pascal bulk never sends 303 copy bits in a row** (two machines). Real: the longest run is 17 sweeps. The bits
look like coin flips, so a run of 303 has chance near 2^-303 per sweep. **V**.

**Left the tier on 6-7 December.** No inside 000 in the (1110)^n particle system (frozen `2 0` seen 4 to 8 times
per run and one coincidence from a frozen `1 0` 2 to 6 times; 6 of 19,544 random particle words halt: **H**); the
block rules (near misses not a finite list); the F05 plan (the invariant is the whole question).

## The unmeasured entries (14 December 2026)

*brainstorm-50-dec14 item 50. Board at main 5ba7fa4: 47 entries had a dot in the odds column; 46 now have a class. Raw summaries:
[`tools/lemmaodds/results/unmeasured_dec14.txt`](../tools/lemmaodds/results/unmeasured_dec14.txt).*

| entry | tier | class | how |
|---|---|---|---|
| No cursor stalls as a 1110 before a separator | lemma | V | relaxed runs, 1.8·10^6 rounds |
| No round's cascade halts at the word's right end | lemma | H (S for one machine) | clean random words and word flips |
| Every change of stage returns to the stage layout | lemma | S | 2,430 swept changes of stage |
| F05 twin windows: ten pairs | pair | H | tape flips (tape-level) |
| RoundGood: six start-twin pairs | orbit | V | the walk of the first block |
| Two global events | nearly | S | flips inside the pair alphabet |
| Translated counters: the higher level | nearly | H | flips in the wall list (tape-level) |
| Closure with the leaf-versus-block bit | nearly | C | a certificate question |
| 39 other orbit entries | orbit | 32 V, 6 H, 1 · | from the halting set (heuristic, no run) |

**No cursor stalls as a 1110 before a separator** (1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA---). The lemma's own
model is the relaxed run of the machine's `py/relax.py`: the budget (the first run) may be cut at any round start.
`cursor_relax.py`, 300 seeds × 2,000 rounds at three cut rates (p, q) = (0.005, 0.3), (0.05, 1), (0.2, 1):
1.8·10^6 rounds and 9.1·10^5 cuts, **no halt and no `"1110"` directly before a separator**; a `"110"` before a
separator once (one seed, lightest rate); 2,605 round starts with 1111 at the lightest rate (odd arrivals, which walk
on). Earlier: the exhaustive cut search to 92 rounds reaches `"1110" |` only through a double separator `| |` at
small sizes and never halts; 174 snapshot perturbations and the budget cuts of `py/evencut.py` never halt. What a halt
still needs is a budget that ends in exactly the round when `| 1 "1110" |` stands, a chance of about one over the
budget (55,873 at the one odd arrival of the real run, and budgets grow). **V**.

**No round's cascade halts at the word's right end** (three machines; the PR 59 table
1RB0LB_0RC0LD_1LD1RE_0LA0RF_0RD1RF_0RC--- as reference). `visseed.c` is the visit simulator with a start word.
- *Flips of the real word* (round 5,000, 31,047 cells, the same word for all four tables). One random flip, 4,000
  rounds after (60 runs of 1RB1LD_0RC0LF_1LD1RE_0LA0RB_0RD1RB_0LD---): 15 halt in the first round after the flip,
  7 leave the simulator's count model, 38 run on with no 1011 and no halt. Two flips in the last 300 cells, 1,000
  rounds (600 runs): 186 halt in the first round, 0 later; 6 visits to 1011, all in the first round. A flip either
  breaks the word at once or is overwritten within a round, and the rare right-end events of the real run (about 5 per
  10^6 rounds) are too rare for these runs to see. So flips do not measure the lemma.
- *Clean random words* (`cascade_seeds.py`): `10` and 30 random tokens `000`, `100`, `1010`, the tokens every round
  leaves left of its stop (`lean/Shift.lean`), so the cascade invariant holds from the start. 300 words, 2,000 rounds:

  | table | halts | visits to 1011 | rounds of the halts |
  |---|---|---|---|
  | 1RB1LD_0RC0LF_1LD1RE_0LA0RB_0RD1RB_0LD--- | 130 | 21 | 2 to 24 |
  | 1RB0LB_0RC0LF_1LD1RE_0LA0RB_0RD0RF_0LA--- | 127 | 22 | 2 to 24 |
  | 1RB0LB_0RC0LD_1LD1RE_0LA0RF_1RB0RD_0RB--- | 0 | 46 | |
  | 1RB0LB_0RC0LD_1LD1RE_0LA0RF_0RD1RF_0RC--- (PR 59, halts on 1011) | 172 | | 2 to 25 |

  (Rounds for the 0LB tables are top visits / 2.) Every halt and every 1011 comes in the first 25 rounds, while the
  counts are small everywhere; from round 26 to 2,000 nothing happens in any run. In that regime a dirty stop is met
  one cell to the left (a halt) about six times as often as two cells to the left (a harmless 1011): 130 to 21.
- *The real run* has met 1011 at F − 2 twenty times in 4·10^6 rounds and never halted. Against the 6 : 1 of clean
  words, twenty harmless meetings in a row have chance about 7^-20 ≈ 10^-17, so the real right end is not like a
  random clean word: a proof needs what the run's history leaves at the right end, not an invariant of clean words.
  **H** for 1RB1LD_..._0LD--- and 1RB0LB_..._0LA--- (the board class). **S** for 1RB0LB_0RC0LD_1LD1RE_0LA0RF_1RB0RD_0RB---,
  whose clean-word runs never halt (its 1011 writes `0001`, and the junk 11 is harmless there): its lemma is the
  cheap one of the three.

**Every change of stage returns to the stage layout** (nine machines). The perturbation is already in
1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LE---'s `py/stage_change.py` (README of 1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB---):
`sweep` reruns 87 distinct changes of stage with all 27 choices of the three nearest left digits (2,349 changes) and
`settle` follows each for 200 events. Rerun here (`settle 10`, 81 more changes): no run halts, F is entered 80 times
and never on a 1, and every event off the stage law is the next change of stage or a carry into a junction. Every
perturbed change returns to the layout. **S**, with two notes: the sweep perturbs only the left digits and the
real-run phases, not narrow items or empty words, which are the open cases of the README; and it was run on the 1LE
table, so the other eight rest on sharing its stage law.

**F05 twin windows: ten pairs.** The condition is itself a window on the tape, so the test flips one random cell of
the visited span (`twin_window.c`). On the four 1RB0LC_0RC0RB_* pairs: the real run to 10^9 steps has 2 to 7
D-reads of a 1, all in the window `1 0 0 0 D>1 1`. After one flip and 10^8 steps (40 runs per machine), 8 to 11
runs read a 1 in D outside both windows, and only 1 to 3 of the 9 to 13 D-reads of a 1 after a flip are in a window;
the two machines of each pair give the same numbers. Almost every D-read after a flip fails. **H** (a tape-level test;
the condition being a tape window, it is the lemma's own model). Not run on the other six pairs (1RB0LC_0RC?RF_* and
1RB0RC_1LC0RD_*): their D reads a 1 outside both windows within the first steps, so the window must be meant in
the family's normalized state names there; their class is assumed the same.

**RoundGood: six start-twin pairs.** No new run: the entry's evidence already gives the model. The first block moves
by +2, −2, −4 at block-2 run-outs and is reset to a huge value by a rule in block 2 mod 18; RoundGood fails when the
walk hits bottom before a reset. From a first block of 304 or more the chance under uniform residues is 10^-20 or
less, and every reset raises the block again: **V**. The 0RA--- pair (first block 6) is a coin flip now (parting
odds about 0.5); it is the one to watch.

**Two global events** (1RB1RE_1RC0LD_1LB---_1RA1LD_1RA0RF_1RE0LC). The machine is a rewriting system on pairs, with
only the bits `0 = 01` and `1 = 11` left of the head. `flip_halt.c` from the tape at 10^8 steps (12,839 cells), one
flip, 3·10^8 steps, 100 runs each: a flip anywhere halts in 13 runs (10^4 to 10^6 steps later); a flip of the cell
before a 1 (it turns 01 into 11 or back and keeps the pair alphabet, tried at both parities) halts in 1 and 0 runs.
Perturbations inside the model almost never fail. **S** (only 3·10^8 steps after each flip).

**Translated counters: the higher level** (three G13 machines). One flip in the last 150 cells (the list of blocks
right of the wall) of the tape at 10^8 steps, 3·10^8 steps after, 100 runs each:
1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA 9 halts, 1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA 32 (8 of them 10^8 or
more steps after the flip), 1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC 0. **H** for the first two (a tape-level test:
a flip can leave the block grammar `1^(3k) 0`, so read it as an upper bound on the hazard).

**Closure with the leaf-versus-block bit** (1RB1LE_0RC1RC_0RD0RB_1RE0RF_1LA0LE_---1RB). The missing piece is one more
bit in a closure abstraction whose only spurious halt is known: a certificate question. **C**.

**The orbit tier, from the halting set** (heuristic, no new runs). An orbit entry's condition is an orbit question by
definition, so its class here only says what kind of coincidence a halt needs under uniform residues:
- **V**, a halt needs an exact equality or a power of two whose chance falls with the size of the numbers, or a
  positively drifting counter to come back to 0 (32 entries): Antihydra; N a power of two at a super step; the Euclid
  coincidence; the carry 2^t − 1 / 2^t − 2; the orbit of 4 on 5·2^k − k − 6; a power of two at the left end; G(4)
  before G(6) (both are power-of-two hits; only their order is a coin flip); m = 3b + 1; the zigzag's halting row;
  n + 2 and p + 3 powers of two; F10's critical frames; unary blocks used up together; D_k a power of two; the two
  counters' corner (margin at least 0.47·L bits); the fold map (71,642,514 events and 3,168,847 folds with no
  unmodelled anchor, so its per-event chance is below about 10^-7, not a fixed residue); m_j = 0; the bracket-free odd
  pool; 2u = v; the orbit of 1 on a threshold; exactly one pair; Q = 3M − 1 and its twin; the overflow on
  (d, M, 2^(d+1) + 1); the near-power-of-2 chain; Z_k with n = 12k + 9; the counter a (drift +3 a step); the wall
  counter y (only grew); E(x, 0) or E(x, 1) (a halt needs z = zHalt(x, k) exactly); every run even; the push run at
  a + 3 = 2^m; a first block of 1; A(a, a).
- **H**, a fixed chance at each of a few events, so the next event may well halt (6 entries): a phase ends in the
  halting residue (1/4 per phase); epoch maps (1/5 and 1/3 per epoch for the first two); three- and four-counter
  budgets (a parity at each budget run-out); event maps with a counter run-out (a residue or one of four end events
  at each run-out); the base 31/10 walk (one event, its place set by digits that look random); base-5 wall counters
  (measured: random ordinary wall tapes halt, through two mergers close together).
- **·**: small reductions to a two- or three-number orbit stays unclassed, since it groups fourteen separate
  questions: 7 are V (power-of-two carry, a power of two, Z(a, 2), u = v or v + 1, (p, p + 1), H's powers of two,
  the four exact differences), 4 are H (K even, the Doucette residue, n ≡ 1 mod 3, k even), and 3 were not read.

**What this changes for the work list.** The cheapest lemma-tier targets by this measure are the stage layout (S,
nine machines) and, inside the cascade entry, 1RB0LB_0RC0LD_1LD1RE_0LA0RF_1RB0RD_0RB--- (S); the pair machine of
"Two global events" (S) is the cheap one among the named pieces. The cascade entry's other two machines and the
F05 twin windows are H: no invariant of generic words or tapes can prove them.

## Reproduce

```sh
gcc -O2 -o pump tools/lemmaodds/pump.c
./pump 1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE 2e8 30 2e7 7 0,1,-1,2,12,-12,60     # one machine of the screen
PSET=1 ./pump 1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE 2e8 100 2e7 12 4,-4,12,-12,60  # parity law, runs only
gcc -O2 -o zone_pert tools/lemmaodds/zone_pert.c && ./zone_pert 200 2000 300 -0.45 3    # zone, random prefix
python3 tools/lemmaodds/charge_ratios.py 500 2000 10000 30000 50000 60000               # charged pair (minutes)
gcc -O2 -o seam holdouts/1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC/c/seam.c && python3 tools/lemmaodds/bover_drive.py 9,11,13 w+3,4*w,200 100 1
gcc -O2 -o visseed tools/lemmaodds/visseed.c
python3 tools/lemmaodds/cascade_seeds.py ./visseed 1RB1LD_0RC0LF_1LD1RE_0LA0RB_0RD1RB_0LD--- 2000 300 30 2   # cascade, clean words
python3 tools/lemmaodds/cursor_relax.py 1 300 2000 0.005 0.3                                              # cursor stalls
gcc -O2 -o twin_window tools/lemmaodds/twin_window.c && ./twin_window 1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RE--- 1000000000 100000000 40 3
gcc -O2 -o flip_halt tools/lemmaodds/flip_halt.c && PAR=1 ./flip_halt 1RB1RE_1RC0LD_1LB---_1RA1LD_1RA0RF_1RE0LC 100000000 300000000 100 7 0
```
