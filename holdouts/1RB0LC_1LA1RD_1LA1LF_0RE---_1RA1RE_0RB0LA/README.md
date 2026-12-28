# 1RB0LC_1LA1RD_1LA1LF_0RE---_1RA1RE_0RB0LA

bbchallenge id 124153, group G08 (two-sided sqrt growth). Whether it halts from blank tape is **open**. Pages:
[`explainer.html`](../../pages/holdouts/1RB0LC_1LA1RD_1LA1LF_0RE---_1RA1RE_0RB0LA/explainer.html), [`proof-status.html`](../../pages/holdouts/1RB0LC_1LA1RD_1LA1LF_0RE---_1RA1RE_0RB0LA/proof-status.html), both built from
[`status.json`](status.json).

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0LC |
| B | 1LA | 1RD |
| C | 1LA | 1LF |
| D | 0RE | --- |
| E | 1RA | 1RE |
| F | 0RB | 0LA |

## What it does

A bouncer over runs of `01`. Both ends grow like the square root of the step count.

**Where it can halt.** Only in D reading a 1. D is entered only from `B>1` (1RD), so the machine halts exactly when
`B>1 1` occurs. In the first 10^8 steps D is entered 10,419,815 times, always onto a 0 (`c/haltwatch.c`).

**The tape** (`py/snapshots.py 3e7 L 60`, every 60th left-end record):

    1448288 A>0 10110110 (01010010101)^85 01010010110 (01)^5 0 (01)^8 0 (01)^8 0 (01)^5 0 (01)^8 001010 ...
    1705608 A>0 (10101010100)^78 (10)^11 (01)^5 0 (01)^8 (00101010101)^4 (01)^6 0 (01)^5 ...
    ...                (69, 61, 53, 44, 36, 27, 18, 9 at the next samples)
    4678768 A>0 01011001010 (01)^11 0 (01)^5 0 (01)^8 (00101010101)^4 ...

Runs of `01` separated by single 0s, lengths mostly 2, 3, 5, 8, 11; `01010010101` is a run of 2 then a run of 3. The
block at the left end grows and is eaten back, about nine words per sixty left-end visits, again and again (116 words at
step 26,755,844, 339 at step 38,516,556).

## What is proved (Lean)

The generated `lean/Blank.lean`: the halting configurations, no halt in 10^4 steps (kernel) and 10^7
(`native_decide`). Since 9 December 2026 also the sweeps, one steady cycle of the ends and the reduction to its exit
(`lean/Macro.lean`, `Cycle.lean`, `Steady.lean`, `Entry.lean`; see the decode below), and since 27 December no halt in the first 2.5&middot;10<sup>13</sup> steps
(`lean/FarA.lean`, `native_decide`; see the last section but one).

## Computed / observed

- No halt in 10^9 steps (`tools/c/triage.c`).
- The halt-entry counts (`c/haltwatch.c`) and the run picture (`py/snapshots.py`).

## Open, and next steps

- The eating of the end block looks regular: a symtm rule for one left-end visit with the block as
  `(01010010101)^m` should be provable, once the right part of the tape is understood well enough to be a context
  the head crosses and comes back from.
- What the cycle does to the run lengths of the rest of the tape is the real question.

## Write-only test at the left end (27 November 2026)

The end-signature screen of 27 November listed this machine's left end as a candidate for a finite end controller
beside a write-only bulk, the structure of DeepMind's proof of 1RB0LD_1LC0RE_---1LD_1LE1LA_1RA0LF_1LC1RE. The direct
test (10^9 steps; a trip leaves a 24-cell window at the end and goes more than 1,000 cells further): **passes, but only because the trips are plain sweeps**.
Computed, not proved: the return state (A, C or F) of all 7,112 deep trips from the left end is fixed by the end word and at most 2 more cells, and at every boundary of the tape the return state of a rightward trip is fixed by 8 cells (64 million deep trips, 236 classes by 16 cells). But a trip takes 5.1 steps per cell of depth. Around step 2.6 million three full sweeps and four short trips repeat at the left end with the same seven end words, and the tape grows by 22 cells per repeat. The left end is periodic, and the halt (`B> 1 1`) can only happen inside the bulk during a sweep, where a finite controller at the end says nothing. Details and the other 11 candidates: [`recent-proofs/followup/write-only-test.md`](../recent-proofs/followup/write-only-test.md).

## Decode (9 December 2026): a queue of tokens carried by the sweeps

**Representation.** Write t<sub>k</sub> = `(01)^k 0`. Between the two ends the tape is a list of tokens t<sub>k</sub> with
k = 2 mod 3 (2, 5, 8, 11, ...). The block `(01010010101)^m` of the old notes is a run of t<sub>5</sub> = `(01)^5 0`
read from another phase, not runs of 2 and 3.

**Sweeps (Lean, `lean/Macro.lean`, for every token list).**

| rule | from | to | steps |
|---|---|---|---|
| right, one token (`rsweep_tok`) | `011 A> (01)^(3j+2) 0` | `(01)^(3j+1) 111 011 A>` | 32j + 5 |
| left, one token (`lsweep_tok`) | `(01)^(3j+1) 111 <A` (head on the last cell) | `<A (10)^(3j+1) 010` | 6j + 5 |
| shift (`wt`) | `010 (10)^(k-1) 010` | `(01)^k 0 010` | (equal words) |

`rsweep` and `lsweep` cross any list of such tokens; with `wt` a round trip gives the same token list back, shifted
six cells left. Tokens with k not 2 mod 3 change the phase of the right sweep (k = 0 mod 3: B with `111` behind,
which turns at the next token, a wall; k = 1 mod 3: E with `110` behind, then A with `101`, which crosses only t<sub>1</sub>
and t<sub>2</sub>); this is computed (`py/steady.py` has the token parser), not in Lean.

**The ends: the first steady regime (Lean).** With GL = `10111110111110101010101010111011` (blank to its left) let

    X(a, M, b) = GL A> t2^3 t5^a M t5^b t2      (blank to the right; M any list of tokens of k = 2 mod 3)

Then (`lean/Cycle.lean`, `cycle`, and `cycle_pass` for a middle that changes, generated by `py/cycle_lean.py`; `lean/Steady.lean`)

    steady_cycle : X(a+1, M, b) -> X(a, M, b+3)  in 1389 + 144 (a + b) + 3 (rcost M + lcost M) steps
    steady_run   : X(a, M, b)   -> X(0, M, b + 3a)

where rcost and lcost sum 32j+5 and 6j+5 over the tokens t<sub>3j+2</sub> of M. One cycle is three round trips: the left
end eats one t<sub>5</sub>, the right end appends three. The proof runs the machine symbolically with the bulk as one
opaque block: the ten concrete pieces near the ends (1,389 steps) are `rfl` computations in which the bulk is a
variable tape, and the sweeps over the bulk are `rsweep`, `lsweep` and `wt`.

**From blank tape (Lean, `lean/Entry.lean`).** `start_steady`: after 47,003 steps the run is at X(21, M, 3) with
M = t2<sup>3</sup> t8 t2<sup>3</sup> (list simulator, `decide +kernel`). `halts_iff_steady_exit`: the machine halts from blank
tape if and only if it halts from X(0, M, 66), reached at step 215,402, where the left end has eaten the whole
t<sub>5</sub> block and meets M. `py/steady.py` finds all 22 configurations X(a, M, b) of the run (a = 21 down to 0)
at exactly the predicted steps.

**After the first regime (computed, not proved).** The left end rewrites the front with other tokens and walls, and
the run goes on as a queue: end gadgets (and walls inside the tape) eat or append t<sub>5</sub> tokens in long steady
regimes (blocks of up to 1,694 t<sub>5</sub> by step 7&middot;10<sup>8</sup>; at step 937,649,352 the canonical left end is
`11011 A> t2 t5^1351 ...`), separated by irregular events. The X-regime with GL itself occurs only once in
1.72&middot;10<sup>10</sup> steps (`c/xcount.c`). Of 76,746 visits to a new leftmost cell in 1.72&middot;10<sup>10</sup> steps,
5,055 (in 549 episodes) are irregular (`c/episodes.c`), a number growing roughly like t<sup>0.2</sup>; 40 piece types
occur in 10<sup>9</sup> steps (`c/types.c`), new ones still appear rarely.

**Halting condition.** D reading 1, entered only by `B>1 1`, that is `A> 0 1 1` or `F> 0 1 1`. A standard sweep
never makes it (the sweep lemmas run without halting); it needs an irregular event at an end or a wall (a standard
right sweep that reached a token such as `0110110` would halt there). No such event has occurred.

**Odds.** Route "proof", outlook unknown: the bulk is proved; a halt needs a local word no event has produced, and the
only bound is the rule of three (at most about 6&middot;10<sup>-4</sup> per irregular left-end visit).

**Open.** The end-gadget states after the first regime and their transitions as rules on the token queue (the
generator takes any end words), and a closed token grammar that the irregular events never leave.

## One family with its same-table twin (25 December 2026)

`1RB1LC_1LA0RE_0LD---_1LB1LD_1RB1RF_0LA0RB` is this table started in state B, in a mirror. Its run
enters the steady regime too, with the same middle M = t2<sup>3</sup> t8 t2<sup>3</sup>: X(13, M, 2) at step 26,362. So
(Lean, `lean/Family.lean`, kernel only):

| machine | halts from blank tape if and only if this halts | theorem |
|---|---|---|
| `1RB0LC_1LA1RD_1LA1LF_0RE---_1RA1RE_0RB0LA` | X(0, M, 66) | `halts_iff_steady_exit` |
| `1RB1LC_1LA0RE_0LD---_1LB1LD_1RB1RF_0LA0RB` | X(0, M, 41) | `H107251.halts_iff_family` |

**Past the first regime.** `family_run`: for every token list js, `GL A> t2^3 M t5^41 js t2` reaches an explicit
configuration `after js`, by 81,787 steps near the ends and 50 sweeps over js. js empty is the twin's run,
js = t5<sup>25</sup> this machine's. The proof is one evaluation of a simulator that keeps js as an unknown block
(`lean/Bulk.lean`, `bsteps_sound`).

**The end states, one table** (`py/end_table.py table`, 2&middot;10<sup>9</sup> steps each; "left" and "right" as in this
machine, the twin is mirrored). A regime is a stretch of visits in which the 60 cells at the end repeat.

| end | period (visits) | the end moves out, per period | regimes / visits, this machine | regimes / visits, twin |
|---|---|---|---|---|
| left (eats) | 3 | 7 cells | 26 / 9,275 | 41 / 8,361 |
| left | 4 | 7 cells | 10 / 218 | 13 / 317 |
| left | 5 | 7 cells | 1 / 127 | 1 / 77 |
| right (appends) | 1 | 5 cells | 42 / 9,017 | 42 / 9,042 |
| right | 1 (another word) | 5 cells | 2 / 77 | 2 / 77 |
| right | 7 | 23 cells | 6 / 252 | 6 / 252 |
| right | 6 | 15 cells | 1 / 38 | 1 / 38 |

These are all the regimes; the other visits (2,355 and 3,389 at the left, 1,971 and 1,967 at the right) are irregular.

**The same list for every b** (`end_table.py family`, 3&middot;10<sup>9</sup> steps from X(0, M, b), b = 31 to 36, 41, 66;
measured; the first two rounds are proved, below). Cut the visits into regimes and the irregular stretches between them. The first 97 pieces at the
left and 99 at the right (all that b = 66 completes) are the same for all eight values, except for six lengths, with
j = b &minus; 31: 86 + 6j, 206 + 30j, 1095 + 150j visits at the left, 34 + j, 165 + 10j, 364 + 50j at the right. The factor
of j grows by 5 from one to the next, except for 1 to 10 at the right. For small b the list differs (b = 22 leaves it after 14 pieces at the left),
so the two machines may still part later.

**Two rounds, for every b** (Lean, `native_decide`). The run from X(0, M, b) reaches

| round | for | tape | t<sub>5</sub> block | visits to the left end since X | theorem |
|---|---|---|---|---|---|
| 1 | b &ge; 36 | F | 5b &minus; 175 | 6b + 95 | `first_round` |
| 2 | b &ge; 41 | G | 25b &minus; 988 | 36b + 388 | `second_round` |

F and G are two fixed tapes, each with one block whose count depends on b (`F`, `G` in `lean/Rounds.lean`). So for b &ge; 41
X(0, M, b) halts if and only if G(25b &minus; 988) does (`halts_iff_G`): this machine halts from blank tape if and only if
G(662) halts, the twin if and only if G(37) halts. That is about 1.07&middot;10<sup>8</sup> and 4.5&middot;10<sup>7</sup> steps after X.

- *Method.* `lean/Sym.lean` is a simulator on tapes with blocks t<sub>3j+2</sub><sup>n</sup>, n = linear in unknowns, that crosses a
  block in one move; `check_sound` proves it, with a loop rule (one symbolic period proves any number of them). For
  b = b<sub>0</sub> + 3i each round is a run, a loop, a run, a loop and a run; the loops repeat 3 + i and 163 + 5i times in round 1,
  2 + 5i and 823 + 25i in round 2 (first class mod 3). `py/rounds_lean.py` finds them and writes the Lean files.
- *Small b.* Below b = 133 (round 1) and 142 (round 2) every b is run by itself. Round 1 fails for b = 34 and 35.
- *Trust.* The simulator is proved in the kernel; its runs, about 1.5&middot;10<sup>9</sup> moves, use compiled code.
  `lean/check.sh` checks round 1 for b &ge; 133, 66 and 41; `lean/check_big.sh` (about 5 minutes) all the rest.
- *Limits.* The regime of 1095 + 150j visits and all that follows lie after G; rounds 3 and 4 are proved further down (`lean/RoundsFour.lean`), the rest is measured. G is not of the
  form X or F, and no later round returns to an earlier form (below), so this is no induction: both machines stay open.

**No round comes back to an earlier form** (`c/returns.cpp`, measured). An induction needs a round that ends in an earlier
form with a larger count. Two tapes at arrivals at the left end have the same form if they are the same list of runs of tokens
once the lengths of the runs are ignored.

- For b = 36 to 67 (2&middot;10<sup>9</sup> steps each) and b = 41, 50, 66 (1.2&middot;10<sup>12</sup> steps, 277,000 arrivals each) a form
  comes back only while a regime lasts, at most 3 arrivals after its last visit, and never after the regime has ended.
- The run does pass one simplest tape in each round, at about the same place for b = 41, 50 and 66:

| round | arrival (b = 41 / 66) | runs of tokens | longest list of equal runs shared with the round before |
|---|---|---|---|
| 1 | 276 / 301 | 79 | |
| 2 | 1,566 / 1,842 | 290 / 289 | 8 |
| 3 | 7,125 / 8,650 | 758 | 13 |
| 4 | 34,244 / 42,023 | 1,361 | 56 |
| 5 | 161,444 / 200,469 | 2,236 | 75 |

  So each round so far writes a new, longer fixed part, and an induction on the count alone has nothing to start from.
- Each end by itself does come back: in 10<sup>10</sup> to 10<sup>11</sup> steps (b = 41) the last 240 runs at the right end, and the first
  120 at the left, agree (run lengths ignored) with those of a tape at a quarter of the steps or earlier, but both ends
  together only for 60 runs.
- A later return is not excluded.

**How one round's list makes the next** (`py/round_rule.py`, `c/wordmap.cpp`, measured). Time is counted in arrivals at the
left end. With both ends at rest everything moves at a constant speed, in cells a visit:

| left end | tokens | walls (groups of cuts `11`) | right end |
|---|---|---|---|
| &minus;7/3 | &minus;6 | +16 | +5, writing one t<sub>5</sub> a visit |

- So a word written at visit t is eaten at about 3t. The left end turns it into walls, which reach the right end at about 5t
  and write a new word there. This is where the factor 5 between rounds comes from: a long run t<sub>5</sub><sup>n</sup> between two
  words becomes one of about 5n.
- *One word alone.* On the tape S t<sub>5</sub><sup>N</sup> word t<sub>5</sub><sup>M</sup> R the new word does not depend on N and M (16 words, 2 rest
  states at each end, 4 pairs N, M: no exception in 64 cases). While the left end stays in its usual rest state the new
  word ends at visit 5t + c exactly, with c fixed by the word and the state of the right end. With a, b, c, d =
  t<sub>2</sub>, t<sub>5</sub>, t<sub>8</sub>, t<sub>11</sub>: a &rarr; aaa c a c aaa, aa &rarr; nothing, ababa &rarr; aaa c a c a c aaa. Each end has only two rest
  states in all these tests.
- *With words behind it.* The walls cross all later words before they reach the right end, and this changes what they
  write: a with one a behind it gives ababacabaa, with two, three or four of them ababacababa. So the rule is a map of a
  word and all that lies behind it, not of the word alone.
- *Not closed so far.* Cut at runs of 20 or more t<sub>5</sub>, the simplest tapes of rounds 3, 4 and 5 (b = 41) have 27, 48 and 98
  different words, of which only 1, 7 and 10 were on such a tape before. The longest word has 114, 125 and 125 runs.

**Walls and words** (`py/wall_table.py`, `c/crossing.cpp`, measured; tapes of b = 41 and 66 at 10 visits from 3,000 to 20,000).

- *Kinds of walls.* Cut at runs b<sup>2</sup> or longer, 78% of the 887 wall groups are one of three: P2, P3 and D. P<sub>k</sub> is a
  double wall `<4>' <2> b (a c)^k <4>' <2> a`: b before and behind it, k pairs a c inside. D is
  `<4>' <2> b a c a c <4>' <2> <4>' <2> a^2 c a c a c <4>' <2> a`.
- *One group through one word.* P0 to P4 and D were sent through 96 words of the tapes and 7 freshly written ones. The outcome
  depends only on the parity of the run between them (one or two exceptions a kind):

| group | nothing changes | only the word changes | the wall changes | no answer |
|---|---|---|---|---|
| P0 | 143 | 50 | 3 | 10 |
| P1 | 143 | 50 | 6 | 7 |
| P2 | 143 | 50 | 6 | 7 |
| P3 | 143 | 50 | 6 | 7 |
| P4 | 143 | 50 | 6 | 7 |
| D | 100 | 91 | 11 | 4 |

  Where the wall changes, P<sub>k</sub> can lose two pairs: P2 meets aaa c a c aaa at an odd distance and leaves as P0.
- *Settled words.* 50 of the 96 words, 80% of all occurrences, are changed by none of these groups. A new word is changed
  by the first walls that cross it: aaa c a c aaa can become aba b<sup>3</sup> ababa, the second commonest word in a longer sample.
- *The table can be used twice.* Two groups through one word gave what the table says for one after the other in all 2,699
  tests that had an answer (41 had none, 188 were left out because the first crossing was not simple). So the words behind a word matter
  only because their walls cross the new word later.
- *Parity.* The run between two groups on a tape is even in 247 of 260 cases.
- *Not closed.* Take a word, its new word, let P2 cross at even distance until nothing changes, and repeat. From ababa
  the longest word has 13, 49, 149 and 399 runs after rounds 1 to 4; in round 5 a wall changes and the count stops. This is a
  simplified run (only P2, only even), but it shows no sign of a finite list of words.
- Each of these words starts with the one before it (the last with the first 133 of its 149 runs). The next section gives
  the rule behind this.

**A recursive rule for some words** (`py/word_recursion.py`, `c/follow.cpp`, measured). Let T<sub>k</sub> = `a b a b a (c a)^k b a b a`
and V<sub>k</sub> = `a b a b^(2k+1) a b a b a`.

- *Rule.* If all runs of b between the words are odd and long enough, one round does

      T_k  ->  T_2 b^3 T_(5k-3) b^5 T_1   (k >= 1),        b^g  ->  b^(5g-10)

  This held in 20 of 20 tests (10 values of k from 1 to 20). If the run behind T<sub>k</sub> is even, the same list comes out with V in
  place of T (20 of 20).
- *The machine follows it.* Start from four equal words, 101 b apart, between the two ends at rest. Behind the left end the
  tape is a list of T<sub>k</sub> after round 1 for the words `a b a b a`, `a`, `c b c b c` and `a b a b a b a`. In rounds 2 and 3 all finished
  pieces are those of the rule (up to 1,399). With `a b a b a` 41 apart this also holds in round 4 (1,539 pieces). The last
  word of each tape is left out, because later walls still have to cross it.
- *The real tapes are different.* On the simplest tapes of rounds 3 and 4 for b = 41, none of the 132 words contains a
  T<sub>k</sub>. Of the 59 different words with at most 30 runs, 13 (41 of 116 occurrences) lead to a list of T<sub>k</sub> when four copies
  stand alone on a tape 151 apart. The commonest that do not are V<sub>1</sub>, V<sub>2</sub> and `a b a`.
- The next section says where V<sub>k</sub> comes from and what it turns into. Separately, the rule for T<sub>k</sub> could be proved in Lean; it would show that this table never
  halts from such a test tape, which says nothing yet about the two machines.

**The sister words V<sub>k</sub>** (`py/word_sister.py`, measured).

- *Where they come from.* One wall group through one word, k = 1 to 12, distances 60 to 65, P<sub>0</sub> to P<sub>13</sub> and D: D always turns
  T<sub>k</sub> into V<sub>k</sub>, P<sub>j</sub> does so at odd distance and changes nothing at even distance, and V<sub>k</sub> is never changed. No exception
  in 1,080 tests for each family.
- *What the words send out*, read from left to right: `a b a` sends D, `a b a b a` sends P<sub>3</sub>, T<sub>k</sub> sends P<sub>2</sub> b<sup>6</sup> P<sub>5k&minus;2</sub> b<sup>4</sup> P<sub>3</sub>
  and V<sub>k</sub> sends P<sub>3</sub> b<sup>10k&minus;4</sup> D. So V<sub>k</sub> acts as the two words `a b a` and `a b a b a`.
- *Which family.* Words `a b a b a` with one to five words `a b a` anywhere behind them all give V<sub>2</sub> (20 of 20 tapes), and
  with none they all give T<sub>2</sub> (4 of 4). On the simplest tapes of rounds 3 and 4 for b = 41 the last piece `a b a` has no word behind
  it, so nearly every new word is met by a D. This fits that no T<sub>k</sub> is seen there.
- *One `a b a`* followed by 9, 16 or 30 words `a b a b a` (151 apart) settles: its image is `<29> b c^2 (b a)^10 (c a)^370 b a b a`, and the words behind it
  give T<sub>2</sub> as before.
- *Many copies of V<sub>1</sub>* do not settle. Let r be the number of words from here to the end of the old tape, and
  H = `<29> b c^2 b^3 c b^3 c b^3 c b^2 c`. Each six words, down to r = 12 (24, 25, 30 and 31 copies), give the six words

      H b^7 c b^(r-3) a b a b a b a
      <29> b^2 c b c d <35> b^3 c <41> <29> b^2 d c^2 b^3 d b c b^10 c b c^2 b^(r-4) a b a b a
      d c b d b^2 c b c^2 b^(r-5) a b a b a
      a b a b a,   V_1,   V_2

  For k = 2, 3, 4 the first word is `H b c^2 b^(10k-6) c b^2 c b c^2 b^(r-3) a b a b a` (6 of 6 tapes with r = 10k + 6 and 10k + 9); the words after it
  were not put in a rule. Every later word moves the last piece by one b, so an image is not a function of V<sub>k</sub> alone.
- The next section gives the rule behind these counts.

**A rule with charges** (`py/charge_rule.py`, measured). Give a piece of 11 + 6q cells the charge q: a = -1, b = 0, c = 1, d = 2,
`<29>` = 3, `<35>` = 4. The pieces of the tape are numbered places. When a wall group passes, counted from the group:

  1. a charge -1 at an odd place hops one place to the right, and at an even place it stays;
  2. if the group is D, every positive charge then moves one place to the left;
  3. charges that meet are added, but a place holds at least -1: of two charges -1 one goes on to the right.

- *One group, one word.* P<sub>2</sub>, P<sub>3</sub> and D, at even and odd distance, give the word of the rule in 8,223 of 8,223 tests with random
  words, and in 570 of 570 with the words of the tapes of b = 41 and 66. Left out are the cases where two charges -1 meet and
  a third is at most two places further on: there it holds in 30 of 261 random tests and in 0 of 6 with words of the tapes,
  and new pieces or walls appear.
- *Whole tapes.* Add one word (`a`, `a b a` or `a b a b a`) to a random list of 12 to 21 words. The rule gives the new image from the old one
  in 120 of 120 cases if the images of the last 10 words are left out; for 8, 6 and 4 words in 117, 111 and 90.
- *What it explains.* c and a cancel (1 - 1 = 0) and a d becomes b c. Only D moves positive charges, and only `a b a` sends D, so a
  gap between a positive charge and an a behind it grows by one for each later `a b a`; these are the counters above. In a run (c a)<sup>k</sup>
  the next D cancels everything but the two ends. T<sub>k</sub> becomes V<sub>k</sub> in the same way. After many D a word has all its positive charges at the left and all
  its a at the right.
- *What is missing* is the right end, where new pieces are written and three charges -1 often stand together. The next section
  has a rule for it.

**One wall at a time** (`py/one_wall.py`, measured). P<sub>j</sub> is two walls and D is four. A single wall is simpler than a group. Take the
cut `<4>' <2> a` as one place. The wall runs over the places in pairs (first, second):

  - first &ge; 0: (first, second) becomes (first - 1, second + 1);
  - first = -1: nothing changes.

- *Bad meetings.* This is right for 2,848 of 2,848 random words with charges -1 to 5, except when the wall meets three charges
  -1 in a row, the first of them as the first of a pair (0 of 152). In plain b a wall leaves a c a c a c ... behind, and the
  next wall turns that back into b. Two walls with opposite pairs give the rule for P<sub>j</sub> above.
- *A finite automaton.* For words of charges -1, 0, 1 a wall is a finite automaton with 42 states, bad meetings included. It was
  read off from the machine and is right for 1,500 of 1,500 random words of 27 to 52 places. With charges of 2 and more the search did not end.
- *The right end.* Each wall that arrives writes `a a a`, and the end adds one b a visit in between. If d is the number of cells between
  one wall and the next, the next `a a a` stands floor(d/11) + 2 places behind the one before, and its first a is the first of a pair for that wall.
- *Whole images.* From the distances of the walls that the left end sends, these rules give the image of a random list of words
  (a, ababa, cbcbc, T<sub>1</sub>, T<sub>2</sub>, 90 to 130 b apart) right to the last piece in all 54 of 120 lists without a bad meeting. The other 66 have one.
- *`a b a` leads to one:* the third wall of D meets the `a a a` of the first. In 60 lists of words `a b a b a` and `a b a` there is a bad
  meeting exactly when there is an `a b a`; the 14 others are right to the last piece.
- *A bad meeting can halt the machine.* From S b<sup>60</sup> wall b<sup>11</sup> w b<sup>300</sup> R with w = `a^3 d^3 b a^3 d c a^3 d b a` the machine halts after 316,588 steps (plain step by step
  run). With words of charges -1, 0, 1 only, the automaton has no halt. Whether such a word ever stands in front of a wall in the runs of the two machines
  is not known; the next section looks at what they have met so far.

**Bad meetings in the runs** (`py/bad_meetings.py`, `c/meetings.cpp`, measured; X(0, M, b) up to arrival 171,000).

- *The search* looks at every wall at every arrival at the left end. On 3,000 random test words it found 627 of 629 bad meetings, with no
  false alarm.
- *How many:*

| arrivals | 0 to 1,250 | to 2,500 | to 5,000 | to 10,000 | to 20,000 | to 40,000 | to 80,000 | to 160,000 | to 171,000 |
|---|---|---|---|---|---|---|---|---|---|
| b = 41 | 28 | 29 | 5 | 37 | 64 | 76 | 103 | 219 | 8 |
| b = 66 | 26 | 31 | 3 | 33 | 11 | 135 | 7 | 199 | 67 |

  They do not die out, but there are fewer per arrival. The largest charge in the first 40 places in front is 4.
- *The same in both runs.* Of the first 512 bad meetings, 500 are the same words in the same order for b = 41 and 66, at other
  times. Every word met for b = 66 is also met for b = 41. With other numbers of copies, compared with b = 41: 538 of 569 for b = 30, 539 of 551
  for b = 53, 338 of 346 for b = 90, but 247 of 569 for b = 22. So b seems to change only the distances, once it is large enough, and the two
  machines should halt together or not at all.
- *Far from halting.* No word shares more than the first 4 of 18 places with the word that halts. Of 9,000 random words of 40 places that start with
  `a a a`, none halts either. This does not exclude a later halt.

**The same tape up to one gap** (`lean/RoundsFour.lean`, `native_decide`; `py/same_tape.py`, measured).

- *Proved.* K(n) is one fixed tape with a single gap of n pieces. X(0, M, 66) reaches K(17733), X(0, M, 41) reaches K(2108), and X(0, M, b)
  reaches K(625b &minus; 23517) for every b &ge; 240. So this machine halts from blank tape if and only if K(17733) does, the twin if and only if
  K(2108) does (`halts_iff_K_A`, `H107251.halts_iff_K`). Other numbers below 240 are not covered: some loops of the symbolic
  run need b &ge; 238.
- *Measured.* The gap at the places compared (arrivals at the left end since X):

| round | arrival | runs of pieces | gap | the same tape for b = |
|---|---|---|---|---|
| 2 | 36b + 1275 | 717 | 25b &minus; 1010 | 41, 53, 66, 90, 120 |
| 3 | 186b + 4569 | 1532 | 125b &minus; 5113 | 41, 42, 53, 66, 90 |
| 4 | 936b &minus; 1776 | 2020 | 625b &minus; 23515 | 38, 39, 40, 41, 53, 66 |
| 5 | 4686b + 10722 | 6424 | 3125b &minus; 88914 | 38, 39, 40, 41, 53, 66 |

- *Why.* While the left end eats a long gap, the rest of the tape comes to rest, in a form that does not depend on the length of the gap.
  How long the gap has to be is the subject of the next section.
- *What is missing for "they halt together".* The same in every later round. The tapes of those rounds are not known. If the rounds went on
  like this for ever, neither machine would halt; if one round of the common tape ends in a halt before its gap matters, both halt.
- *Trust.* As for the first two rounds; about 6&middot;10<sup>9</sup> moves, `lean/check_four.sh` (about 5 minutes on 4 cores).

**How long the gap has to be** (`lean/Walls.lean`, proved in the kernel; `py/gap_length.py`, `c/gaps.cpp`, measured).

- *One wall, proved.* A wall is `010110`. For any tokens x, y, z (t<sub>3j+2</sub> written as j) one round trip turns
  `wall x y z+1` into `x y+1 wall z`, on any tape (`pass_wall`). Pieces the head crosses like this change independently (`Pass.append`).
  So a wall crosses 2n tokens in n visits if every second one is not t<sub>2</sub> (`cross`). This is the rule for one wall of
  `py/one_wall.py` for a wall that meets no charge -1 in the places it takes from. The case z = -1 in those terms, and the bad meetings, are the subject of the next section.
- *In the machine, proved.* The cycle of the left end holds for any middle the head crosses so (`cycle_pass`, `eat_gap`): while the left
  end eats m tokens t<sub>5</sub>, the rest makes 3m visits on its own. A wall 6m tokens away from the end of a word has then crossed them (`wall_leaves`).
- *Bound for the settling time.* The right end moves away one place a visit, so a wall with D places in front of it reaches the right end
  after about D visits. A gap of N pieces lasts 3N visits. With C places behind the gap the last old wall is out before the gap is gone if C &le; 2N.
- *Compared with the runs.* The last old wall is out at about arrival 61b + 4600, 311b + 21740 and 1561b + 99550 in rounds 2, 3 and 4, and the gap
  is gone at 186b - 90, 936b - 4002 and 4686b - 27984. So the tape settles in time for b &ge; 38, 42 and 41. For b = 66 there is
  much room. For b = 41 it fails in round 3, by about 120 visits.
- *Settling is not needed.* The tape is the same for much smaller b. The length of the gap when the last wall has left it:

| round | gap gone at arrival | b = 24 | 25 | 26 | 41 | 66 | more for each copy | zero at b = |
|---|---|---|---|---|---|---|---|---|
| 1 | 36b + 279 | none | none | 19 | 144 | 352 | 8.33 | 23.7 |
| 2 | 186b - 90 | 17 | 59 | 100 | 725 | 1767 | 41.67 | 23.6 |
| 3 | 936b - 4002 | 65 | 274 | 482 | 3607 | 8815 | 208.33 | 23.7 |
| 4 | 4686b - 27984 | 222 | 1264 | 2305 | 17930 | | 1041.67 | 23.8 |
| 5 | 23436b - 156840 | 873 | 6081 | 11289 | | | 5208.33 | 23.8 |

  Gaps shorter than 12 are not looked for. For b = 24 to 44 the tape of rounds 3 and 4, without the gap, is found in the run for b = 41 or 66, piece by piece (arrivals up to 36,000);
  for b = 12 to 22 no tape is shared with b = 24. Round 5 was foretold from b = 24: 6,081 for b = 25 near arrival 410,816; it was found at 410,817.
- *Why, as an argument and not a proof.* Walls go through a gap from left to right, and the tokens on its right are eaten only after the gap. So nothing
  comes back through a gap, and a longer one delays the walls but does not change their order.
- *What is missing.* (1) This argument for all that happens on the tape, bad meetings and both ends included. (2) A bound for what the
  gap loses: from one round to the next it is five times as long, less 18, 105 and about 235 pieces for b = 41 after rounds 2, 3 and 4 (the last taken from b = 24 to 26). The limit
  23.8 has moved by 0.1, 0.1 and 0.04; it must stay below 41 for ever.

**Empty tokens in the way of a wall** (`lean/Meetings.lean`, `lean/BadMeetings.lean`, proved in the kernel; `py/meeting_words.py`, tests and counts).

- *Set-up.* Tokens t<sub>3j+2</sub> are written as j. The rest of the tape, to the right of the word, is unknown: X, and X', X'', ... after one
  visit, two visits, ... (`Next`). Besides `wall` there is a second form, `ahead w` = `0100 (10)^(3w)`: a wall in front of w whose rest is one visit ahead.
- *The moves.* One visit does one of these:

| before | after | visits to the rest | name |
|---|---|---|---|
| `wall x y z+1` X | `x y+1 wall z` X' | 1 | `meet_full` |
| `wall x y 0 w` X | `x y+1 ahead w` X'' | 2 | `meet_empty` |
| `ahead w u+1` X | `0 w wall u` X | 0 | `catch_up` |
| `ahead w+1 0 v` X | `0 w+1 ahead v` X' | 1 | `stay_ahead` |
| `ahead 0 0 0 w` X | `1 0101 1010 (10)^(3w)` X' | 1 | `crash_zero` |
| `0101 1010 (10)^(3w)` X | `0 0 ahead w` X | 0 | `mirror` |
| `ahead 0 0 1 w` X | `2 ahead 0 ahead w` X' | 1 | `crash_one` |

- *Together* (`walk_visits`). With the first four a wall crosses 2n tokens in n visits, and the rest has then had n visits, or n + 1 if the wall is ahead.
  The only words left out have `ahead 0` in front of an empty token: these are the bad meetings.
- *Bad meetings.* With a fourth empty token the wall is ahead again after two visits, but the rest has had one (`crash`): it falls back by one.
  For a longer word `rounds` runs the machine on the word alone and lets the rest have a visit whenever the head leaves on the right; `rounds_sound` says
  that the result holds for every rest. `table` has 40 words after which one wall is left.
- *In the runs* (measured, b = 41 and 66, up to arrival 171,000). 463 of 1,081 bad meetings begin with 38 of these words. The rest falls back by 1, 2, 3 or 4 visits
  in 360, 70, 31 and 2 of them. In 522 of the others the next wall or the right end is too close, and 96 end with more than one wall, or in no simple form.
- *What it means for the gap.* What a wall leaves behind in these words does not depend on when the rest gets its visits.

**Walls that touch** (`lean/Touching.lean`, proved in the kernel; `py/trip_rules.py` and `c/trip.cpp`, rules that are tested only).

- *Set-up.* U^m stands for m plain walls `010110` in a row. `Front R V`: R stands right behind a wall that is ahead and turns into V in one visit.
  This is all that a wall in front has to know (`trip_ahead`, `front_ahead`). `Fronts m Z V`: `Front` done m times.
- *Proved*, for one visit, any m, any number of walls A = `ahead (w_1+1)` ... behind the first one, and any tape R; `z Z` is what one visit makes of R:

| before | after | visits to R | name |
|---|---|---|---|
| `ahead w+1` A U^m `u+1` R | `0 w+1` A U^(m+1) `u` R | 0 | `row_take` |
| `ahead w+1` A U^m `0` R | `0 w+1` A `ahead z+m` V, with `Fronts m Z V` | 1 | `row_empty` |
| U^(m+1) `x` R | `x z+m+1` V, with `Fronts (m+1) Z V` | 1 | `trip_walls` |
| `ahead 0` U^m `u+1` R | `0 0` U^(m+1) `u` R | 0 | `trip_ahead_zero` |

- *Every order of tokens and walls* (tested here, proved below in `lean/Trip.lean`). Bad meetings make three more kinds: G<sub>w</sub> = `01011010 (10)^(3w)`, H = `010110110` and
  J<sub>w</sub> = `010110 (01)^(3w) 0`. `trip` and `front` in `py/trip_rules.py` give one visit for any row of tokens and the five kinds of wall. Left out: a bad meeting
  right in front of G, H or J, and the right end.
- *Tests* (b = 41 and 66, the first 171,000 arrivals of each). The rules were applied to the whole tape, except for the first cells and what is no piece at the right end, and the
  next tape was compared piece by piece, without the first 16 pieces and the last token: none of 337,363 was wrong. Not compared: 4,587 arrivals where the
  visit is mixed up with the right end, 42 with a bad meeting in front of G or H, and 8 for want of a next arrival or because the left end made too many visits. The left end makes the head go back once between most arrivals, and 0, 2 or 3 times between some.
  99.98 % of the rows of touching walls have one of the forms in the table.

**The right end** (`lean/RightEnd.lean`, proved in the kernel; `py/right_end.py`, `c/tails.cpp`, the comparison with the runs).

- *Set-up.* E is the last token 0 with the blank tape behind it, and b = 1. One visit turns E into `1` E (`next_end`), so b<sup>k</sup> E is the sequence of rests
  that `walk_visits` asks for (`next_ones`).
- *One wall.* `arrive_some`: `wall x y` b<sup>k</sup> E becomes `x y+1 (0 2)`<sup>k+1</sup>` 0 0 0 1` E in k + 5 visits. `arrive_none`: `ahead w` b<sup>k</sup> E becomes
  `0 w (0 2)`<sup>k</sup>` 0 0 0 1` E in k + 4 visits. `arrive` puts any word without a bad meeting in front: n pairs of tokens, one more token and b<sup>k</sup> E take
  2n + k + 5 visits. This is the measured rule that each wall writes `a a a` (a = 0), with the charges c = 2 in front of it.
- *The next wall.* `later`: an end with a wall in it is the start of a sequence of rests as well. `second`: so a wall with enough tokens in front of it finds
  the finished word of the wall before, and the tokens b made since.
- *Walls close together.* The rules for walls (section before) need the pieces behind a wall. Where the tape ends there is a table instead: 112 endings for one
  visit (`visits`) and 21 for an ending right behind a wall that is ahead (`fronts`). `runEnd` runs the machine on the cells of an ending with blank tape behind;
  `runEnd_sound` makes each row a `Next` or `Front`.
- *Test* (b = 41 and 66, 171,000 arrivals each). The last 200 cells changed 21,538 times from one arrival to the next. Rules and table give the new last 120 cells
  in all but 19 cases, and only the last 40 there; what changed further to the left is not followed in these. It took 0 to 7 visits, as the head can go back early at the left end.
- *Not closed.* The runs up to arrival 20,000 need 79 endings, those up to 171,000 need 133. The longest has 159 cells: bad meetings pass on what they need from far behind.

**A whole visit** (`lean/Trip.lean`, proved in the kernel; `py/trip_lean.py`).

- *Four words.* When the head enters a row, the cells next to it on the left are `011`, `0111`, `0101` or `1101` (the last one next to the head): behind a token, behind U, behind
  `ahead w` with w > 0, and behind `ahead 0`. Each piece leaves one of these for the row behind it.
- *Two ways back.* `Reg R y Z`: a visit turns R into `0 y` Z, and what happens behind the other three words follows. `Turn R F`: the head comes back
  early behind the last three words, and R has become F. F is what the wall in front needs.

| row | what it is | name |
|---|---|---|
| `0` R, with `y` Z after a visit to R | `Reg` y Z | `reg_token` |
| `ahead w+1` R, with `Front R V` | `Reg` w+1 V | `reg_ahead` |
| `ahead 0` R, with `Turn R F` | `Reg` 0 F | `reg_ahead_zero` |
| G<sub>w</sub> R | `Reg` 0 `ahead w` R | `reg_mirrored` |
| H R | `Reg` 0 `0` R | `reg_H` |
| J<sub>0</sub> R, R = `010` R' | `Reg` 0 `010110` R' | `reg_J` |
| U R, with `Reg R y Z` and `Front Z V` | `Reg` y+1 V | `reg_wall` |
| `x+1` R, or J<sub>w+1</sub> R | `Turn` to U `x` R, or U J<sub>w</sub> R | `turn_take` |
| U R, with `Turn R F` | `Turn` to U F | `turn_wall` |
| `ahead 0` R, with `Reg R b V` (a bad meeting) | `Turn` to G<sub>b</sub> V | `turn_crash` |

- *A visit to a row that turns the head back*: `next_token`, `next_J`, `next_wall_crash`, and `next_crash` for the bad meeting itself. There b walls grow over the
  token b and act on what stands behind, one after the other.
- *One theorem.* `trip` computes a visit for a list of pieces, with a rest behind it (`Ending`; in `unknown` it is any sequence X 0, X 1, ... of visits);
  `trip_sound` says that the machine does the same.
  `trip_lean.py` compares `trip` with the module `trip_rules.py` on 10,000 rows. So the test on the whole tapes above is a test of these rules, too.
- *Left out:* a bad meeting right in front of G, H or J (42 times in 342,000 arrivals), and rows that end too early.

**The whole tape** (`lean/Whole.lean`, proved in the kernel; `py/trip_lean.py`).

- *The end.* `blankEnd` is the rest that is blank tape behind some last cells. If a rule needs more tape than there is, or a bad meeting stands in front of G, H
  or J, `runEnd` runs the machine on the cells from there to the end. `parse` cuts the result into pieces; `cut` compares the cells, so `parse` needs no proof.
- *Theorem.* `whole_visit`: if `visitRow` turns the row a into b, one visit turns the tape right of the head from a into b, whatever is on the left.
  `whole_visits`: the same for k visits. The table of `RightEnd.lean` is not used, so it need not be complete.
- *Not proved:* that `visitRow` always gives an answer. That would be a proof that these visits never halt.
- *Test.* All 3,236 different changes of the last 200 cells up to arrival 30,000 (b = 41 and 66), followed by the Lean program: it always gives an answer.
  In 3,225 of them the last 120 cells come out as in the run, in the other 11 the last 40.

**The whole machine as a map** (`lean/QueueMap.lean`, proved in the kernel; `py/queue_map.py`).

- *The left end* is a number j (`some j`: the tape reads `1 (011111)^j 011` left of the row) or one special state (`none`: `11 011`).
- *Rules.* One visit turns the row into a token z and a rest Z. From `none` the next state is z with the row Z. From `some j` the j walls act on Z one after the
  other, which gives V (`Fronts j Z V`); z + j = 0 gives `none` with V, and z + j = x + 1 gives `some 0` with the row 0 x V (`move_none`, `move_some`).
  After `some 0` with 0 x V the next visit gives `none`, and the one after it takes the token that x has become. So one token is eaten every three visits,
  or two if z + j = 0.
- *Theorem.* `move` computes this for a state and `move_sound` says that the machine does the same, in at least one step.
- *From blank tape.* `halts_iff_start_A`: this machine halts iff it halts from the number 0 with the row 0 1 0 (step 288). `halts_iff_start_B`: the same for state B, so for
  1RB1LC_1LA0RE_0LD---_1LB1LD_1RB1RF_0LA0RB, with the row 0 0 (step 95).
- *Not proved:* that `move` can always go on. `runs_forever` (one for each machine) says that this would settle the machines: neither would halt.
- *Test.* 1,000 moves from both rows and from the two rows after the steady regime (b = 41 and 66), 15 to 19 million steps each: after every move the machine has the same whole tape.

**Rows that bring two walls together** (`lean/Settled.lean`, proved in the kernel; `py/walk_rule.py`, `c/walk.cpp`, tests and counts).

- *What a tape shows.* `Shows n S R`: the head finds the tokens S 0, S 1, ... in R one after the other, whatever visits come between, with the walls already in R taken
  into account; n bounds how far this is claimed. `Shows.cons` and `Shows.wall` build it up from tokens and walls, `Shows.front` sends a wall in.
- *One wall* changes S to `pass S`: in each pair (a, b) with a > 0 it becomes (a - 1, b + 1), and (0, b) stays. This needs `Clear S`: no pair 0 0 followed by a 0 (a bad meeting).
- *The left end is a walk* (`left_step`): with the number j and the next token z it goes to j + z - 1 and sends j walls together, which run over what is behind z. With j = z = 0
  it skips a token (`left_skip`). So two walls leave together iff j > 1. A gap of tokens 1 keeps the number 0, and no wall leaves.
- *One round later* (`two_walls`): two walls together in front of x y 1<sup>k+1</sup> E become x y+2 (0 2)<sup>k+2</sup> 3 1 0 0 0 1 E in k + 8 visits. One wall leaves
  x y+1 (0 2)<sup>k+1</sup> 0 0 0 1 E (`arrive_some`). The token 3 raises the number by 2 when it is eaten.
- *Three walls that stay* (`three_stay_long`): the number 3 in front of 1 0 0 0 0 1<sup>m</sup> eats all m tokens and is 3 in front of 1 0 0 0 0 again. The walls have a bad
  meeting there and none leaves.
- *Test.* 400 random rows, 92 rows of the runs from blank tape (up to the first wall): 11,160 steps, 2,098 of them with two walls or more, none wrong.
- *In the runs from blank tape* (3&middot;10<sup>9</sup> steps, `walk.cpp`):

| number | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|---|---|---|
| state A, 4,721 steps of the walk | 4,176 | 398 | 95 | 41 | 5 | 4 | 1 | 1 |
| state B, 4,748 steps | 4,092 | 504 | 108 | 33 | 5 | 4 | 1 | 1 |

  Each stretch of 40 steps or more with the same number has the number 0: there the left end eats a gap and sends nothing.
- *Not covered:* bad meetings (`Clear` is assumed), three or more walls together at the right end, and two walls that come close on the way because one of them is held up.

**A whole round** (`lean/Round.lean`, proved in the kernel; `py/round_walk.py`, tests and counts).

- *The right end included.* `Ends n L S R` is `Shows` for a real tape: R shows the tokens S, L of them are there, and the end E makes one more at each visit. A wall sent into it
  changes S to `passEnd L S`: `pass` on the first 2L places, then 0 0 0, then 1 for ever; and L grows by 1. `ends_row`: every row of tokens in front of E is such a tape.
- *The walk as a program* (`Walk.step`): number j, count L, tokens. It takes z; if j = z = 0 the token behind it becomes the number and L stays; otherwise j walls are sent, the
  number becomes j + z - 1 and L grows by j + 2. It stops when a wall has a bad meeting (`ClearEnd`: a pair 0 0 followed by 0, or a 0 in the last place before the end).
- *Theorem.* `walk_sound`: the machine follows the walk, at least one step of the machine for each of the walk. `walk_forever`: if the walk from a row never stops, the machine never halts there.
- *Where a wall writes.* A step moves the place where the next wall writes by 5 places and 2 more for each wall it sends, and a skipped pair by 2. So two walls sent one after the other write 7 places apart.
- *Two walls together* (`two_meet`): the second meets the 0 0 0 of the first, always. So a walk that goes on has only the numbers 0 and 1.
- *Test.* 1,503 rows, 12,695 tokens taken, the same as in the map in all rows.
- *Rows that go on* (measured). 874 of 9,837 starts with up to 7 tokens 0, 1, 2 have no bad meeting in 2,000 steps, the smallest with walls is 1; 1 0. The word 2 1 0 gives words of 25,
  103, 413 and 1,723 tokens, built from fixed blocks with stretches 1<sup>m</sup> and (02 ...) of m = 15, 65, 315 places in between, each 5m - 10 after the one before.
- *Not the two machines.* From blank tape the walk stops after 9 steps (state A, row 0 1 0) and 7 (state B, row 0 0).

**With bad meetings** (`py/groups.py`, `c/walk.cpp`, measured; `lean/Groups.lean`, proved in the kernel).

- *A group by itself* (`group_alone`): a row with some walls and the tokens behind them is followed for m visits (`alone`); of the rest of the tape only the number k of visits that
  come through is kept. The result holds for every rest. `group_sent`: the same for walls that are sent in. In a bad meeting k falls behind m.
- *The program* (`groups.py`) keeps the tape as groups of walls with settled tokens between them. Each group owes the tape behind it the visits that came through. They are done only when
  the tokens behind the group run out. If the next group is right there, the two go on as one, and at the end of the tape the group goes on together with the end. The rules are those of
  `right_end.py`, so nothing is approximated; the program itself is not proved.
- *One group at a time is not enough.* A program that finishes each group before the next one is sent is right while groups stay apart, but from blank tape two groups touch after 13 (state A)
  and 11 (state B) tokens.
- *Test.* The first 400 tokens agree with the map. The numbers at the left end agree with the plain run for 3&middot;10<sup>9</sup> steps: 4,721 and 4,748 numbers. The
  very first one of state A comes before the row 0 1 0 and is left out.
- *What happens to the groups*, first 6,000 tokens taken from blank tape. A group that has met another one goes on as one with it, so the lines below do not add up to the number sent:

| | state A | state B |
|---|---|---|
| groups sent: one wall, two, three or more | 436, 102, 54 | 625, 123, 45 |
| at the right end alone, no bad meeting before | 116 | 135 |
| at the right end alone, after a bad meeting | 56 | 70 |
| meets another group on the way | 134 | 151 |
| meets the right end while a group is still there | 71 | 84 |
| all its walls gone on the way | 69 | 68 |

- *Correction.* The first version of `groups.py` took the whole row behind an odd piece of tape for part of the walls, and so joined some groups too early. Its numbers at the left end were right,
  since joined groups are worked out exactly too, but the counts were slightly off. The table above has the corrected ones; the test against the plain runs was repeated.

**Which groups meet** (`py/group_meetings.py`, measured; `lean/GroupMeetings.lean`, proved in the kernel).

- *Distance.* Two groups meet when a visit to the one behind needs the walls of the one in front. First 40,000 tokens from blank tape:

| tokens taken | state A: meetings, new kinds, most visits apart | state B |
|---|---|---|
| 0 to 1,000 | 71, 67, 10 | 71, 67, 10 |
| 1,000 to 2,000 | 13, 7, 8 | 15, 8, 8 |
| 2,000 to 4,000 | 45, 36, 8 | 48, 36, 8 |
| 4,000 to 8,000 | 5, 1, 6 | 36, 19, 6 |
| 8,000 to 16,000 | 36, 19, 6 | 52, 37, 7 |
| 16,000 to 32,000 | 53, 38, 7 | 77, 51, 7 |
| 32,000 to 40,000 | 7, 5, 6 | 6, 2, 5 |

  "Visits apart" counts the visits of the head between the sending of the two groups. At most 7 tokens are between the groups when they meet.
- *Kinds.* A kind is the walls behind, the tokens between and the walls in front. There are 220 kinds in 535 meetings, and new ones keep coming, so a finite table of whole groups is not in sight.
- *Table* (`group_meetings`): 19 of the commonest kinds, 144 meetings, with the row after one visit for every rest of the tape. Two single walls often go on as one: U 1 1 H becomes 1 2 N0 0.

**Why the distance stays small** (`py/group_gaps.py`, measured; `lean/GroupGaps.lean`, proved in the kernel).

- *Closing a distance.* At a visit without a bad meeting a group takes two tokens, leaves two and lets the visit through; both distances stay. At any other visit it closes the
  distance in front by (tokens taken) - 2 (visits let through) and the one behind by 2 - (tokens left).
- *Balance.* When two groups meet, the tokens left at the left end between the sending of the two (two for each visit, less those taken there) = tokens still between them
  + tokens closed by the group behind + tokens closed by the one in front + 2 (walls sent together in the front one). If a third group between them is gone, what it closed counts for the one in front.
  Right in all 230 and 305 meetings of the first 40,000 tokens taken.
- *How much.* In a meeting the group behind had closed -1 to 5 tokens, mostly 0, and the one in front 0 to 6. A stumble is a run of visits that change a distance:

| groups by the number of stumbles | 0 | 1 | 2 | 3 | 4 |
|---|---|---|---|---|---|
| state A | 1,472 | 173 | 26 | 6 | 1 |
| state B | 1,453 | 215 | 36 | 14 | 1 |

  The commonest stumble closes one token in front and one behind (139 of 247 and 179 of 333).
- *A single wall* (`table_cost`): in the 40 bad meetings of `BadMeetings.lean` it leaves as many tokens as it takes and holds back 1 to 4 visits, which closes 2 tokens for each, both sides together.
- *No bound for every row* (`empty_stretch`): in front of 3n + 2 empty tokens a wall holds back n + 1 visits, for every n and every rest. In the runs there are up to 10 empty tokens in a row, see below.
- So the distance is small because groups stumble rarely, not because of a law that brings it back.

**Stretches of empty tokens** (`py/empty_stretches.py`, measured; `lean/Stretch.lean`, proved in the kernel).

- *Correction.* The first version of the section above said that there were never more than 5 in a row. That looked only between the groups and only every 20 tokens taken.
- *Clean walls* (`clean_short`, `clean_short_end`) leave at most 3 in a row, on the way and at the right end. A wall that comes to 4 or more has a bad meeting (`long_bad`).
- *A wall can dissolve* (`dissolves`): in front of 0 1 0 1 it leaves 2 1 0 0 0 0 after three visits, one of which comes through. In front of n more empty tokens that makes n + 4 in a row, for every n and
  every rest. So no fixed bound holds for every row.
- *In the runs*, looked at after every visit, the longest stretch for every 5,000 tokens taken (3 stands for three or fewer):

| tokens taken / 5,000 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| state A | 10 | 7 | 7 | 7 | 3 | 6 | 3 | 7 | 7 | 7 | 3 | 3 |
| state B | 10 | 7 | 7 | 6 | 7 | 7 | 7 | 3 | 10 | 3 | 3 | 3 |

- *One or two walls* over 57,120 regular rows leave at most 9 in a row, and never more when the row gets longer.
- *Open.* Whether many walls, one after the other, can make a stretch grow again and again.

**How a stretch goes away** (`lean/StretchGone.lean`, proved in the kernel; `py/stretch_ends.py`, measured).

- *The forms.* What a single wall in front of a stretch leaves before it is N0, and how many empty tokens it takes for that (`arrives`):

| wall | leaves | takes |
|---|---|---|
| U | 0 1 | 4 |
| N0 | nothing | 0 |
| N w, w at least 1 | 0 w | 2 |
| G0 | 0 0 | 0 |
| G w, w at least 1 | 0 0 0 w | 2 |
| J w | w 0 0 0 | 1 |

- *Cutting* (`cuts`): N0 takes three empty tokens every two visits and leaves 1 0 0. So with each of these forms no four in a row are left (`stretch_gone`), for every length and every rest.
- *The exception* (`H_dissolves`): H is gone after one visit and leaves 0 0 0. The stretch behind it is then three longer, and the rest has had no visit.
- *In the runs*, first 40,000 tokens taken: a wall comes 321 (state A) and 399 (state B) times to four or more in a row. At most three in a row are left each time, but for one H in each run, which
  makes 7 out of 4. Stretches at the right end are not counted. If more walls follow the first one closely, they are not covered by the theorem.

**One wall as a machine that reads tokens** (`lean/WallStates.lean`, proved in the kernel, `lean/check_wall.sh`, about 3 minutes; `py/wall_states.py`).

- *States.* A state is what stands between the settled tokens and the part of the row that the wall has not needed yet. For tokens 0 and 1 there are 25 states, for tokens 0, 1 and 2 there are 388.
  `states` lists them with their moves, and `states_checked` runs the Turing machine for each of the 1,164 moves with an unknown rest behind.
- *Bound* (`one_wall`): over any row of tokens 0, 1, 2 a wall leaves at most 9 empty tokens in a row while it is there. If it dissolves, this happens at a token that is not empty, it has left at most 4 at the end,
  and the rest of the row is untouched. So a stretch of s gives at most max(9, s + 4).
- *Larger tokens.* For tokens 0 to 3 there were more than 600,000 states and no end in sight; one wall can become ten there. In front of 0 2 0 1 3 0 3 0 2 3 0 0 1 0 0 1 1 1, with at most 2 empty tokens in a row,
  a wall N0 leaves 9. A search found no row with many more; nothing is proved.

**When one wall becomes several** (`lean/OneWall.lean`, proved in the kernel; `py/many_walls.py`, measured).

- *Moves* (`Move`, `Moves.sound`), for tokens of every size and every rest:

| wall | tokens in front | leaves | goes on as |
|---|---|---|---|
| U | x y z+1 | x y+1 | U in front of z |
| U | x y 0 w | x y+1 | N w |
| N w | z+1 | 0 w | U in front of z |
| N w+1 | 0 v | 0 w+1 | N v |
| N0 | 0 0 v | 1 0 0 | N v |

- *The one gap* (`only_trouble`): with four tokens in front of it a wall can always move, but for N0 in front of 0 and a token that is not empty. With 0 1 there are two walls after one visit (`splits`).
- *Bound* (`one_wall_short`): as long as a wall moves like this, it leaves at most 5 empty tokens in a row. N0 in front of 0 0 0 1 7 1 leaves 1 0 0 0 0 0 8, so 5 is the best bound.
- *In the runs*, first 40,000 tokens taken:

| | state A | state B |
|---|---|---|
| walls sent alone | 1,349 | 1,393 |
| of these, two or three walls at some time | 176 | 241 |
| visits as one wall | 19,792,300 | 19,010,422 |
| visits as two or three walls | 911 | 2,122 |
| times it happens | 196 | 270 |
| then one wall again / at the right end / met another group | 153 / 19 / 24 | 214 / 21 / 35 |

  Where two tokens could be seen in front of the wall, it was always the gap above; in 69 and 90 cases the next tokens were not made yet.
- *Large groups.* The most walls in a group are 27, and 27 had been sent into it. So many walls come from walls that are sent together and from groups that meet, not from single walls.

**Two walls sent together** (`lean/TwoWalls.lean`, proved in the kernel; `py/pairs_of_walls.py`, measured).

- *Moves* (`Move2`, `Moves2.sound`), for tokens of every size and every rest:

| walls | tokens in front | leaves | goes on as |
|---|---|---|---|
| U U | x y u+2 | x y+2 | U U in front of u |
| U U | x y 1 d u+1 | x y+2 | N d+1 U in front of u |
| U U | x y 1 d 0 v | x y+2 | N d+1 N v |
| U U | x y 0 d u+1 | x y+2 | N d U in front of u |
| U U | x y 0 d+1 0 v | x y+2 | N d+1 N v |
| U U | x y 0 0 0 v | x y+2 0 0 | N v, one wall |
| N w U | u+1 | 0 w | U U in front of u |
| N w+1 U | 0 d u+1 | 0 w+1 | N d+1 U in front of u |
| N w+1 U | 0 d 0 v | 0 w+1 | N d+1 N v |
| N0 U | 0 0 u+1 | 2 | N0 in front of 0 u, one wall |
| N w+1 N v | u+1 | 0 w+1 | N v U in front of u |
| N w+1 N v+1 | 0 u | 0 w+1 | N v+1 N u |
| N w+1 N0 | 0 u | 0 w+1 0 0 | N u, one wall |

- *The one gap* (`only_trouble_two`): with six tokens in front of them two walls can always move, but for N0 U in front of 0, if the next two tokens are not 0 u+1.
- *Bound* (`two_walls_short`, `then_one_wall`): with these moves at most 3 empty tokens in a row, and 3 do come up. If the two become one wall, at most 5, as long as that one stays one wall.
- *In the runs*, first 40,000 tokens taken:

| | state A | state B |
|---|---|---|
| pairs sent | 265 | 272 |
| visits, all as the moves say | 3,512,756 | 3,460,331 |
| met another group | 73 | 98 |
| became one wall by a move / were one at once | 38 / 2 | 50 / 2 |
| came to the gap | 21 | 23 |
| came to the right end | 7 | 9 |
| still two walls on the way | 124 | 90 |

  At the gap the next tokens are most often 0 1 1 (16 and 18 times).

**The gap: N0 in front of 0 and a token that is not empty** (`lean/OpenPlace.lean`, proved in the kernel; `py/open_place.py`, measured).

- *One visit* (`crash_any`): N0 in front of 0 v+1 w leaves v+2, and the rest is `Front` done v+1 times to the mirrored wall G w.  `Front` makes N0 N w of G w and G w of N0 N w, so only v odd or even decides.
- *Even second token* (`even_token`), for all k and w: N0 in front of 0 2k+2 w+1 leaves 2k+3 0 0 and goes on as N w+1 with k+1 more walls made from the rest.
- *The cases that come up most*, for tokens of every size, and how often in the first 40,000 tokens taken:

| walls | tokens in front | leaves | goes on as | state A | state B |
|---|---|---|---|---|---|
| N0 | 0 1 0 u+1 | 2 1 0 0 0 | no wall, in front of u (`gone`) | 115 | 152 |
| N0 | 0 2 w u+1 | 3 0 0 | N w U in front of u | 50 | 68 |
| N0 | 0 1 1 u+1 | 2 2 | N0 in front of 0 u | 29 | 42 |
| N0 | 0 1 0 0 v | 2 0 0 0 0 | N v (`four_empty`) | 9 | 10 |
| N0 | 0 2 w+1 0 v | 3 0 0 | N w+1 N v | 6 | 9 |
| N0 | 0 1 2 u+1 | 2 3 0 0 | N u | 5 | 8 |
| N0 | 0 3 0 u+2 | 4 1 0 0 0 | U in front of u (`odd_token`, k = 1) | 5 | 6 |
| N0 | no rule | | | 23 | 32 |
| N0 | another group or the end is too near | | | 25 | 33 |
| N0 U | 0 1 u+1 | 3 0 0 | N u | 33 | 42 |
| N0 U | no rule | | | 4 | 5 |

  All groups are counted here, however they began.
- *Bound* (`course_short`): one wall or two, with their moves and these but for `gone` and `four_empty`, leave at most 5 empty tokens in a row.  So 6 or more take one of those two, or a place without a rule.
- *Odd second token* (`odd_token`), for all k and u: N0 in front of 0 2k+1 0 u+k+1 leaves 2k+2 1 0 0 0 and goes on as k walls U in front of u.

**The only way to a halt** (`lean/HaltingRow.lean`, proved in the kernel; `py/odd_pieces.py`, `c/odd_pieces.cpp`, measured).

- *Where.* Away from the right end, the rules of `Trip.lean` have an answer for every row of tokens and walls that is long enough, but for a bad meeting right in front
  of G, H or J, that is, of what an earlier bad meeting has left. A visit can halt only there or later. What comes of it is often an *odd piece*: cells that are neither tokens nor walls.
- *In the runs*, first 100,000 tokens taken: 19 odd pieces for state A and 19 for state B away from the right end, the same pieces in the same order. All were gone after at most 6 visits. Of the 80 rows with an odd piece in each run, 52 have a long token, 22 are `twice`, 1 is 010 (110)^3, and 5 are of other kinds (see below).
- *A halt* (`halting_row`): one wall in front of 0 0 0 0 0 3 3 3 1 0 0 0 3 2 0 0 0 3 1 0 1 1 1 1 halts the machine at the 16th visit, whatever is on the left and follows
  on the right. So "tokens and walls" alone can not be the invariant of a proof that the machines never halt: it has to say which rows come up.
- *How rare.* One wall in front of random tokens (half of them empty, a quarter of size 3), 60 visits: 240,000 rows gave 14,504 odd pieces and 1 halt; 360,000 more
  (seeds 11 to 13) gave 21,710 and none. This says little about the runs, whose rows are not random.

**Why odd pieces disappear** (`lean/LongToken.lean`, proved in the kernel for tokens of every size).

- *Long token* = (01)^(3w+3) 0, one pair more than the token w. `next_long`: a visit turns long z, w into z+1, long w, and does not go further.
- *Taken in.* U in front of long w is the wall J w+1 (`wall_long`). U in front of x, long z, w leaves x z+2 and goes on as J w (`heals`).
- *Catching up* (`catches`): with n + 2 tokens between U and the long one, all from the third on not empty, U has taken it in after n + 2 visits.
- *Where they come from.* `twice` = 010 110 110 10 (10)^(3w) is what a bad meeting right in front of G w leaves; a visit makes 0 0, long w of it (`next_twice`).
- *Not harmless:* a token (01)^(3w+1) 0, one pair too short, is not taken in like this (computed for small tokens).
- *A halt at once* (`four_halt`): U and any token in front of 010 (110)^4. The bad meeting puts one more 110 into the wall behind; the runs have come to (110)^3 once.
- *How the 110s pile up* (`pile`): N0 J0 in front of a wall 010 (110)^k leaves 010 (110)^(k+2) after one visit. So N0 J0 U gives (110)^3, and N0 J0 H would give (110)^4.
  In 320,000 random rows N0 J0 U came up after 66 visits and N0 J0 H never (a count made once, not kept as a program).

**Far out** (`py/far_walk.py`, `c/far_walk.cpp`, measured). Groups of walls as in `groups.py`, but on the cells and with the machine itself, about 100 times faster.

- *Checked*: the same steps at the left end as `groups.py` for 12,000 tokens, and the same number of odd pieces as `odd_pieces.py` at 100,000 (19 in each run).
- *One run with another gap in each round.* The steps (number, token) at the left end are the same in both runs from token 152 of A and 90 of B on, except that one long rest in each
  round, 0 meeting 1 again and again, has another length. It is the gap of `same_tape.py`, and linear in b (66 for A, 41 for B):

| round | rest of A at token | length | rest of B at token | length | none for b = |
|---|---|---|---|---|---|
| 1 | 449 | 423 | 387 | 173 | 23.700 |
| 2 | 1,855 | 2,120 | 1,543 | 870 | 23.600 |
| 3 | 8,507 | 10,579 | 6,945 | 4,329 | 23.684 |
| 4 | 40,643 | 52,767 | 32,831 | 21,517 | 23.786 |
| 5 | 198,943 | 263,547 | 159,881 | 107,297 | 23.832 |
| 6 | 986,777 | 1,317,742 | 791,465 | 536,492 | 23.832 |

  (2,450,000 steps of A and 1,450,000 of B compared.) For B each rest is five times the one before and +5, -21, -128, -288, +7. So what the rests lose does not grow like the rests, and the last column has all but stopped, far below 41.
- *3,000,000 tokens taken*: 78 odd pieces for state A and 101 for state B away from the right end, the 78 of A the same as the first 78 of B; 19 different ones; no halt.
  The longest word of one group had 1,084 cells, and the number at the left end is never above 7.
- *One that lasts.* All but one are gone after at most 6 visits. In the other one (B, token 2,866,772) `twice` left a long token with no wall near it. It moved on alone through 0 2 0 2 ..., one token a visit as `next_long` says, for about 400 visits, until the next group of walls came up from behind and took it in.
- *(110)^3* was there after 2 visits in each run, (110)^4 never.

**A longer gap changes nothing but the next gap** (`lean/LongerGap.lean`, proved in the kernel; `py/longer_gap.py`, computed).

- *Set-up.* A round starts with a number l, a word W of tokens and walls, and N tokens 1 at the right end (`tape l W N`). The left end works on W, which sends walls into the stretch; then with the
  number 0 it eats the stretch, one token in three visits (`eats`).
- *Delay.* `Delay k d X Z`: d visits lead from X to Z, each of them leaving 1 1 (k = false) or 0 2 (k = true) in front. At the right end 1<sup>n+d</sup> is 1<sup>n</sup> with a delay d (`delay_ones`).
  Visits keep the delay (`Delay.visit`), and so do walls that come to the stretch in one of these ways (`Shift.gear`), whatever has happened behind them:

| gear | stands in front of | leaves |
|---|---|---|
| wall, 0 | 1 1 1 1 ... | 0 2 |
| wall, 1 | 0 2 0 2 ... | 1 1 |
| wall, wall, 0 | 0 2 0 2 ... | 0 2 |
| N2 | 0 2 0 2 ... | 0 2 |

- *One round* (`Round.longer`): if `Round` holds from l, W, N to l', W', N', then it holds from l, W, N + d to l', W', N' + 5d, for every d. After k rounds the difference is 5<sup>k</sup> d (`Rounds.longer`).
- *So* (`never_halts`): if the rounds go on for ever from N, the machine never halts from N + d.
- *Is it so in the runs?* In rounds 2, 3 and 4 all walls that come to the stretch are gears (273, 436 and 871 times), and 100 tokens after the start of the round both runs have the same number and word:

| round | tokens in W | stretch for A | for B | difference |
|---|---|---|---|---|
| 2 | 974 | 874 | 249 | 625 |
| 3 | 4,645 | 3,264 | 139 | 3,125 |
| 4 | 21,718 | 15,887 | 262 | 15,625 |

- *What is missing.* That each round is followed by another of this form. This needs two things for all rounds: the walls that come to the stretch are gears, and the stretch of B is never used up before W is done.
  The words W are not known in advance, and they get about five times as long from round to round.

**From one word to the next** (`py/next_word.py`, computed). The next word depends only on W, so it can be computed from W and a stretch that is long enough (`c/far_walk.cpp`, `tape`).
For rounds 2, 3 and 4 this gives exactly the next word of the run. A run is a longest piece of equal tokens. Is there a rule for the runs?

- *Long runs: mostly.* With 2 tokens more in a run of 1s, one run of the next word gets 10 more and nothing else changes. With 100 tokens more it is 500, in each long run that passed.
- *Short runs: no.* Mostly the next word then has other pieces, in rounds 2 and 3 often almost from its left end on. A likely reason, not checked: walls that start late in the round still cross that part.

| round | tokens in W | runs | rule holds for runs of 1 | 2 to 5 | 6 to 19 | 20 and more | other pieces | from the first 5% on |
|---|---|---|---|---|---|---|---|---|
| 2 (all runs) | 974 | 299 | 33 of 86 | 13 of 29 | 11 of 13 | 9 of 11 | 72 | 33 |
| 3 (sample) | 4,645 | 1,317 | 12 of 56 | 17 of 27 | 1 of 2 | 29 of 30 | 55 | 24 |
| 4 (sample) | 21,718 | 1,668 | 0 of 4 | 1 of 5 | 4 of 5 | 10 of 10 | 7 | 0 |

- *All long runs cut short at once,* by even numbers: the next word keeps its pieces in round 3 if runs of 60 are left, but not with 40; in round 4 with 200, but not with 140; in round 2 not even with 100.
  So a word cannot be replaced by a short one with one bound for all rounds, as far as these bounds go.
- *So* no finite list of pieces was found that is taken into itself from round to round. This is no proof that there is none. (The exact rule of `py/word_recursion.py` is for one family of words on test tapes.) What a proof needs may be less than the words: only that all walls that come to the stretch are gears.

**Only the walls that come to the stretch** (`py/walls_to_stretch.py`, computed). Is it a property of the words W that all walls are gears, or is it so for any word?

- *Almost any word.* With 800 tokens of the stretch seen, 1,200 random words and 300 pieces of the word of round 3 settle (only gears, then the number 0 and tokens 1), but for 6 random ones.
- *A short part of the stretch is enough.* 500 tokens for the word of round 2 (974 tokens), 700 for round 3 (4,645). In the run from state A the stretch gets about five times as long each time.
- *Not every word.* 1,000 random words of 5 to 40 tokens, followed for some rounds:

| tokens in the word | rounds | another number at the left end | right end of another form | only tokens 1 left | halt |
|---|---|---|---|---|---|
| under 30 | 1,053 | 117 | 6 | 34 | 0 |
| 30 to 99 | 665 | 0 | 8 | 0 | 0 |
| 100 to 299 | 622 | 0 | 15 | 0 | 0 |
| 300 to 999 | 717 | 0 | 4 | 0 | 0 |
| 1,000 and more | 652 | 0 | 1 | 0 | 1 |

- *Another number.* From 0 2 0 0 0 the left end goes through the stretch with the number 3 and `1 0 0 0 0` in front, and sends the same walls again and again. It ends with the stretch, so it is no proof that a run never halts.
  The word of round 2 has these five tokens at its end, but in the run the left end comes to rest behind it.
- *The same rounds from many starts.* 52 of the 1,000 random words get to exactly the word of round 2 of the run from blank tape.
- *So* a proof for all rounds needs a property of the words that rules out a halt inside the word. That walls are gears far into the stretch is then nearly free, but it is no theorem for all words.

**What the real tapes avoid** (`py/end_halts.py`, computed; `lean/EndHalts.lean`, proved in the kernel). Nothing was found so far.

- *Where similar tapes halt.* 12,000 random words of 5 to 40 tokens, followed round after round up to 1,200 tokens, the first round left out: 13,763 different rounds with 4.7 million tokens, and 29 halts.
  One was in the middle of the tape, 28 at the right end, and 13 of these went the same way, through the last place below.
- *The way.* How often the right end comes to each place:

| place | the tape ends in | in the 13,763 rounds | run of state A, rounds 2, 3, 4, 5 |
|---|---|---|---|
| 0 | `1001001001001001` | 11,801 | 3, 1, 4, 10 |
| 1 | `1011000100100100101001` | 287 | 0, 0, 0, 1 |
| 2 | `0010100101100100100101001` | 92 | 0 |
| 3 | `01000101001010101010100100010110001` | 20 | 0 |

- *The last place* (`fatal_end`): four visits, and the fifth one halts the machine, whatever tokens stand in front. Only a wall that comes in time can change this.
- *So* the real run goes the first steps like the other tapes. From place 0 about one in 400 came to a halt of any kind, and the run has been there 18 times in these rounds. That it has not halted needs no special reason.
  If the rounds go on like this for ever, a halt some day is more likely than not. This is a guess from counts on short words, not a proof.

**The search for a halt** (`py/token_run.py`, `c/token_run.cpp`, computed). No halt so far.

- *The program.* Each group of walls works alone on the stream of tokens that comes from the right, further than it has been visited so far. Its walls come back
  again and again, and then many visits are done as one. If a token does not come in time, the group on the right goes back to an earlier state. A round costs four to
  five times as much as the one before; the old program needed about 25 times as much.
- *Checks.* The first 400,000 steps at the left end are those of `c/far_walk.cpp`, in both runs. On 5,000 random words both programs find the same 8 halts.
- *Both runs.* No halt in the first 302,916,994 tokens for state A and 180,898,381 for state B. A group may owe visits to the tape on its right, so a halt can come up late: all
  owed visits were done before these two numbers were written down.
- *The rests* end at 11,504,089, 57,480,676 and 287,327,133 tokens for A and at 6,621,277, 33,066,614 and 165,256,821 for B, still five times as long each time.
- *Chances.* How often the right end of the run of state A has come to place 0 of the table above when a long rest ends:

| tokens taken | 19,086 | 93,410 | 462,490 | 2,304,519 | 11,504,089 | 57,480,676 | 287,327,133 |
|---|---|---|---|---|---|---|---|
| visits to place 0 | 4 | 5 | 9 | 19 | 55 | 69 | 96 |

  Place 1 came up twice, places 2 and 3 never. If one visit in 400 leads to a halt, as on the random words, the run had about one chance in five to halt by now, and
  the last round added about 7 in 100. The number of chances grows slowly and the cost grows fast, so following the run may well not reach a halt even if there is one.
- *One round more*, without the check of owed visits: 1,436,446,296 tokens for A and 826,094,734 for B, and no halt was found. The search stopped there.

**What it takes to come near a halt** (`py/arrivals.py`, computed). Alone the right end goes round in a cycle. It leaves the cycle only when the next group of walls
meets it: an arrival. The kind of an arrival is the walls that come, the tokens right behind them and the cells of the end at that moment.

| run of state A, up to | 3,975 | 19,086 | 93,410 | 462,490 | 2,304,519 | 11,504,089 | 57,480,676 | 287,327,133 |
|---|---|---|---|---|---|---|---|---|
| arrivals since the column before | 76 | 145 | 285 | 475 | 1,267 | 2,675 | 5,861 | 12,108 |
| of these `010110` with tokens 0 1 at the end `0101` | 40 | 91 | 193 | 289 | 937 | 1,935 | 4,165 | 8,609 |
| kinds that were not there before | 27 | 33 | 36 | 76 | 109 | 105 | 148 | 566 |

- *Few chances.* In five times as many tokens there are only about twice as many arrivals, 7 in 10 of them of one kind: 22,915 arrivals and 1,111 kinds up to
  287,327,133 tokens.
- *Similar tapes.* 20,000 random words, each followed for 20,000 tokens: 1,636,797 arrivals after a round has made the word, and 50 halts.
  1,405,859 of the arrivals are of kinds that the run has too, but only one of the 50 halts had such a kind as its last arrival. Many of these tapes grow alike:
  the 50 halts have 40 different last arrivals.
- *So* a halt mostly needs a new kind of arrival, and about one new kind in 4,700 was followed by a halt on the random words. With 566 new kinds the last counted
  round had a chance of about one in ten; the next section has a better count, one in 30. This is a guess: nothing shows that the new kinds of the run are like those
  of random words, and nothing was found that keeps the bad ones away from the run.

**What the right end can meet in a round** (`py/series.py`, `c/end_series.cpp`, computed). Which kinds of arrival are possible, and can the bad ones be ruled out?

- *Rest.* Left alone, the right end comes to rest: at `0101`, `01010101001` or `010001011001001`, which stay as they are and give tokens at each visit, or it halts.
  So it was for all 81,000 kinds of arrival that were tried, the 1,276 of the run and those of random words. The kinds of the run never halt when nothing else follows.
- *Series.* So the arrivals fall into series, each from one rest to the next, and what happens in a series depends on nothing before it.

| run of state A, up to | 93,410 | 462,490 | 2,304,519 | 11,504,089 | 57,480,676 | 287,327,133 |
|---|---|---|---|---|---|---|
| series since the column before | 224 | 355 | 1,038 | 2,162 | 4,589 | 9,439 |
| of these with one arrival | 198 | 310 | 962 | 1,997 | 4,244 | 8,715 |
| series that were not there before | 19 | 41 | 45 | 62 | 76 | 101 |
| arrivals in the longest | 9 | 13 | 18 | 54 | 133 | 397 |

- *Few of them are new:* 384 different ones among 17,988. But each round brings more new ones than the one before, and one very long series, in which the walls come
  every few visits and the end grows to thousands of cells. No finite list of series is in sight.
- *The chance of a halt,* better than above: 18,160 random words had 1,113,091 series, about 130,000 of them not in the run, and 44 halts. That is one halt in about 3,000
  new series, so with 101 new ones the last counted round had a chance of about one in 30, and all rounds together about one in eight. The estimate from kinds of
  arrival was too high: 389 of the 566 new kinds belong to the one series of 397 arrivals.
- *The pieces do not rule a halt out.* The groups of walls that arrive in the run, with the tokens behind them, halt the machine when they come in another order or at other times:
  from the end `0101`, `0100` with tokens 0 4 0 0, one visit, `010110010110` with 2 0 0 1, two visits, `0100` with 0 4 0 0, and the sixth visit halts. Single walls `010110`
  alone can do it too; the shortest such series found has five of them. So a proof has to use the order and the times in which a round sends its walls.

**The long series follow a rule with the number 5** (`py/long_series.py`, `c/end_series.cpp`, computed). In the longest series pairs of walls `010110010110` come again and
again, about every 3 visits, and the right end grows without a rest.

- *The rule.* Count the arrivals from the first pair with the tokens 0 0 1 0 0 as n = 0. From n = 6 on the next pair comes after 3 visits, or after 4 if 2n + 1 has an
  odd number of factors 5 (n is the pair that comes). A pair that comes after 4 visits has the tokens 1 0 1 0 0 behind it, the one before that 0 0 1 2, all others 0 0 1 0 0.
- *Found in one round, right in the later ones.* It was read off from a series of 397 arrivals, where the walls, the tokens and all cells of the end are right from n = 6 to 381.
  In the latest round nine saved states of both runs, at arrivals 1,277 to 4,872, have an end of up to 100,533 cells that is right to the last cell.
  So these series are always the same one, and only its length is different: 22, 130, 397 and more than 4,872 arrivals so far.
- *No halt while it lasts.* By the rule alone the end goes on up to arrival 30,000 without a halt; it has then about 619,000 cells. Up to arrival 4,000 its last 320 cells
  have only 100 forms, and no new one after arrival 251. So a halt would have to come when the series stops, or somewhere else.
- *The times matter.* With the extra visits 5 or 10 arrivals apart at random, 4 of 200 series halt before arrival 400.
- *Open:* a proof for all n. The rule repeats itself on a scale five times as large, as the rounds do, so an induction over powers of 5 may work.

**Long series come from ladders at the left end** (`py/ladders.py`, computed). Do the other long series and the walls that the left end sends follow rules too?

- *Ladder.* In front of a row 1 1+j 1 1+j ... the left end keeps the number j and sends j walls for each token, for as long as the row goes on (so for j = 1 to 5 and
  rows of 2 to 80 tokens). With j = 1 it sends single walls, with j = 2 pairs.
- *They arrive as a long series,* when about five times as many tokens have been taken. Of the 121 stretches of 20 arrivals or more that are all alike (or
  all pairs), 119 have a ladder with the right number of walls and at most 8 tokens more at the right place, in the run of state A up to 287,327,133 tokens and also in the
  run of state B up to 165,256,821. With the places moved by 5% or 10% it is 29 to 55, so that many would fit by chance.
- *The longest ones:*

| run | ladder at token | tokens in it | walls for each | series at token | arrivals that are alike |
|---|---|---|---|---|---|
| A | 2,555,204 | 134 | 1 | 12,741,719 | 130 |
| A | 11,882,321 | 385 | 2 | 59,351,429 | 377 |
| A | 12,751,789 | 383 | 1 | 63,690,959 | 383 |

- *A prediction that came true.* The series of more than 4,872 pairs in the latest round of both runs had no ladder yet. The pairs that had come and those still on the way in the
  saved states were 11,175 and 11,368, so there had to be a ladder about that long with number 2, for state B near token 171,720,000. It is there: number 2 and 11,832 tokens
  from token 171,687,000 on. So the giant series will go on to about 11,800 arrivals, and by the rule above there is no halt while it lasts.
- *Only the pairs make the end grow.* 61 of the 65 series of 20 arrivals or more in the run of state A are mostly made of stretches of walls that come again and again, and all stretches of
  single walls are steady: the walls, the tokens behind them, the time between two of them and the end stay the same. So a steady stretch never halts, however long it is.
  The pairs follow the rule with the number 5 above.
- *No finite list yet.* With the steady stretches cut short, each round of the run still brings more new series than the one before: 41, 44, 56, 67 and 88 up to 287,327,133 tokens.
- *Not a rule for whole rounds.* What a ladder makes of the next word is simple for some words around it: with three more steps of the ladder a few pieces are repeated more often and
  nothing else changes. For 5 of 8 random words that were tried, with ladders of 60 to 91 steps, other pieces change too. This was a count made once, not kept as a program.
- *Open:* what makes the ladders of about 30 to 60 tokens, and a steady rule for whole rounds.

**Where ladders begin, and how long they get** (`py/ladder_births.py`, computed). Two ways are known, and they give the longest ladders of both runs.

- *From single walls at the right end: number 1, about 3 K tokens.* In a steady series of K single walls that find the tokens 1 0 0 and the end `01011`, four visits after an arrival leave
  1 1 2 2 0 0 in front of the same end, and the next wall takes the last three of them back. So each wall leaves three tokens. On three kinds of test tapes the next ladder has exactly
  3 K + 2, 3 K + 10 and 3 K + 6 tokens, for K from 35 to 231. In the runs a series of 52 walls comes before the ladder of 134 (158 walls sent in that bunch), and a series of 130 before the
  ladder of 383 (388 walls sent). Of 15 such series in 13,000,000 tokens of the run of state A, 6 have a bunch of 3 K walls soon after; with the places moved 1 or 2 have. On other test
  tapes such a series makes no ladder.
- *From stuck walls: number 2, about 5 tokens for each token of a gap.* Walls that became `0101010101010` turn a visit back before it reaches the rest of the tape. They go through a row of
  tokens 1 and make a 2 of each, one a visit. The walls `0101010101010101010` do the same with a row 0 2 0 2 ... and make 3 1 3 1 ... of it. In both cases every token grows by 1 and the walls
  stay as they are, for as long as the row goes on; one round looks at 14 and 20 cells only. The left end keeps the number 2 in front of both rows.
- *What ends it* is the next group of walls from the left. When it was sent n tokens later, it arrives 5 n - 4 visits later on the test tapes (n = 8 to 108), and the ladder has 5 n - 7 tokens.
- *In the runs* this is rare. Up to token 5,000,000 of the run of state A only one group is stuck for 25 visits or more: sent at token 2,381,864, met by the group sent at 2,381,948, stuck for
  401 visits. That gives the only ladder with number 2 up to 13,000,000 tokens, the one of 385 tokens at 11,882,321. The run of state B
  has the same group, and up to token 62,000,000 (13 minutes) only one more: sent at 34,364,584, met by the group sent at 34,366,956, stuck for 11,856 visits, which is 5 n - 4 with
  n = 2,372. It makes the longest ladder seen so far, 11,832 tokens at 171,687,420.

**What makes walls get stuck** (`py/stuck_walls.py`, computed).

- *Stuck walls are a long token that is alone.* The words above are (01)<sup>3w+3</sup> 0 with w = 1 and 2, so `next_long` of `LongToken.lean` already proves what they do: long z, w becomes
  z+1, long w, and the visit does not go further. It never ends by itself in a row of tokens.
- *How it begins.* It comes from `twice`, the piece that a bad meeting right in front of G leaves, in all cases seen. The usual way is one row: a wall U in front of 1 3 0 0 0 3 0 0 3 0 0 0 0 0 z
  leaves 1 4, 4, 0 0, 4, 1 and 0 0 in six visits and goes on as long z, whatever follows (checked with the machine for z = 0 to 30).
- *What decides.* Such a row is met often, and mostly nothing comes of it, as a wall that was sent just behind takes the long token in at once (`heals`). Only when the last wall of a bunch meets the
  row, the long token is alone until the next bunch comes. So the length of the ladder is set by the rest at the left end that follows this bunch.
- *In the runs.* Up to token 5,000,000 of the run of state A, a group is only a long token when the next group comes 67 times: 56 of them come from the row above, the next group was sent
  2 or 4 tokens later in 66, and 84 tokens later in the one that makes the ladder of 385. Up to token
  58,500,000 of the run of state B (16 minutes) it happens 241 times, 209 of them from the row above. The next group was sent 2 to 4 tokens later in 239, and 84 and 2,372 tokens later in the two that
  make the ladders of 385 and 11,832. The last one took another way: there the last two walls of the bunch, sent one right after the other, had joined just before.
- *Open:* why the right end gets the arrival below, and an exact rule for the steps of the left end that make the second way below work.

**Where that row comes from** (`py/row_source.py`, computed). A *bunch* is what the left end does between two rests; written as number.token, the plain bunch P is
0.0 1.0 0.0 2.0 1.0 0.0 1.0 0.0 1.0, five walls. It is the commonest one: 2,075 of 5,161 in 25,000,000 tokens of the run of state A.

- *Recipe.* It starts with one arrival at the right end, `01000101001010101010101010010110` with 0 1 behind it and the end at rest, `0101`, from the walls of a P. If the next bunch is P too, and a
  single wall comes after its first arrival, the walls leave 1 3 0 0 0 3 0 0 3 0 0 0 0 0 to the first wall of the bunch after that, whatever the rest before it. In 25,000,000 tokens this is so in
  88 of 101 cases where that bunch begins with a single wall (0.0 1.0), and it explains 89 of the 100 long tokens that come from this row.
- *Mostly harmless.* Bunches that begin with a single wall always have one more wall right behind, which takes the long token in.
- *Two walls next to each other* (0.2 1.1 1.0) are the exception: both are used up. On test tapes with P, P and P, a rest of g, these two walls and a rest of n (n odd), the long token stays alone if g is
  even, and nothing happens if g is odd. The next ladder has 5 n - 31 tokens, but at most 5 g / 2 - 18, for g from 26 to 326 and n from 19 to 159.
  (With n even the next bunch, also two walls on these tapes, can make a ladder too, so there are ladders for odd g as well.)
- *In the run* this came up twice after the recipe up to token 25,000,000: with g = 143 nothing happened, with g = 1,022 and n = 79 it made the ladder of 385 tokens (5 n - 10, as another bunch comes next).

**The second way to a long token that is alone** (`py/two_walls.py`, computed). The bunch 0.0 1.0 0.0 2.0 1.0 (three walls), a rest of g, two walls next to each other (0.2 1.1 1.0), a rest of n.

- *Test tapes*, with four different beginnings, odd n from 7 to 159 and g from 26 to 326: with even g the ladder has 5 n + 4 to 5 n + 6 tokens, but at most 5 g / 2 - 2; with odd g (27, 67, 167) there is none.
- *Run of state B*, the 82,074,788 tokens whose fate at the right end is known after 137,500,000 tokens: this order comes up eight times. Of the six with even g, three leave a long token that is alone:
  34,364,581 (g = 9,786, n = 2,370, the ladder of 11,832), 45,960,977 (g = 13,400, n = 5) and 80,958,279 (g = 96,042, n = 15). The last two were named from the steps of the left end before the right end was
  looked at. The other three do not: 377,566 (g = 4), 660,093 (g = 3,022) and 34,753,861 (g = 386,902). The two with odd g do not either. The next part says what makes the difference. The ladders of the last two,
  about 30 and 80 tokens, would come after the end of this run and were not seen.
- *Only four* long tokens in these 82,074,788 tokens have the next walls more than 4 tokens behind: these three, and the one sent at 1,405,302 that comes by the first way (`py/row_source.py`).
- *A prediction that failed.* The bunches around token 81,463,301 (three times P, then the two walls after an even rest of 5,728) allowed a long token by the first way, and a ladder of 14,302 tokens. It did
  not come: the arrival that the first way needs was sent at 81,457,234, from an earlier P, and not from the one before the last.

**When the second way works** (`py/plain_walls.py`, computed). It depends on how the three walls before the rest of g come to the right end. *Plain* means as if nothing were left of the walls before them:
`010110` with 0 1 behind it and the end at rest, `0101`; the same once more; then `010110` with 1 0 and the end `0101001`.

- *Test tapes* with beginnings picked at random, even g from 50 to about 90 and n = 19: of 401 different beginnings 181 give plain arrivals, and all 181 make a ladder of 94 to 101 tokens. The other 220 come in 50
  other ways, and only 2 of them make a ladder (91 and 97 tokens). So plain is enough on these tapes, and nearly needed.
- *A short rest* spoils it too: the ladder has at most about 5 g / 2 tokens, 9 for g = 4.
- *The six cases in the run of state B.* Plain: 34,364,581, 45,960,977 and 80,958,279, which leave a long token alone. Not plain: 660,093, and 34,753,861, where the three walls come right behind the long token of 34,364,581 and take it in. At 377,566 the rest is only g = 4, and the three walls do not come by themselves.
- *A prediction that came true.* The next case with even g is at token 167,738,541 (g = 4,258, n = 5), after nearly the same bunches as 45,960,977, so it was expected to leave a long token alone. A run of state B to
  285,000,000 tokens shows it: the three walls come plain, the long token is sent at 167,738,544, and the next walls are 7 tokens behind. Its ladder, about 30 tokens, would come later than this run.
- *Up to token 170,772,858* there are five long tokens with the next walls more than 4 tokens behind: 1,405,302, 34,364,584, 45,960,980, 80,958,282 and 167,738,544. The first way made the first one, the second way the others.

**Which steps of the left end give plain arrivals** (`py/clean_walls.py`, computed). A bunch is *simple* if it sends only single walls, or walls next to each other with number 1 (0.0 1.0 0.0 1.0, 0.0 1.1 1.0,
0.2 1.1<sup>k</sup> 1.0), where one that starts with 0.2 must come after an odd rest. Bunches with a step 2.0, 1.2, 2.1 and so on are not simple.

- *Clean stays clean.* If all walls of a simple bunch reach the end at rest one by one, those of the next simple bunch do too: 712 of 712 times between tokens 46,000,000 and 82,000,000 of the run of state B, and
  785 of 791 times on 300 test tapes with random tokens. After an *even* rest a bunch that starts with 0.2 does so in 1 of 51 and 3 of 323 cases. This is why the second way needs an even g.
- *The three walls* (0.0 1.0 0.0 2.0 1.0) in the run of state B, by the number of simple bunches just before them. The rule was made on the first part and written down before the second was looked at:

  | simple bunches before | 0 | 1 | 2 | 3 | 4 | 5 or more |
  |---|---|---|---|---|---|---|
  | plain, up to token 46,000,000 | 15 of 316 | 13 of 75 | 27 of 40 | 24 of 27 | 15 of 17 | 49 of 49 |
  | plain, tokens 46,000,000 to 82,000,000 | 5 of 84 | 6 of 21 | 1 of 7 | 4 of 4 | none came up | 21 of 21 |
  | plain, 300 test tapes | 36 of 288 | 61 of 184 | 33 of 100 | 35 of 60 | 29 of 42 | 43 of 51 |

- *So* bunches that are not simple leave something at the right end, and each simple bunch has a chance to clear it. On random tapes that takes longer than in the run.
- *The cases of the second way:* the four that worked had 2, 8, 1 and 33 simple bunches before them, the three that did not had none. The three walls before 80,958,279 have now been seen to come plain in the run too.
- *Open:* an exact rule for one to four simple bunches. That clean stays clean is proved in the next part.

**A clean right end stays clean** (`lean/CleanEnd.lean`, proved in the kernel; `py/clean_end.py`, compared with the map on random rows).

- *What one more wall does* (`Sends`, `Shown.front`). It runs over the tokens in pairs, x+1 y becomes x y+1 and 0 y stays, and new tokens come behind. In front of the end at rest it leaves 0 0, and the end
  is busy for three visits. It goes wrong only if three tokens 0 are in line with it (0 0 in one pair, then 0), or if the wall before it is too close.
- *Why the line matters* (`sent_out_of_line`). A pair is 0 0 behind a wall only if it was 0 0 before, and then the next token was not 0. So behind any wall there are no three tokens 0 in the *other* line. A wall sent an odd
  number of tokens after the last one is in that other line and finds everything in order (`sends`).
- *Theorem* (`stays_clean`). As long as the left end has the number 0, or the number 1 when an odd number of tokens has been taken since the last wall, every wall goes alone to the end at rest, and the tape is clean again
  after every step. This ends only when two walls leave at once or one leaves in the wrong line. A start is any row of tokens without three tokens 0 in line, for example 1 1 1 ... (`tidy_ones`).
- *The measured rule explained.* A simple bunch is just this: after an even rest 0.0 takes two tokens and the wall of 1.0 is in the right line, and so is the one of 1.1 after 0.2 if the rest is odd.
  A step 2.0 sends two walls. A bunch 0.2 1.1 1.0 after an even rest is in the wrong line, which is how the second way begins.
- *Compared.* 209 random rows, 8,902 steps and 516 walls: the map has the same number after each step. 20 rows were still clean after 400 steps; the others ended in one of the two ways.
- *Not proved:* how a right end that is not clean gets clean again. The next part is about two walls at once.

**Two walls or more at once** (`lean/TwoTogether.lean`, proved in the kernel; `py/together.py` with `c/together.cpp`, compared with the machine and with the run). A *group* is `j` walls that leave the left end together.

- *When a group passes* (`clears_iff`, `group_step`). Exactly when each pair 0 0 in line with it is followed by a token `j` or more. Then up to `j` go over from the first token of each pair to the second (`passes_first`, `passes_second`).
  On random rows all 812 groups that should pass gave the tokens of the rule. Of 688 that should not, 586 left other tokens.
- *The next group* (`next_group`). Sent an odd number of tokens later, it passes the same places if it has no more walls than the first.
- *Why two at once always get into trouble* (`wall_leaves_mark`, `no_two_after_wall`). A wall that goes over a clean right end leaves 0 0 0 1 there. A single wall passes this mark in the right line. Two or more do not pass it in
  either line, because 0 0 comes before 0 or before 1. So a clean end is clean for single walls only.
- *In the run (computed).* From four rows after the steady regime, 1,000 steps each: 135 groups of two walls or more were looked at (every second one). Each one had a wall held up, and each one had a mark 0 0 0 1 among its tokens.
- *How the end gets clean again (computed).* A row of tokens 1, one wall, a group of 2 to 5 walls, then single walls an odd number of tokens apart. If these are 3, 5 or 7 tokens apart, at most the first 5 meet a bad place, and after that the
  theorem `stays_clean` takes over. This fits the measurement that five simple bunches are always enough. If a wall comes after every single token, the end is not clean after 24 walls in 4 of 16 cases.
- *Not proved:* that at most five single walls are needed, and anything about a second group that comes before the end is clean.

**Two walls become one at the right end** (`lean/Merge.lean`, proved in the kernel; `py/merge.py`, compared with the machine).

- One wall that goes over tokens 1 leaves `0 2 0 2 ... 0 2 0 0 0 1`. Two walls that leave together afterwards do not both get past `0 0 0 1`. *One of the two is lost there, and the other goes on alone.* This holds for any
  number of pairs `0 2` and for any rest of the tape behind the mark (`right_line`, `other_line`).
- *Right line* (`clean_again`). If the walls lie in line with the pairs `0 2`, they leave `0 2 ... 0 2 0 0 0 1` again. Behind the wall that is left the end is clean at once, so `stays_clean` holds from then on.
- *Other line* (`still_dirty`). They leave `0 2 ... 0 2 3 0 0 0 0` with a 0 behind it. The next wall has a bad place in front of it in both lines. In the small tests of `py/together.py` this takes 3 to 5 single walls (0 for a group of three
  in one of the two lines).
- *Not proved:* what those single walls do, and what happens if the next wall comes before the two have passed the mark. With a wall after every token the end can stay dirty.

**Control** (`end_table.py control`, 5&middot;10<sup>8</sup> steps). Matching visits alone prove little: eight unrelated token
tapes also spend most visits in these cycles (56% to 77% at the left, 73% to 85% at the right). But the longest stretch
of consecutive pieces they share with either machine is 7, against 73 (left) and 57 (right) between the two machines.


## No halt in the first 2.5&middot;10<sup>13</sup> steps (27 December 2026)

`lean/WallWords.lean`, `lean/WallGroups.lean` and `lean/WallWalk.lean` run the queue map of `lean/QueueMap.lean` fast and count steps
(kernel); `lean/FarA.lean` and `lean/FarB.lean` evaluate 2,500,000 visits to the left end for the first
machine and 1,000,000 for the second one with `native_decide`:

    theorem H124153.runs_far : ∃ c, steps (25 * 10 ^ 12) init = some c
    theorem H107251.runs_far : ∃ c, steps trans (4 * 10 ^ 12) (blankCfg .A) = some c

- *The speed.* The tape is a chain of groups, each a word of walls with settled tokens behind it. The rest of the tape is worked out ahead
  of time and written as a stream of visits and tokens, so a group makes thousands of visits at a time; `n` equal pieces of a stream are done
  by doubling. When a word needs the next group as it is now, that group is run again from an older copy, and the two become one word.
- *The proof.* Every function returns its result with a proof that the machine does just that (`Runs`). How far to work ahead and what to
  double is free: a bad choice can only make the run slow or stop it.
- *The count.* Only the steps through the settled tokens of the first group are counted, 38x + 10 for a token `x` in one visit. The sums are
  25,282,618,560,194 and 4,620,051,698,454; the machines make more steps than that.
- *Limit.* The run is not linear in the visits: the first 1,000,000 visits of the first machine take one minute, 2,500,000 take 6.

Check: `lean/check.sh` (includes the three `Wall` files), `lean/check_far.sh` (about 8 minutes, 1.4 GB).

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machine below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in the other, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB1LC_1LA0RE_0LD---_1LB1LD_1RB1RF_0LA0RB`](../1RB1LC_1LA0RE_0LD---_1LB1LD_1RB1RF_0LA0RB/README.md): rename A→B, B→A, C→E, D→C, E→D, F→F and exchange left and right; it is this table started in state B, in a mirror

<!-- end of related machines -->
