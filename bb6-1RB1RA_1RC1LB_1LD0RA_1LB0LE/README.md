# The six-state machine 1RB1RA_1RC1LB_1LD0RA_1LB0LE_1LF1LD_---0LD

Whether this machine halts from blank tape is open. This folder holds its work; the shared tools are in
[`../tools`](../tools), the proof-status page is
[`../pages/1RB1RA_1RC1LB_1LD0RA_1LB0LE/proof-status.html`](../pages/1RB1RA_1RC1LB_1LD0RA_1LB0LE/proof-status.html)
(built from [`status.json`](status.json)), the explainer
[`../pages/1RB1RA_1RC1LB_1LD0RA_1LB0LE/explainer.html`](../pages/1RB1RA_1RC1LB_1LD0RA_1LB0LE/explainer.html) runs the
machine, its passes and the closed form in the browser, and the log is [`notes/LAB_NOTES.md`](notes/LAB_NOTES.md).

Not to be confused with [`../bb6-1RB1RA_1RC1LB`](../bb6-1RB1RA_1RC1LB), the machine
`1RB1RA_1RC1LB_1LD0RA_---0LE_1LC0LF_1RE0LB`: the two share their first three states, so this folder is named by four.

## What is established

**Proved in Lean, kernel only**: the machine halts exactly in F on a 0, and `0 E>0` halts on the next step
(`step_none_iff`, `halt_shape`); the first pass start `1^2 0 1^2 A>0` at step 17 (`blank_at_17`); no halt in the
first 20,000 steps (`blank_runs_20000`), all in `lean/Blank.lean`. The pieces of a pass for every length
(`lean/Rules.lean`): `start`, `de_sweep`, `de_sweep_odd`, `e_cross`, `d_stop`, `zig`, `a_sweep`, `b_sweep`, `d_stop_empty`,
`zig_empty`, `turn`. The closed form of a pass for every block list (`lean/Pass.lean`: the map `next`, the machine
follows it, `pass`, and halts where it says so, `pass_halt`), a pass adds 4 ones (`next_sum`), a halting pass has an
odd count (`next_halt_odd`), and so **the reduction**: if the machine halts from blank tape, the orbit of `next` reaches
a pass whose sweep stops at a block of a single 1 (`halts_only_by_one`). Narrowed (`lean/Front.lean`): every block after the first stays at least 2
(`next_good`), so that stop can only be at the first block, after the sweep crosses all the others (`one_front`); with
4 | ones two passes in a row never both stop at the first block (`front_twice`); so if the machine halts, some pass
start is `1 0 1^e 0 … 0 1^b A>0` with every `e` even and `b` odd, and the pass before did not stop at its first block
(`halts_only_at_front`).

**Proved in Lean, kernel only: the return map below 2^62** (`lean/Return.lean`, `lean/Return62.lean`). Every
two-block state `[a, 2a+d]`, |d| ≤ 3, a ≥ 5, reaches one with d = 1 in at most three passes (`chain_0` … `chain_m3`,
for every a). For every a = 1 mod 4 with 5 ≤ a < 2^62 the pass map takes `[a, 2a+1]` to `[a+12k, 2(a+12k)+1]` in
exactly 9k passes (`returns_2_62_kernel`): `snext` is the pass map on residue classes p + q·u, proved to agree with
`next` at every u (`snext_ok`), and `explore` (proved sound, `explore_ok`) runs the classes, splits them by parity,
and runs single values concretely where a class is not uniform. With `orbit_ok_upto` (if every a below B returns,
the first (3B+4)/4 passes are block lists) and the reduction: **the first 3·2^60 + 1 ≈ 3.46·10¹⁸ passes never stop at a
block of 1, and the machine reaches each of their pass starts** (`no_one_3e18_kernel`; pass n has 4n ones, pass 4
is `[5, 11]`). One `decide` on the whole class needs more memory than a machine has, so `lean/return62.py` cuts it
into 1,575 subclasses checked by `decide +kernel` one theorem each (`lean/R62/`, 8 files) and joined by `Cov.split`;
about an hour of CPU, 17 minutes on 4 cores (`lean/check_return62.sh`, its own CI workflow). The regular check has the kernel for a < 2^16
(`returns_2_16`).

**Proved in Lean with `native_decide`**: no halt in the first 10,000,000 steps (`blank_runs_10M`); the return map
below 2^62 in one evaluation of `explore` (`returns_2_62`, `no_one_3e18`, seconds), the same statement as above.

**Computed** (trusted C/Python, tested): no halt in the first 10¹¹ steps (`tools/c/tmrun.c`); the closed form of the
pass map (`py/passmap.py`) gives every pass start of the first 10⁹ steps (1,005 passes), and Lean's `next` agrees with it
on 3,000 random lists and the first 400 passes; no conserved a·ones + b·pos + W[state] modulo 2 to 12. **The return
map** (`py/returnmap.py`, the computation the Lean one follows, on the pass map that `pass` proves): run on
residue classes of a down to mod 2^74, no excursion halts or meets a stop block of 1 for 5 ≤ a < 2^74, so with
`halts_only_by_one`, **no halt in the first 1.4·10²² passes** (resting on the Lean pass map and on this Python
computation, whose `passmap` is tested against Lean's `next`); down to mod 2^62 it gives the 19,231 routes, k = 1
to 11, of the Lean theorem above.

**The depth in steps** (`py/stepcount.py`, `c/stepcount.c`; fitted and tested, not proved): the cost of a pass is an exact
quadratic formula in the block lengths. The first 10⁹ passes take 979,079,091,658,169,152,505,944,987 ≈ 9.79·10²⁶ steps,
without a halt, and the total settles at 0.97908·n³. By that rate the 1.4·10²² passes above are about 10⁶⁶ steps.

**Computed, by plain iteration** (`c/passorbit.c`, the closed form in C, checked against `py/passmap.py`; resting on
the Lean pass map): the first 10¹¹ passes from `[2, 2]` one by one, with no residue classes, never meet a stop block
of 1, an independent check of the start of the return-map result; after pass 50 no sweep stops at a block below 59 or
below 1.4% of the ones.

**Searched** (heuristic for the general question; `notes/LAB_NOTES.md`, 31 October): which starts meet a stop block
of 1. Of all 268 million lists of up to 28 ones, every one with an odd count meets it or halts, and every event comes
by pass 59; every two-block start `[a, b]` with a ≥ 2, a, b ≤ 10⁴ and 4 | a + b runs 1,000 passes without it; random
lists with large blocks never meet it. The event needs a sweep to stop at a block of 3 in the first two places one pass
before (`[x, 3, z]`, x ≡ 2, z ≡ 3 mod 4, meets it on its second pass and then halts on the machine).


**The first block** (`py/front.py`, trusted Python on the Lean pass map): along the first 10⁸ passes the first block never
falls by more than a factor 32 before it grows again (at most 5 halvings in one descent), and after pass 50 it stays
above 0.7% of the ones, while a stop block of 1 needs it to fall to 1. No invariant of block sizes or of residues
modulo a fixed power of 2 can exclude the event (`notes/LAB_NOTES.md`, 31 October: small starts reach it by a halving
loop of the first block, and what keeps the orbit out of it is the 2-adic digits).

**A second invariant, psi** (`py/invsearch.py`, `notes/LAB_NOTES.md`, 1 November): psi = y_k − 2y_(k−1) + 4y_(k−2) − …
obeys 2·psi(next) = −psi + 3(−2)^n − 7 exactly, n the blocks the sweep crosses past the last (a polynomial identity
checked by sympy for k ≤ 12; the Lean thread has it as `psi_next`). On `[a, 2a+d]` it is d; it ends the halving loop
above within about log₄|psi| rounds; on the orbit (10⁸ passes, computed) and on every excursion class to mod 2^66 it
stays in −21..24 with at most 6 blocks. **Conditional reduction**: with at most 6 blocks, psi, `front_twice` and a
finite graph give at most 9 front stops between other changes of the first block, so a first block of 1 needs one of
those changes to leave it at most 511 (exact). A game on that graph keeps it above about 10⁻⁵ of the ones (numeric,
not certified). **But the block count is not bounded by 6 on excursions** (`lean/Seven.lean`, kernel): from
`[a, 2a+1]` with a = 2^203 + 2^221 + 1 (a = 5 mod 12) the machine reaches a pass start with 7 blocks after 204
passes, then returns normally after 216. The classes to mod 2^66 missed it because it needs a mod 2^222.

**The blank orbit cannot step around that witness** (`lean/Window.lean`, kernel): if the orbit is ever at `[a, 2a+1]`
with a = a7 − 12j, j ≤ 200, it walks up to a7 itself and then has 7 blocks (`window_seven`). Read the other way, if
every pass start of the orbit has at most 6 blocks, it goes 1,800 passes in a row near pass 2^221.6 without a state
`[a, 2a+1]` at a = 5 mod 12 (`six_blocks_long_excursion`). Along 10⁶ returns excursions last at most 36 passes and
every a = 5 mod 12 with v₂(a−1) ≥ 4 is visited (computed), so **the blank orbit is expected not to stay at 6 blocks**:
it has 7 at about pass 2^221.6, unless an excursion below 2^222 lasts 1,800 passes (heuristic; that step is not
proved). No fixed cap is expected either: the sentinel orbit from `[1, 3]` first has 3..7 blocks at passes 2, 4, 8,
202, 269,206 (`passorbit loose`; `notes/LAB_NOTES.md`, 1 November).

**Beside psi, no second invariant yet** (`lean/Run7.lean`, kernel; `py/runbound.py`; `notes/LAB_NOTES.md`, 1 November).
Between two changes of the first block the block count stays at most one above its value after the change (hand
proof), so the (k, psi) graph bounds the front stops there by 17 for at most 6 blocks after the change and |psi| ≤ 60
(computed), with no cap along the run. From 7 blocks on it gives no bound: the graph has a front-stop cycle on 7 and 8
blocks, and the list `[31, 96, 64, 32, 88, 162, 235]` (psi = −57, 4 | ones, `Good`, y2 ≥ y1 + 2) follows it,
halving its first block 31 → 1 and stopping at a block of 1 on its ninth pass; a second list does the same from 255
in 15 passes (kernel). So a second invariant has to be false on these lists. No fixed weighting of the blocks works
(only z = 1 and z = −2 give parity-free rules). `front_second` (kernel): each front stop adds exactly 1 to
y2/(y1 + 1), but on the orbit that ratio reaches 48 by pass 1.3·10⁷ (computed), so it bounds the halvings only by
about 48.

**Few large blocks do not help either** (`lean/Large.lean`, kernel; `py/largeblocks.py`; `notes/LAB_NOTES.md`,
1 November). Along the orbit at most 5 blocks are at least ones/32 (2·10⁷ passes, and the sentinel orbit to 2·10⁶;
computed), the rest a small tail behind a bulk of about `[1, 3.4, 3.3, 1]`. But adding 2^8·v with psi(v) = 0 to the
two lists above gives lists of that shape, `[31, 254304, 870464, 844832, 256088, 32930, 8427]` and one from 255, that
keep psi = −57, 4 | ones and `Good`, have at most 5 blocks of at least ones/32 (or ones/16) at every pass start, and
still halve their first block to 1 and stop there (`wL_one`, `wL_large`, `wLb_one`, `wLb_large`). So a bound on the
large blocks, with psi, does not exclude the event. What these lists lack is a large first block (1.4·10⁻⁵ of the
ones, where the orbit keeps it above 0.7%).

**A large first block does not bound the halvings either** (`lean/BigFront.lean`, kernel; `py/bigfront.py`;
`notes/LAB_NOTES.md`, 1 November). At every change of the first block after pass 50 the orbit leaves it at least 7.6%
of the ones, and a run between changes has at most 5 front stops (10⁸ passes, computed). But `[255, 512, 32, 60, 32,
64, 9]` (psi = −23, first block 26% of the ones) and `[255, 528, 48, 24, 8, 32, 64, 128, 129]` (psi = 1, 21%) keep
4 | ones and `Good`, halve their first block 255 → 1 with no other change, and stop at a block of 1 (`wF_one`,
`wH_one`). An exact search on lattice classes finds such lists, first block at least 1/5 of the ones and |psi| ≤ 21,
for every run of 4 to 8 halvings (computed). So the first block's share, with psi, does not exclude the event at these
sizes; whether it must shrink for runs of about 56 halvings, which is what the orbit beyond the Lean range would need,
is open, and a count of parity bits suggests it need not (heuristic).

**Observed only**: on every route down to mod 2^74 the stop blocks stay above about a/64, shrinking like 2^(−m/10) or slower
with the depth m of the class. The route list is infinite (the tail of the first pass lives v₂(a−1) passes), finite
for each k.

**The return map's dynamics** (`py/dynamics.py`, `notes/LAB_NOTES.md`, 31 October): G is a counter (a' = a + 12k,
k ≥ 1, by `next_sum`), and its orbit runs through 95% of all a = 5 mod 12 in order, so what matters is whether
*every* excursion is safe, not where one orbit goes (computed). An excursion reads a few low bits of a. The a not yet
covered form a 2-adic set of dimension about 0.19, and on it the bits of a mix as in Collatz, so the coefficients never
repeat (computed). Every route keeps a margin of a/64 against the 1/a a halt needs (heuristic). Verdict: not
Collatz-like at the level of G. A proof needs an inequality by induction, not a finite table.

**For every a, a failure is confined to a thin set** (`lean/Thin.lean`, kernel only): with no upper bound on a,
every a = 1 mod 4, a ≥ 5, returns unless a mod 2^34 is one of 67 residues, a fraction 1.6·10⁻⁸
(`returns_off_open34`). `thin` is `explore` without the concrete runs at
the depth limit, and `thin_ok` proves that a non-returning a has its residue in the list it gives.

**The orbit meets the first failure** (`lean/Visit.lean`, kernel only; `py/ancestry.py`; `notes/LAB_NOTES.md`,
1 November). The search for structure that holds only along the blank orbit finds none beyond a mod 3. For every a,
unless a mod 2^34 is one of the 67 open residues, the excursion returns and its jump a → a + 12k skips no value
= 1 mod 32 (`skip_off_open34`); every open residue is 1 mod 256 (`open34_mod256`); so the counter cannot step around
a value = 5 mod 12, = 1 mod 32 (`visit`), and if some a = 5 mod 12 fails, the blank orbit reaches the least such a
(`orbit_meets_first_failure`), while if none fails no pass stops at a block of 1 (`no_one_of_all`). Backward
ancestry is no constraint either: every list has many preimages (1,333 for pass 1,000, 159 for `w7`; computed). So
the question for the orbit is the question for every a = 5 mod 12, a statement about all digit patterns of a
positive-dimension 2-adic set, and the problem looks Collatz-hard (heuristic).

**A second exact quantity** (`lean/Psi.lean`, kernel only, found by the thread on the provable first-block bound):
ψ = y_k − 2y_(k−1) + 4y_(k−2) − … moves by 2ψ' = −ψ + 3(−2)^n − 7 in every pass, n ≤ k the number of blocks the
sweep crosses (`psi_next`). On `[a, 2a+d]` it is d.

**A sentinel block of 3: the excursions run the blank orbit** (`lean/Sentinel.lean`, kernel; `py/sentinel.py`;
`notes/LAB_NOTES.md`, 4 November). With φ(y₁ … y_k) = y₁ … y_(k−1) (y_k + 5) 3, a pass commutes with φ for every block
list, halts and stops at a block of 1 included (`next_phi`), so the orbit of φ y is φ of the orbit of y (`iter_phi`).
From `1^5 0 1^3` the pass map runs φ of the blank orbit for ever (`sentinel_orbit`, `sentinel_one_iff`): the
"sentinel orbit" below is the blank orbit itself; and `[x, 2x+6, 3]` runs exactly the excursion of `[x, 2x+1]`
(`inner_counter`). A last block that is 3 modulo 2^r acts as a sentinel for about r passes, and so (computed, m up to
3·10⁴) for a = 1 + 2^m u **the first m − 1 passes of the excursion from `[a, 2a+1]` are φ of the blank orbit modulo
2^(m−t−1)**, with its route and blocks at least its blocks; the first block stays above a/4. This is why the open set
of the return map accumulates at a = 1 and every open residue is 1 mod 256. Later phases of the deep excursions
replay values of the blank orbit's counter too, but the transitions between phases, where the high bits of a enter,
have no closed form (observed).

**The replay is a theorem for every a** (`lean/Replay.lean`, `lean/Replay62.lean`, kernel; `notes/LAB_NOTES.md`,
5 November). The pass map is 2-adically 1-Lipschitz and monotone (`next_rel`): if each block of `ys` is its block of
`zs` plus a multiple of 2Q (extra blocks on the left multiples of 2Q) and the pass from `zs` gives a list, so does
the pass from `ys`, with Q in place of 2Q. With the sentinel orbit (`replay`): for every a = 1 + 2^m u, with no
upper bound on a, the excursion from `[a, 2a+1]` follows φ of the blank orbit for m passes, so **its first
min(m, 3·2^60 + 2) passes never halt and never stop at a block of 1** (`replay_3e18_kernel`; `replay_49153` in the
regular check). A failure of an excursion can only come after pass v₂(a − 1). The later phases have no such
reference: 98% of their starts on the open classes mod 2^58 read as residues as large as the modulus (computed,
`py/sentinel.py refs`).

**No induction on sizes alone** (`py/induction.py`, `notes/LAB_NOTES.md`, 1 November): with every parity free and the
constants of the closed form dropped, the first block of the lists reachable from `[1, 2]` halves every two passes, so
an inductive lower bound must say which parities occur. Near a = 1 the excursion agrees, modulo a power of 2 losing
a bit per pass, with the orbit from `[1, 3]` of the closed form, whose last block is a fixed 3 feeding an inner
counter `[x, 2x+6, 3]`: the deepest routes are the same map one level down (computed).

**Open**: an induction for the excursion from `[a, 2a+1]` over the tail length, for a ≥ 2^62 (whether a sweep ever stops at a block
of 1), and so the question itself.

## Layout

| path | what it is |
|---|---|
| `lean/Machine.lean` | the machine, generated by `tools/py/bbtools/leangen.py` (namespace `BB6d`) |
| `lean/Rules.lean` | the pieces of a pass, generated by `lean/rules.py` with `tools/py/bbtools/symtm.py` |
| `lean/Blank.lean` | bounded runs from blank tape and the halting configurations |
| `lean/Pass.lean` | the pass map in closed form, proved for every block list, and the reduction to a stop block of 1 |
| `lean/Front.lean` | blocks after the first stay at least 2, no two front stops in a row, and the narrowed reduction |
| `lean/Return.lean` | the return map: the pass map on residue classes (`snext`, sound), `explore`, the short chains, the orbit up to a bound |
| `lean/Thin.lean` | for every a: a non-returning a has its residue among the open classes (`thin_ok`), 67 residues mod 2^34 |
| `lean/Visit.lean` | the jumps of the return map skip no value = 1 mod 32 off the open residues (`skip_off_open34`); the orbit meets the first failure (`orbit_meets_first_failure`) |
| `lean/Psi.lean` | the alternating sum ψ and its exact rule under a pass (`psi_next`) |
| `lean/Replay.lean` | `Rel`, the pass map loses one bit (`next_rel`, `iter_rel`), the excursion of a = 1 + 2^m u replays the blank orbit (`replay`, `replay_49153`, `replay_3e18`) |
| `lean/Replay62.lean` | `replay_3e18_kernel`, checked by `check_return62.sh` |
| `lean/Sentinel.lean` | the sentinel conjugacy `next_phi`, the sentinel orbit as φ of the blank orbit, the inner counter |
| `lean/Plan.lean`, `lean/return62.py` | the cut of the class a = 5 + 4u into pieces for the kernel; writes `lean/R62/` and `lean/Return62.lean` |
| `lean/R62/Shard*.lean`, `lean/Return62.lean` | generated: the pieces, each by `decide +kernel`, and the theorem below 2^62 |
| `lean/check_return62.sh` | checks the pieces in parallel (`JOBS`), then `Return62.lean`, and that it rests on no `native_decide` |
| `lean/Seven.lean` | an excursion with 7 blocks: `run`, `run_reach`, `seven_blocks` |
| `lean/Run7.lean` | lists with 7 blocks and small psi that reach a first block of 1 by halvings alone; `front_second` |
| `lean/Large.lean` | the same lists in the orbit's shape, at most 5 blocks of at least ones/32 at every pass, still reaching a first block of 1 |
| `lean/BigFront.lean` | lists whose first block is a fifth or more of the ones, small psi, that still halve it to 1 |
| `lean/Window.lean` | the 200 returns below it lead to it: `orbit_run`, `window_seven`, `six_blocks_long_excursion` |
| `lean/Axioms.lean` | prints what each theorem rests on |
| `lean/check.sh` | compiles the shared library, then the files above |
| `py/passmap.py` | the pass map: closed form, a pass run on the machine, the orbit, statistics, a random check |
| `py/returnmap.py` | the return map on two-block states: the short chains, G(a), the run on residue classes |
| `py/front.py` | the first block along the orbit: descents, the halving loop |
| `tests/test_front.py` | the statements of `lean/Front.lean` on the Python closed form, and the orbit measurements |
| `py/dynamics.py` | the long-run dynamics of G: the orbit as a counter, the bits an excursion reads, the class tree and its open set, the mixing |
| `py/induction.py` | the free-parity pass map (no induction on sizes alone) and the sentinel orbit near a = 1 |
| `py/sentinel.py` | the sentinel map φ: the conjugacy on random lists, the excursions from a = 1 + 2^m u against φ of the blank orbit (`deep`), the phases of the open classes (`phases`) |
| `tests/test_sentinel.py` | the conjugacy, the sentinel orbit, the inner counter against G, `deep` for m to 600, the open classes' first phase |
| `tests/test_induction.py` | the free-parity minima, the loose map against the closed form, the sentinel orbit for a = 1 + 2^m u |
| `tests/test_dynamics.py` | the counter, the bits read, the tree to mod 2^26, the mixing at depth 32 |
| `tests/test_returnmap.py` | the chains, the classes down to mod 2^38, the classes against concrete runs, the orbit chain |
| `py/runbound.py` | front stops between changes of the first block: the bound by block count, the cycles from 7 blocks on, the witness, y2/(y1+1) |
| `py/largeblocks.py` | the most blocks of at least ones/2^c along the orbit and the sentinel orbit; the lists of `lean/Large.lean` |
| `tests/test_largeblocks.py` | the lists of `lean/Large.lean`, the construction for every M from 6 to 40, the orbit's count to pass 3·10⁵ |
| `py/bigfront.py` | the first block at each change along the orbit and the runs after it; the exact search for halving lists with a large first block |
| `tests/test_bigfront.py` | the lists of `lean/BigFront.lean`, the search's minimum for 7 blocks, the orbit's runs to pass 3·10⁵ |
| `tests/test_runbound.py` | the table, the cycles, the witness against Lean's lists, `front_second` on random lists |
| `py/blockcount.py` | the 7-block witness, the sentinel orbit's block counts, the scan of a = 2^r + 1, the window below the witness, the values the blank orbit visits |
| `tests/test_blockcount.py` | the witness, its (k, psi) route, the sentinel orbit at pass 203, the scan |
| `py/ancestry.py` | the exact inverse of the pass map (`preimages`); the valuations of the values the return map skips and of the open classes |
| `tests/test_ancestry.py` | the inverse, the preimage counts, the skips to mod 2^28, the open residues, the orbit's visits to a = 1 mod 32 |
| `../pages/1RB1RA_1RC1LB_1LD0RA_1LB0LE/known.html` | a readable summary of what is known: the pass map, the range ruled out, psi, the failed routes, the final reduction |
| `py/explainer_status.py` | writes the explainer's status panel from `status.json` |
| `tests/test_explainer.py` | the explainer's engine against `py/passmap.py` and the reference simulator; its status panel current |
| `c/passorbit.c` | the closed form in C: the blank orbit with checkpoints (`orbit`), and searches over starts (`comps`, `grid`, `random`) split into parts for `tools/c/run_parts.sh`; the sentinel orbit (`loose`) |
| `py/passorbit.py` | checks `passorbit` against `passmap` (checkpoints and hashes, counts), and runs the machine after the event (`after`) |
| `runs/` | outputs of the long runs (`runs/README.md`) |
| `py/stepcount.py`, `c/stepcount.c` | the exact number of machine steps in a pass, and the run from blank tape counted in steps |
| `tests/test_stepcount.py` | the step cost against the machine on random lists and from blank tape; C against Python |
| `tests/test_passorbit.py` | `passorbit` against `passmap` and the machine, and the two-pass family |
| `tests/test_machine.py` | generated files current, the page current, C against Python, the closed form against the machine and the C run |
| `status.json` | the source of the proof-status page (`tools/pages/build_status.py`) |

## Check

```sh
bash scripts/setup-lean.sh && . /etc/profile.d/lean.sh
bb6-1RB1RA_1RC1LB_1LD0RA_1LB0LE/lean/check.sh
JOBS=4 bb6-1RB1RA_1RC1LB_1LD0RA_1LB0LE/lean/check_return62.sh                                        # 17 min on 4 cores
python3 bb6-1RB1RA_1RC1LB_1LD0RA_1LB0LE/tests/test_machine.py
python3 bb6-1RB1RA_1RC1LB_1LD0RA_1LB0LE/tests/test_passorbit.py
gcc -O3 -o passorbit bb6-1RB1RA_1RC1LB_1LD0RA_1LB0LE/c/passorbit.c && ./passorbit orbit 100000000000   # about 35 min
python3 bb6-1RB1RA_1RC1LB_1LD0RA_1LB0LE/py/passmap.py stats 2000000
python3 bb6-1RB1RA_1RC1LB_1LD0RA_1LB0LE/tests/test_returnmap.py
python3 bb6-1RB1RA_1RC1LB_1LD0RA_1LB0LE/tests/test_front.py
python3 bb6-1RB1RA_1RC1LB_1LD0RA_1LB0LE/tests/test_blockcount.py
python3 bb6-1RB1RA_1RC1LB_1LD0RA_1LB0LE/tests/test_runbound.py
python3 bb6-1RB1RA_1RC1LB_1LD0RA_1LB0LE/tests/test_largeblocks.py
python3 bb6-1RB1RA_1RC1LB_1LD0RA_1LB0LE/py/largeblocks.py orbit 20000000   # about 3 min
python3 bb6-1RB1RA_1RC1LB_1LD0RA_1LB0LE/tests/test_bigfront.py
python3 bb6-1RB1RA_1RC1LB_1LD0RA_1LB0LE/tests/test_ancestry.py
python3 bb6-1RB1RA_1RC1LB_1LD0RA_1LB0LE/py/ancestry.py skips 32
python3 bb6-1RB1RA_1RC1LB_1LD0RA_1LB0LE/py/bigfront.py orbit 100000000     # about 4 min
FIRST=1 python3 bb6-1RB1RA_1RC1LB_1LD0RA_1LB0LE/py/bigfront.py search 9 7 5 21   # 7·10⁶ nodes, a few minutes
python3 bb6-1RB1RA_1RC1LB_1LD0RA_1LB0LE/py/front.py stats 100000000   # about 4 min
python3 bb6-1RB1RA_1RC1LB_1LD0RA_1LB0LE/py/returnmap.py classes 60    # 24 s (classes 72: 2.5 min)
python3 bb6-1RB1RA_1RC1LB_1LD0RA_1LB0LE/tests/test_dynamics.py
python3 bb6-1RB1RA_1RC1LB_1LD0RA_1LB0LE/tests/test_induction.py
python3 bb6-1RB1RA_1RC1LB_1LD0RA_1LB0LE/tests/test_sentinel.py
python3 bb6-1RB1RA_1RC1LB_1LD0RA_1LB0LE/py/sentinel.py deep 30000 3   # about 1 min
python3 bb6-1RB1RA_1RC1LB_1LD0RA_1LB0LE/py/dynamics.py orbit 300000; python3 bb6-1RB1RA_1RC1LB_1LD0RA_1LB0LE/py/dynamics.py tree 72   # 4 min
python3 holdouts/build_pages.py   # rebuilds this page from bb6-1RB1RA_1RC1LB_1LD0RA_1LB0LE/status.json, with the standing line and the outside proofs (after editing status.json)
python3 bb6-1RB1RA_1RC1LB_1LD0RA_1LB0LE/py/explainer_status.py                                                                       # the same, for the explainer
python3 bb6-1RB1RA_1RC1LB_1LD0RA_1LB0LE/tests/test_explainer.py
```
