# Open step B: the length of copied runs, measured exactly

Status as of 23 December 2026. This note is about one open step of the proof programme in [`HANDOFF.md`](HANDOFF.md):
"(B) … *Open:* bounded conditional mean copied-run length, uniformly over pasts. Measured worst past 7.75 (N = 10⁵) and
5.45 (N = 10⁶)." It reports a new exact measurement up to N = 10⁷, what the run-length law actually is, and how far a
proof got. **Step B is not proved.** It is reduced to the window-sum lemma that the trap count already needs, plus one
separate term for pasts at the tape edge.

Words used below. A *fresh* step uses a transition for the first time; a *copied* step reuses one. A *copied run* is
the stretch of copied steps right after a fresh step. x is the share of the table used so far, F = 2xN the number of
fresh steps so far. A *past* is everything up to a fresh step.

## In short

1. **The conditional mean can be computed exactly.** Given the past, the fresh transition gets a uniform (write, move,
   next state), and the run that follows is a deterministic function of those three. So the conditional law of the run
   length is a finite average over 4N cases. `src/exactm.c` evaluates all of them. The earlier figures came from
   3,000 re-runs per past and carried a re-run noise of about 0.5 to 0.8 steps, so their "worst past" was partly the
   largest noise term.
2. **Away from the tape edge the conditional mean is the same for every past, up to N^−1/2.** With runs cut at 1,024
   steps, at x = 0.02: mean 4.26; spread between pasts 2.44, 0.58, 0.095 at N = 10⁵, 10⁶, 10⁷; worst past 29.6, 11.4,
   6.2. The limit depends only on x: 4.08, 4.13, 4.25, 4.38, 4.68, 5.15, 5.72 at x = 0.005, 0.01, 0.02, 0.03, 0.05,
   0.08, 0.11.
3. **The limit for an empty table is exactly 4, and the law is the range law of a random walk.** If the replayed
   stretch of history is a simple random walk and every cell read for the first time is a fair coin that must match,
   then P(L > j) = E[2^−(R_j − 1)], with R_j the number of distinct cells among the first j + 1 positions, and
   E[L] = Σ r·2^−(r−1) = 4, E[L²] = 68. The measured tail at N = 10⁷, x = 0.005 follows it down to 10⁻⁴.
4. **The "k⁻² tail" and the unbounded second moment were not part of that law.** They came from a small number of start
   states per past (median 1, mean 2 to 11, sometimes several hundred) whose run is very long or endless: trap-like
   starts. Their share of the start states falls like 1/N, so at any fixed length they vanish, and at lengths
   comparable to N they are the traps that the union bound already counts. Without them the second moment is bounded
   (median 70 to 78 at x ≤ 0.02).
5. **So statement (ii) of the write-up holds only for a fixed cut.** "The spread of the conditional mean between pasts
   falls like N^−c with c > 1/4" is true with runs cut at any fixed length (c is 0.5 to 1). With the cut at a fixed
   share of the steps so far, which is what a window of εN steps means, the spread does not fall: at a cut of a fifth
   of the history the 99th percentile is 15.5, 18.1, 18.6, 10.4 and the worst past 32, 37, 49, 61 for N = 10⁴ to 10⁷.
   All of that excess is trap-like starts.
6. **Pasts at the tape edge are different, and they are the ones step B is about.** There about 0.55·√F start
   states replay an earlier excursion along the frontier, where blank cells match for free. With the cut at a fifth of
   the history the conditional mean at an edge past has median 9 to 10 and mean 12 to 14 for N = 10⁵ to 10⁷ (it does
   not grow from 10⁶ to 10⁷), with a worst past of 93. With a fixed cut the edge excess falls with N like the others.
7. **Proof status.** Proved: the exact formula (1), the coin lemma (unread write bits are fair coins given the
   trajectory), and the value 4 in the ideal model. Not proved: that machine paths have bounded window sums. The mean
   run length *is* a window sum, the same kind as the trap count, so step B stops being a separate open step for
   pasts away from the edge. The edge term (6) needs its own bound.

## 1. The exact formula

Run a halt-free machine with lazy revelation. At a fresh step the machine is in state q reading symbol b at cell p and
the transition i = (q, b) has never been used. Given everything so far, (w, d, s) = (write, move, next state) of i is
uniform on {0,1} × {L,R} × {N states} and independent of the past. After the step the head is at p ± 1 in state s. From
there the machine is deterministic for as long as the transition it needs is already revealed. Write Λ(w, d, s) for
the number of such steps (the transition i itself counts as revealed, with next state s). Then

    P(L = k | past) = #{(w, d, s): Λ(w, d, s) = k} / 4N,

and the conditional mean given that the run is not empty is

    m(past) = Σ Λ(w, d, s) / #{(w, d, s): Λ ≥ 1}.

Λ can be infinite (the revealed part of the table already contains a loop or a sweep that never needs a new
transition). So every statement is about a cut mean m_n = E[min(L, n) | past, L ≥ 1].

`src/exactm.c` computes Σ min(Λ, 2^z) and #{Λ ≥ 2^z} for z = 0…17 at each sampled past by running all starts (only
states whose transition for the symbol under the head is revealed can start a run, so the cost per past is about
4 × 2xN × 5 steps). Two kinds of past are sampled: *scheduled* (every `gap`-th fresh step after x reaches a
checkpoint) and *edge* (the next fresh step taken with the head on the first or last visited cell).

P(run not empty | past) is 1.02x to 1.25x in these data (the bound in the write-up is 2x).

## 2. Scheduled pasts: one number per x

Runs cut at 1,024 steps (`results/exact_conditional_mean_by_N.csv`, columns `m1024_*`; `bulk_*` leaves out the starts
that reach 1,024):

| x | N | pasts | machines | mean | sd between pasts | 99th pct | worst past | mean without long starts | its sd | its worst |
|---|---|---|---|---|---|---|---|---|---|---|
| 0.02 | 10⁴ | 10,535 | 536 | 16.53 | 24.40 | 122.0 | 226.0 | 4.51 | 1.18 | 17.7 |
| 0.02 | 10⁵ | 3,610 | 183 | 5.06 | 2.44 | 18.8 | 29.6 | 4.41 | 0.65 | 16.6 |
| 0.02 | 10⁶ | 1,043 | 53 | 4.38 | 0.58 | 7.4 | 11.4 | 4.30 | 0.23 | 7.1 |
| 0.02 | 10⁷ | 1,672 | 257 | 4.26 | 0.095 | 4.5 | 6.2 | 4.25 | 0.047 | 5.0 |
| 0.05 | 10⁵ | 3,300 | 166 | 5.07 | 1.61 | 14.0 | 24.9 | 4.76 | 0.49 | 12.0 |
| 0.05 | 10⁶ | 996 | 50 | 4.71 | 0.25 | 5.8 | 8.2 | 4.68 | 0.10 | 5.8 |
| 0.05 | 10⁷ | 480 | 24 | 4.68 | 0.055 | 4.8 | 5.6 | 4.68 | 0.036 | 5.0 |
| 0.11 | 10⁵ | 2,867 | 144 | 5.96 | 1.12 | 12.0 | 20.0 | 5.78 | 0.41 | 11.5 |
| 0.11 | 10⁶ | 860 | 43 | 5.73 | 0.21 | 6.0 | 10.2 | 5.72 | 0.10 | 7.3 |
| 0.11 | 10⁷ | 412 | 22 | 5.72 | 0.034 | 5.8 | 5.8 | 5.72 | 0.034 | 5.8 |

The answer to "what is the worst past at N = 10⁷": 6.2 at x = 0.02 with the cut at 1,024 (the earlier clone test used
windows of 1,000 steps), against 29.6 and 11.4 at 10⁵ and 10⁶ by the same exact method. The earlier 7.75 and 5.45
were smaller than the exact worst values mainly because they came from far fewer pasts (552 and 271) and counted only
runs that ended inside the window.

The limit as a function of x is close to 4·(1 + c), where c is the number of copied steps per fresh step so far
(`results/exact_bulk_mean_vs_4_1_plus_c.csv`): the ratio is 1.007, 1.010, 1.019, 1.027, 1.048, 1.078, 1.113 at
x = 0.005 … 0.11 for N = 10⁷. Section 5 says why.

## 3. The run-length law

Share of runs with length ≥ k, pooled over scheduled pasts at N = 10⁷ (`results/exact_run_length_tail.csv`), next to
the ideal model of section 5 (`src/ideal_run_law.py`, exact dynamic programme):

| k | ideal model | x = 0.005 | x = 0.02 | x = 0.05 | x = 0.11 |
|---|---|---|---|---|---|
| 2 | 0.5 | 0.505 | 0.516 | 0.539 | 0.583 |
| 4 | 0.281 | 0.286 | 0.296 | 0.319 | 0.366 |
| 8 | 0.128 | 0.131 | 0.139 | 0.157 | 0.197 |
| 16 | 0.0455 | 0.0471 | 0.0514 | 0.0614 | 0.0864 |
| 32 | 0.0117 | 0.0123 | 0.0137 | 0.0174 | 0.0276 |
| 64 | 0.00200 | 0.00215 | 0.00240 | 0.00315 | 0.00554 |
| 128 | 0.000200 | 0.000245 | 0.000254 | 0.000322 | 0.000582 |
| 256 | 0.0000102 | 0.000040 | 0.000023 | 0.000020 | 0.000028 |
| 1,024 | 1.6·10⁻⁹ | 0.000015 | 0.000007 | 0.000003 | 4·10⁻⁷ |
| 131,072 | 0 | 0.000008 | 0.000003 | 0.000001 | 3·10⁻⁷ |

Down to 10⁻⁴ the law is the ideal one with corrections of order x. It falls faster than any power (the ideal tail is
about exp(−c·k^(1/3))). Below that there is a flat plateau: start states whose run reaches 131,072 steps. The plateau
is 10 to 20 times higher at N = 10⁶ (5·10⁻⁵ at x = 0.02) and higher again at 10⁵, because the number of such starts
per past does not grow with N while the number of start states does. A straight line through the bulk at k ≤ 64 and
the plateau at k ≥ 256 looks like k⁻²; that was the earlier reading at N = 10⁴ and 10⁵.

The plateau, per past (`long_starts_*` = starts reaching 1,024 steps, `trap_starts_mean` = reaching 131,072): median 1,
mean 2 to 11 and falling slowly with N, maximum 100 to 1,300. Many start states funnel into the same long run, which
is why the count is so uneven. A start that reaches 131,072 steps adds n/(number of start states) to the mean cut at
n, which is where the whole N-dependence of the old "worst past" came from.

## 4. Cuts that grow with the history, and edge pasts

A window of the proof has length up to T ≈ εN, so the relevant cut is a share of the steps so far. Conditional mean
with the cut at that share (x between 0.0075 and 0.035; `results/exact_mean_cut_share_of_history.csv`):

| pasts | cut | N | mean | median | 90th pct | 99th pct | worst |
|---|---|---|---|---|---|---|---|
| scheduled | 1/5 of history | 10⁴ | 5.33 | 4.55 | 8.1 | 15.5 | 31.9 |
| scheduled | 1/5 | 10⁵ | 5.07 | 4.45 | 5.9 | 18.1 | 37.5 |
| scheduled | 1/5 | 10⁶ | 4.79 | 4.39 | 4.8 | 18.6 | 49.5 |
| scheduled | 1/5 | 10⁷ | 4.54 | 4.35 | 4.6 | 10.4 | 61.0 |
| edge | 1/5 | 10⁴ | 8.91 | 8.09 | 13.8 | 20.8 | 31.9 |
| edge | 1/5 | 10⁵ | 11.61 | 10.40 | 19.1 | 29.1 | 40.6 |
| edge | 1/5 | 10⁶ | 14.30 | 10.03 | 30.8 | 45.7 | 53.9 |
| edge | 1/5 | 10⁷ | 13.94 | 9.42 | 26.8 | 64.1 | 93.2 |
| edge | 1/100 | 10⁵ | 4.63 | 4.55 | 5.5 | 6.4 | 7.5 |
| edge | 1/100 | 10⁶ | 5.63 | 5.41 | 7.1 | 8.4 | 9.2 |
| edge | 1/100 | 10⁷ | 5.88 | 5.71 | 7.5 | 10.2 | 11.6 |

(At N = 10⁷ the largest recorded cut is 131,072, so the 1/5 rows there leave out the pasts with more than 655,000
steps: 8% of the edge pasts and 14% of the scheduled ones.)

For scheduled pasts the median is the bulk value and the upper tail is trap-like starts; the tail does not thin out
with N.

Edge pasts carry a second effect (`results/exact_edge_pasts.csv`). The number of start states whose run reaches 1,024
steps is 50, 112, 332 at N = 10⁵, 10⁶, 10⁷, which is 0.89, 0.62, 0.54 times √F. These are replays of earlier stretches
that also ran along the frontier: history read blank cells there, the replay reads blank cells too, and the match
costs nothing. Such a replay lasts as long as the earlier stretch stayed beyond its own starting point, which for a
random walk has probability about k^(−1/2) of lasting k steps. That gives an excess of order √(n/F) for a cut at n:
bounded for n up to the length of the history, but not small. The data agree in shape (flat in N at a fixed share,
growing with the share) though the growth with the share is somewhat faster than a square root.

So at the pasts step B cares about (head near the maximum), a realistic statement is: the conditional mean with the
cut at a share of the history is bounded on average by a constant near 14, with a heavy upper tail. It is not 5 to 8.

## 5. Why 4, and what a proof needs

**Coin lemma (proved).** Let G_t be the trajectory up to time t: the states, the moves and the symbols read. Call the
write bit of a used transition *exposed* if some cell it wrote has been read again since that write. Given G_t, the
(write, move, next state) of unused transitions are uniform and independent, and the unexposed write bits are fair
coins, independent of each other and of the unused transitions. Proof: the trajectory is a function of the moves and
next states of the used transitions and of those write bits that were read back; the set of machines with a given
trajectory is therefore a product set that leaves the other coordinates free.

So when a run reads a cell whose last writer is unexposed, the symbol is a fair coin whatever the past. Measured
(`src/coins.c`, `results/coin_matching_by_cell_class.csv`): such cells match the replayed history in 0.498 to 0.500
of reads at scheduled pasts for N = 10⁵ and 10⁶, at every x (0.492 to 0.500 at edge pasts; the tally counts a run that
catches up with the present as a mismatch, which lowers the figure to 0.44 to 0.50 at N = 10⁴, where history is
short). Cells with an exposed writer also match half the time (0.49 to 0.51), so the "non-coin cells" listed as open
in the hand-off behave like coins on average. Blank cells match 0.52 to 0.64 of the time.

**How a run proceeds.** Each revealed transition e has a first use at time τ(e); let β(e) be the symbol history read
on the next step. A run that has just used e reads a symbol. If it equals β(e) the run *follows* history (the needed
transition is certainly revealed). If not, it needs the sibling transition and stops unless that one is revealed
too. A cell that the run itself wrote earlier is read back exactly as in history, so only cells read for the first
time in the run are tests. Measured: a mismatch on a coin cell is survived in about 2x of the cases (the run switches and goes on
after 0.6% of reads at x = 0.005, 2.1% at 0.02, 5% at 0.05, 11% at 0.11).

**Ideal model (proved).** Suppose the replayed stretch is a simple random walk, every first read is a fair coin and a
mismatch stops the run. The first step is free (the start state was chosen to fit the symbol). The run is alive after
j more steps if all first reads matched, and there are R_j − 1 of them. A walk that has visited exactly r cells sits at
an end of that block, and leaves it after r steps on average, so the time spent with exactly r cells has mean r.
Hence E[L] = Σ_{r≥1} r·2^−(r−1) = 4. The same sum with second moments gives E[L²] = 68.

**The mean run length is a window sum.** Every step of a run uses a revealed transition, so
Σ_s Λ(s) = Σ_u B_u, where u runs over the steps of history and B_u is the number of start states whose replay is alive
when it passes history's step u. By the coin lemma, E[B_u | G] ≤ Σ over fresh times τ ≤ u of 2^−h, with h the number
of coin cells among the first reads of the stretch from τ to u. That sum over τ is the window sum of the path lemma,
taken at step u instead of at the present, and its bulk value for a random walk is 2 with a start that fits the
symbol half the time. History has F·(1 + c) steps and there are about F/2 start states per (write, move), which gives
m ≈ 4·(1 + c). That is the measured relation of section 2; the remaining factor 1.01 to 1.11 is the 2x chance of
surviving a mismatch.

Since c is itself the average of P(copied)·m over the history, a uniform bound W on the window sums closes the loop:
m ≤ 2W·(1 + c) and c′ ≤ (2x·m − c)/x keep both bounded on any interval x ≤ x₀.

**What is missing.**

- A bound on the window sums of machine paths, uniform over history steps u. For the bulk part the worst-case
  confinement lemma already gives the count of fresh steps spent within width r (at most about e^(λr) with λ < ln 2
  for q < 0.2), and it does not need the run length as an input, so there is no circle. What is not written is the
  version with h (coin cells) in place of the range. On average non-coin interior cells are harmless (above), but a
  proof needs it for clusters: after a long narrow sweep every cell under the head has an exposed writer.
- The edge term: blank cells are not coins. Section 4 gives its size (about 0.55·√F long starts, excess of order
  √(n/F)). This is the same geometry as edge terms A and B of the random-walk lemma, with history's frontier in both
  roles.
- Trap-like starts need no new bound: a start whose run outlasts the window is an element of the trap set T_j that
  the union bound sums. But the write-up's step "(i) mean bounded, (ii) spread falls like N^−c" has to be restated
  with those starts taken out first, because with them in, (ii) is false for cuts of order N (section 4).

## 6. Reproducing

    gcc -O3 -march=native -o exactm src/exactm.c -lm
    gcc -O3 -march=native -o coins  src/coins.c
    X="0.005 0.01 0.02 0.03 0.05 0.08 0.11"
    TAPEHALF=20000000  ./exactm 10000    600 21 5    20 131072 $X > e_1e4.txt
    TAPEHALF=50000000  ./exactm 100000   200 22 50   20 131072 $X > e_1e5.txt
    TAPEHALF=100000000 ./exactm 1000000  60  23 500  20 131072 $X > e_1e6.txt
    TAPEHALF=200000000 ./exactm 10000000 1   24 5000 20 131072 $X > e_1e7_test.txt
    for s in 31 32 33 34; do TAPEHALF=200000000 ./exactm 10000000 10 $s 5000 20 131072 $X > e_1e7_$s.txt; done   # stopped after 28 minutes: 3 to 4 machines each
    for s in 41 42 43 44; do TAPEHALF=200000000 ./exactm 10000000 60 $s 5000 5 131072 0.01 0.02 0.03 > f_1e7_$s.txt; done
    python3 src/exact_summary.py all e_1e4.txt e_1e5.txt e_1e6.txt e_1e7_*.txt f_1e7_*.txt   # all.csv, all.pkl
    python3 src/exact_tables.py all.pkl results/
    ./coins 10000 400 5 5 10 2000 0.005 0.02 0.05 0.11;  ./coins 100000 100 6 50 10 2000 0.005 0.02 0.05 0.11
    ./coins 1000000 30 7 500 10 2000 0.005 0.02 0.05 0.11;  python3 src/ideal_run_law.py 6000

A machine at N = 10⁷ takes about 90 s for 218 pasts on one core and 0.6 GB of memory; N = 10⁴ to 10⁶ take about ten
minutes together. The raw per-past lines (50 MB) are in the project's files under `random-machines-step-b/`, not in
the repository.

Limits of these data: pasts of one machine are not independent (20 scheduled pasts per checkpoint, 5 in the second
N = 10⁷ batch); the edge sample at N = 10⁷ is 1,194 pasts of 257 machines at x ≤ 0.035; "trap-like" means "reached
131,072 steps", which does not separate true loops from long sweeps; the coin tallies classify a cell by its state at
the past, so two cells written by the same unexposed transition are both counted as coins.
