# The path lemma for spliced itineraries: what is proved and what is not

The handoff note lists "the path lemma for spliced itineraries" as not written up. Writing it out shows that it is
**not routine**: the counting part can be proved, and is below, but the lemma itself needs two facts about machine
paths that nobody has proved. This note states the lemma precisely, proves the parts that can be proved, names the two
missing facts, and reports a new measurement that fits the conjectured shape.

Status in one table:

| piece | status |
|---|---|
| S1. The trap bound S′(L) is a sum over itineraries, each of weight 2^(−coins read) | proved |
| S2. Splitting by the number k of splices: S′ = S′₀ + S′₁ + …, with at most 2^k itineraries of k splices per start state | proved |
| S3. States with both transitions used: at most 2x²N in expectation, a share about x of the visited states | proved |
| S4. First-splice bound on S′₁ + S′₂ + … | proved, but too weak to be useful by itself |
| S5. **Spliced path lemma:** E[S′ₖ] ≤ W·(c·x)^k | **conjecture**; measured S′ₖ₊₁/S′ₖ ≈ 5x to 10x for k = 0, 1 (N = 10⁴ to 10⁶) |
| what S5 needs: (H1) window sums bounded at past times, (H2) weights nearly multiply across a splice | open; (H2) is the same bookkeeping as the "non-coin cells" item |

## Setting

All of this is in the halt-free model and follows `src/lazy.c`. Fix a fresh step: the machine has just used a
transition i for the first time, the head is at position p, and U transitions have been used (table share x = U/2N).
The **history** is everything the run has revealed: which transitions are used, their moves and next states, and the
write bit of every transition some cell written by which has been read. The write bits of the other used transitions are
**unrevealed**; by the lazy-revelation lemma they are independent fair coins given the history. The tape records for
each cell its last writer (a used transition) or that it is blank.

For a visited state r, redirect i to r and let the machine walk on. σ_r(L) is the conditional probability, given the
history, that the walk makes L steps using only used transitions. The trap bound is S′(L) = Σ_r σ_r(L) over visited r,
and E|T| ≤ E[S′(L)] for every L.

An **itinerary** from r is a sequence π = (e₁, …, e_L) of used transitions, e₁ belonging to r and each e_(d+1) belonging
to the next state of e_d. An itinerary fixes the head's positions and, step by step, the last writer of every cell (the
walk's own writes override the history's). So it fixes, at each step d, the writer w_d of the cell being read (or
"blank") and the symbol b_d the itinerary needs there, namely the symbol of e_d.

## S1. Itinerary expansion (proved)

**Proposition S1.** σ_r(L) = Σ_π 2^(−κ(π)), summed over the *consistent* itineraries of length L from r, where κ(π) is the
number of distinct unrevealed transitions among w₁, …, w_L. An itinerary is consistent if b_d = 0 wherever the cell is
blank, b_d is the revealed bit wherever w_d is revealed, and b_d = b_d′ whenever w_d = w_d′.

*Proof.* The walk follows π exactly when bit(w_d) = b_d for every d. If π is consistent this is one equation for each
of κ(π) distinct fair coins, so it has probability 2^(−κ(π)); otherwise it has probability 0. Different itineraries are
disjoint events because the machine is deterministic, and the walk survives L steps exactly when it follows one of
them. ∎

So S′(L) = Σ_r Σ_π 2^(−κ(π)). This is what `lazy.c` computes by depth-first search.

## S2. Splices (proved)

Follow an itinerary step by step. A step is a **coin read** if w_d is unrevealed and has not been read earlier on this
itinerary. At a coin read in state q:

- if only one transition of q is used, it is a **loss read**: one value of the coin continues, the other needs an
  unused transition and the walk escapes;
- if both transitions of q are used, it is a **splice read**: both values continue, along different transitions.

At every other step the symbol is known and the next transition is forced. Let k(π) be the number of splice reads and
ℓ(π) the number of loss reads, so κ(π) = k(π) + ℓ(π).

**Proposition S2.** From each r there are at most 2^k consistent itineraries with exactly k splice reads, and
S′(L) = Σ_(k≥0) S′ₖ(L) with S′ₖ = Σ_r Σ_(π: k(π) = k) 2^(−k)·2^(−ℓ(π)). In particular the unspliced part is
S′₀ = Σ_r 2^(−ℓ(π₀(r))), where π₀(r) is the single forced itinerary from r (the term is 0 if it dies or meets a splice read).

*Proof.* Between splice reads the itinerary is forced, and each splice read doubles the number of continuations. ∎

S′₀ is the quantity the single-path reduction and the path lemma are about: away from states with both transitions
used, π₀(r) replays the history from the visit to r onward, and ℓ counts the coin cells the replay has to match. The
parts k ≥ 1 are the **spliced itineraries**: at a splice read the walk may leave the stretch of history it was
replaying and continue along the stretch that followed an earlier or later visit to the same state q.

## S3. Few states can splice (proved)

**Lemma S3.** Let B be the number of states with both transitions used at the U-th fresh step, and set B = 0 if the
machine never makes U fresh steps. Then E[B] ≤ U(U − 1)/(2N) < 2x²N.

*Proof.* At the U-th fresh step every visited state owns at least one used transition (it was left at least once, or
it is the current state, which owns i), and every used transition belongs to a visited state. So B = U − V with V the
number of visited states. The visited states are the start state and the next states of the first U − 1 fresh
transitions (the U-th has not been followed yet). Let Y_k be the next state of the k-th fresh transition, or an
independent uniform draw if the machine makes fewer than k fresh steps. A fresh transition's next state is uniform and
independent of everything before it, so Y₁, Y₂, … are independent and uniform, and on the event that the machine makes
U fresh steps, V = D_(U−1) in the notation of CEILING.md, so B = U − D_(U−1), which is the number of repeats among
Y₁, …, Y_(U−1) (counting a return to the start state). The i-th draw is a repeat with probability at most i/N.
Summing, E[B] ≤ Σ_(i<U) i/N = U(U − 1)/(2N). ∎

The share B/V of visited states that can splice is therefore about x for small x (2x/(1 − e^(−2x)) − 1 if
survivorship is ignored). Measured at the checkpoints of the run below: 0.0043 to 0.0051 at x = 0.005, 0.0095 to
0.0101 at x = 0.01, 0.0195 to 0.0201 at x = 0.02, 0.0503 to 0.0508 at x = 0.05.

## S4. The first-splice bound, and why it is not enough (proved)

**Proposition S4.** Let d₁(r) be the step of the first splice read on the forced itinerary from r, and ℓ₁(r) the number
of loss reads before it. Then Σ_(k≥1) S′ₖ(L) ≤ Σ_r 2^(−ℓ₁(r)), summed over the r whose forced itinerary reaches a splice
read within L steps.

*Proof.* Every spliced itinerary from r starts with the forced itinerary up to step d₁(r). The weight of that prefix is
2^(−ℓ₁(r)), and the conditional probability of surviving afterwards is at most 1. ∎

This bound is true but far from small. The forced itinerary from r replays history from the visit to r at time s, and
it meets a splice read whenever the replay passes a state with both transitions used while reading a coin. Indexing
by the history time u of that state instead of by s, the right side is roughly

  Σ_(u: state at time u can splice) Σ_(s ≤ u) 2^(−cost of replaying [s, u] now),

and the inner sum is a window sum ending at time u, about W. So the bound is about W times the number of past times at
which the state can splice, which grows with the length of the run. What it ignores is that after the splice the walk
must still survive: it has to follow some other stretch of history all the way to the present and close up, and that
has its own cost.

## S5. The lemma that is wanted (conjecture)

**Conjecture S5 (spliced path lemma).** There are constants W, c and x₀ > 0, not depending on N, such that at every
fresh step with table share x ≤ x₀ and for every k ≥ 0 and L,

  E[S′ₖ(L)] ≤ W·(c·x)^k,  and so E|T| ≤ E[S′(L)] ≤ W/(1 − c·x).

For k = 0 this is the path lemma for single windows. The trap bound K of the union bound would then be W/(1 − c·x₀):
splicing costs a factor 1 + O(x), as the handoff's "bookkeeping" line expected.

**Where c·x comes from.** Take a one-splice itinerary. It replays a window [s, u] of history, where the state q at
time u owns two used transitions; reads a coin there; and continues along the other transition of q, replaying history
from another visit u′ of q up to the present time t, where it closes up. If the two costs added, its weight would be
2^(−cost[s, u])·2^(−cost[u′, t]). Summing over s gives a window sum ending at u (about W). Summing over u′ gives the
present window sum restricted to times whose state can splice: about W times the share of such states, which is about
x by Lemma S3. With a factor for the number of visits u paired with u′, S′₁ ≈ c·x·W·W′, and each further splice repeats
the argument.

**What a proof needs.** Two facts, neither available:

- **(H1) Window sums at past times.** The path lemma bounds Σ_s 2^(−cost[s, t]) for windows ending *now*. The argument
  above also needs Σ_s 2^(−cost[s, u]) ≤ W for windows ending at an earlier time u but replayed on the present tape.
  For the simple random walk this is the same statement at time u. For machine paths the path lemma itself is still
  open (points (A) and (B) of the handoff), so (H1) inherits that gap and adds the change of tape between u and t.
- **(H2) Costs add across a splice, up to a bounded factor.** Proposition S1 gives weight 2^(−κ) with κ the number of
  *distinct* coins. Two segments of an itinerary can read the same coin: a transition used several times wrote several
  cells with the same bit, and the second segment also reads cells the first one wrote. Then κ is smaller than the sum
  of the two costs and the weight is *larger* than the product. So the product form is not an inequality in the
  right direction, and a proof has to bound how often coins are shared. This is the same issue as the "non-coin cells"
  bookkeeping (cells whose last writer has been used more than once, a share about 3.5x), which is also unwritten.
  The two items should be done together.

There is also a correlation to control in the step "about W times the share of such states": whether the state at
time u′ can splice is not independent of how cheap the window [u′, t] is. Lemma S3 bounds the number of such states,
not their weight in the window sum.

## Measurement: weight by number of splices

`src/lazy3.c` is `lazy2.c` with the L = 1,000 weight split by the number of splice reads on the branch (0, 1, 2,
3 or more). Runs: `lazy3 N machines seed`; rows are in `results/spliced_by_count.csv`.

| N | x | checkpoints | actual traps | S′₀ | S′₁ | S′₂ | S′₃₊ | S′₁/S′₀ ÷ x | S′₂/S′₁ ÷ x |
|---|---|---|---|---|---|---|---|---|---|
| 10,000 | 0.005 | 1,457 | 3.21 | 3.188 | 0.083 | 0.0026 | 0.0015 | 5.2 ± 0.4 | 6.3 ± 1.4 |
| 10,000 | 0.01 | 1,413 | 2.76 | 2.675 | 0.182 | 0.0120 | 0.0032 | 6.8 ± 0.4 | 6.6 ± 0.8 |
| 10,000 | 0.02 | 1,347 | 2.60 | 2.311 | 0.312 | 0.0326 | 0.0079 | 6.8 ± 0.4 | 5.2 ± 0.4 |
| 10,000 | 0.05 | 1,144 | 2.38 | 1.652 | 0.535 | 0.1250 | 0.0356 | 6.5 ± 0.4 | 4.7 ± 0.2 |
| 100,000 | 0.005 | 1,168 | 1.95 | 1.961 | 0.077 | 0.0028 | 0.0003 | 7.9 ± 0.6 | 7.3 ± 1.5 |
| 100,000 | 0.01 | 1,150 | 1.60 | 1.546 | 0.120 | 0.0082 | 0.0009 | 7.7 ± 0.6 | 6.8 ± 0.8 |
| 100,000 | 0.02 | 1,115 | 1.62 | 1.401 | 0.221 | 0.0260 | 0.0030 | 7.9 ± 0.5 | 5.9 ± 0.5 |
| 100,000 | 0.05 | 1,016 | 1.21 | 0.930 | 0.352 | 0.0852 | 0.0243 | 7.6 ± 0.5 | 4.8 ± 0.3 |
| 300,000 | 0.005 | 475 | 1.40 | 1.400 | 0.058 | 0.0023 | 0.0002 | 8.3 ± 0.9 | 8.0 ± 2.7 |
| 300,000 | 0.01 | 471 | 1.20 | 1.274 | 0.113 | 0.0033 | 0.0013 | 8.9 ± 1.2 | 2.9 ± 0.6 |
| 300,000 | 0.02 | 456 | 1.01 | 1.010 | 0.158 | 0.0177 | 0.0021 | 7.8 ± 1.6 | 5.6 ± 0.6 |
| 300,000 | 0.05 | 430 | 1.28 | 1.175 | 0.416 | 0.1088 | 0.0270 | 7.1 ± 1.2 | 5.2 ± 0.5 |
| 1,000,000 | 0.005 | 148 | 0.97 | 0.951 | 0.050 | 0.0006 | 0.0000 | 10.5 ± 3.5 | 2.4 ± 1.1 |
| 1,000,000 | 0.01 | 147 | 1.35 | 1.864 | 0.125 | 0.0047 | 0.0001 | 6.7 ± 2.0 | 3.7 ± 1.3 |
| 1,000,000 | 0.02 | 146 | 0.55 | 0.597 | 0.122 | 0.0217 | 0.0016 | 10.2 ± 1.4 | 8.9 ± 1.6 |
| 1,000,000 | 0.05 | 139 | 1.09 | 1.078 | 0.565 | 0.1540 | 0.0351 | 10.5 ± 2.0 | 5.5 ± 0.6 |

All values are means per checkpoint; ± is one standard error of the ratio. The depth-first search hit its node cap at 40
of the 12,222 checkpoints, where the weight left out averaged at most 0.0025 per checkpoint.

Reading. Each extra splice multiplies the weight by a small multiple of x, and the multiple is about the same for the
first and the second splice: 5 to 8 at N = 10⁴ and 10⁵, where the estimates are tight. That is the geometric shape of
Conjecture S5, and it agrees with the earlier single number "spliced weight ≈ 15 to 20 × x" once that is divided by
S′₀ ≈ 2 to 3.

Two cautions. First, the factor for the first splice is 6.3 ± 0.2 at N = 10⁴, 7.8 ± 0.3 at 10⁵, 8.0 ± 0.6 at 3×10⁵ and
9.5 ± 1.2 at 10⁶ (averages over the four values of x). The conjecture needs it to stay bounded in N, and these runs
cannot tell a plateau near 8 from slow growth. Second, a factor of 7x to 10x puts the convergence threshold of the
geometric series at x ≈ 0.10 to 0.14, right at the edge of the range x < 0.11 where the confinement lemma works, so the
survival lemma would have to stop at a smaller ε than the confinement lemma alone allows.

## What would finish it

1. Do (H2) first, together with the non-coin cells: bound the expected number of coins shared between two segments
   by a constant times x times their lengths, which should turn "weight ≤ product" into "weight ≤ product × (1 + O(x))
   per splice".
2. State the single-window path lemma for windows ending at any past time on the present tape (H1). For the simple
   random walk the existing proof already gives it.
3. Then the sum over itineraries is a geometric series, by induction on k using Proposition S2.
