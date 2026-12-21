# Right-end layer of the rule-102 machines (leads-50-20261206 item 12)

Thread "Decode the rule-102 far-end layer", 6 Dec 2026.  Scripts here; they import the model of
`holdouts/1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---/py/endlaws.py` (G = one round trip of the tail, free parity).
`seen300k.pkl` = 300,000 tails reached from `2$` with every parity input (endlaws.bfs).

Notation: tokens `m` (group of m single 1s + 000), `m_s` (gap of s zeros), `m$` last group.  "regular" = odd m, gap 3.
Slots from the front of the tail: f/s = first/second member of a pair of a regular group and the next token,
d = an irregular token read alone in a first slot.

## Findings

1. **Particles.**  Away from the end (7+ tokens from it) only four kinds of token occur: regular odd groups,
   even groups `e`, `3_0` (T) and `3_2` (S).  Tagged bigrams there (`interior.py`, `bigdist.py`): T is always followed
   by an even group; S always by an odd one; a T or S in a second slot always has `1` as its partner.
   All other tokens (`1_0`, `1_2`, `1_5`, `2_0`, `2_2`, ...) occur only within about 6 tokens of the end (or at the very
   front of a short tail).  In 300k tails, only ~260 contain any such token.

2. **The halting ingredient `1_0` is born only at the end**, when the sweep reaches end forms like `3_2 3_0 1$`,
   `3_0 e 3_0 1$`, `3_0 2_0 1$` (`life.py`); it then sits as `... o o o 1 1_0 1$` with at least 3 regular groups
   (5+ tokens to the nearest even group) in front, and is consumed by the next sweep that reaches it.

3. **Fuses (the mechanism a halt would need).**  An even group e = 2 (mod 4) in a first slot followed by c = 3 (mod 4)
   writes `1^j 3_0 (c-1)` with j odd, so the 3_0 lands in a second slot behind a `1`: the pair (1, 3_0) doubles the
   rest, and the new even c-1 is again 2 (mod 4).  So at the next visit the even group runs through a whole stretch
   of groups = 3 (mod 4) in one visit (one nested double per group), merging them into one big group
   (`1 3_0 2 3 3 5 1 2$ -> 19 1 5 2$`).  It stops at the first group = 1 (mod 4).  If that group is the `1` in front
   of `1_0`, the machine halts (`2 3 3 3 1 1_0 1$` halts two round trips later).  e = 0 (mod 4) stops at once
   (its 3_0 lands in a first slot and annihilates the pair).
   In the 300k tails no even group is followed by a run of 3 (mod 4) groups and then `1 1_0` (`chain2.py`).

4. **So the sizes mod 4 of the regular groups matter.**  Abstractions that keep only parity or first/last of runs
   (`skelbfs*.py`, `ngclose.py`, `skgram.py`, `zlearn.py`, `zones*.py`) all leak into halts by building fuses that the
   real dynamics never builds.  Scrambling every run of regular groups with random sizes on reachable tails
   (`runfree.py`, 200k steps) finds no halt, but a systematic search over such skeletons does (via fuses).

## Dead ends (recorded so nobody repeats them)

- token n-gram closures (tags f/s/d, sizes exact to K and mod 4 above), N = 3: halts within 3 rounds; N = 4, 5:
  thousands of new grams per round, no convergence (`ngclose.py`).
- three-zone (front word, interior n-grams, end word) learning: leaks via junctions (`zlearn.py`).
- end-zone closure (last k tokens, any realistic prefix): k = 4, 7 leak; with junction class: no saturation (`zones*.py`).

## 6 Dec, later: end-zone closure and the interior grammar
- ezone4.py (last 10 tokens, size classes 1,3,O1,O3,2,4,E2,E0, interfaces limited by interior 5-grams) CLOSES: 64,922 zones, no halt; same on seeds and on table 2 (ezone4_K10_D9_N5_m0.pkl).
- But it is conditional: the joint interior 5-gram grammar (joint2.py) does not close; it keeps growing and finally reaches junk halts. So no proof yet.
- Repo: fuses.py + README/status/explainer queued as merge-train/incoming/rule102-fuses.patch.
- Next idea: a sound interior "defect grammar" (free odd sizes, sizes mod 4 tracked only near 3_0/3_2/even defects), or a joint closure carrying mod-4 classes near defects.

## 7 Dec: laws completed, sound abstract interpreter (absint/)
- Two missing laws found (absint/lawcheck.py has the full law-only G):
  * second slot, gap 2, followed by a single 1 (`a m_2 1 y'`): double: pre, m+2, a'+1, gg[1:], with gg = G(G(y')), a' = gg[0].
  * `a m_2 1$`: pre, m+2, 2, 2$.
  With these, the laws alone reproduce G on every suffix of 3,000 random BFS tails (42,254 words, machines 0 and 3, no
  exception, none uncovered); bigger checks in absint/lc*.txt.  (The even-touching case `2j_0` is still not written as
  a law; it appears ~1 in 30,000.)
- absgraph.py: sound abstract interpretation of G (least fixpoint of the laws) on a graph of derived words, sizes as
  classes (1..4 exact, mod 4 above), nodes merged by key (first F tokens, last R tokens, flag T = (3 mod 4)* 1 1_0 ..).
  Result: no halt found, but no closure either: the state space is ~130 nodes up to round trip 9 and then jumps past
  80,000-130,000 (F,R = 2,4 / 3,8 / 4,6) and evaluations slow to a crawl.  Real tails need ~157k (4,6)-keys by depth 40
  and still grow, so window keys cannot give a small invariant.  firstjunk.py: the first never-seen bigrams come from
  merged fronts (e.g. `2 1 1_0 ...` merged with `2 1 5 ...` at F=2).
- danger.py: from `[pre] e 3^k [mid] x 1 1_0 1$` with x = 1 mod 4 no halt in 4 round trips (all parities); with
  x = 3 mod 4 it halts at once.  All 148 tails with 1_0 among the 300k have `x 1 1_0` with x = 1 mod 4 (or 1_0 at the
  front, behind the bulk).
- The earlier free-interface zone closure (ezone2, K=10) is sound but leaks through repeated "even just left of the
  zone" interfaces: e.g. an even freezing in front of a zone that starts with a lit fuse `1 3_0 2 3 ..` gives `1 3_2 3_0`,
  which makes 1_0 far from the end.  A proof needs some provable constraint on what can sit left of the end zone.

## 7 Dec, later: sound end-zone closure (absint/zone.py)
- zone.py: last K tokens as class words (sizes mod 4), every left neighbour L of 1-2 tokens, G by the class-level laws
  (exact branching on sizes), whole short tails followed exactly.  left_interior.py restricts L to the interior particle
  grammar (odd, even, 3_0 -> even, 3_2 -> odd).
- K=6 with free L: gaps grow without bound (1_7, 1_9, ...) via repeated freezes behind a touching odd group, then OOM.
- K=5 with interior L: thousands of halts within 33k zones (leaks), then MemoryError; K=8: OOM at once.
- Cause of the blow-up: runs of single 1s written by big odd groups (1^((a-1)/2)) have exact lengths that matter (parity
  and position), so one 8-token zone of big groups has ~11^4 images.  A workable version needs a symbolic "run" token
  (pattern^k with k >= R and k mod 2), i.e. an abstraction of the sea of odd groups, and a C implementation.
- The thread "Prove no lone 1 in the rule-102 bulk" is about 1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB, not this family,
  so no bulk-side rule comes from there.  Its idea (XOR pass = multiplication by (1+v) on GF(2) series; "Pascal depth"
  invariant) might bound fuse lengths if the fuse has a linear core: untested.

## 7 Dec, later: sea abstraction (absint/sea.py, seawalk.py)
- Pascal-depth idea (from the 1RB1LB_1LC0RD thread): runs of 3-mod-4 groups behind a 2-mod-4 even group grow with BFS
  depth (max 1,3,4,5,6,7 at depths 5..40), so a depth bound does not bound fuses.  Not pursued.
- sea.py: regular odd groups farther than T tokens from every particle merged into one token S (any sea); laws
  evaluated with S decomposed; least fixpoint with dependencies.  T=0 and T=1: false halts at once (`e S 1_0 1$`,
  `2 1_0 1$`): the guard `x 1 1_0` needs 2 exact tokens.  T=2: no halt in 16 full rounds (21,876 abstract tails,
  still growing x1.7-2.5 per round) and none in 80 random walks 80 round trips deep (tails stay <= 15 tokens).
- The particle count is not bounded (real tails: up to 7 non-sea tokens by depth 40), so a widening is needed.
  X = "any left part" (free interface: untouched, G, G(L y), G(a L y) for interior tokens L) in front of the last P
  particles: P=2 gives false halts (`e 1_0 4 3_0 1$`); P=3, 4 run out of memory in Python (7 GB) at round 10/14.
- Uncovered laws met: even touching `2_0 c` for c in 1,2,3,4,B0..B3, and (3_2 then 1_5 / 1_0) in second slots.
- Next: C port of sea.py with the X widening, P=3..5.
- Later the same day: capping particles also inside intermediate words (needed: nested doubles such as
  G(3_2 1 3_0 2 S 1 B1 3_0 1$) apply G four times and multiply particles).  P=3: 190k memo words, single images of
  27k words, work queue 112k after 6 min; P=4: 534k memo words, an image of 133k words.  No halt seen, but no sign of
  closing: exact classes in a 2-token window around each of 3-4 particles is a space of ~10^10 and the abstract
  reachable part keeps growing.  Coarser windows (T<2) or fewer particles (P=2) give false halts.  Conclusion: this
  family of finite abstractions sits between "leaks" and "too big"; a proof likely needs a different idea
  (a potential or counting argument for evens arriving at the end zone), not more compute.
