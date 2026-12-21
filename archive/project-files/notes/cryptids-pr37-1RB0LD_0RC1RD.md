# How cryptids PR #37 proves 1RB0LD_0RC1RD_1LA1RA_1LE0LE_1RF0LA_0RA--- never halts

Source: google-deepmind/cryptids pull request 37 (Tom Zahavy, 21 Nov 2026, open, head ee4318b),
file `BusyBeaver/BB6/NonHalt/M_1RB0LD_0RC1RD_1LA1RA_1LE0LE_1RF0LA_0RAHHH.lean` (4,650 lines).
The final theorem is `is_not_halt : IsNotHalt target`, where `target` is loaded from the machine's
name. The file has no `sorry` and no `native_decide`: its certificate is checked by
`decide +kernel`. Read 24 Nov 2026. Compile status is in the sweep thread and in external.json.

## Our status before this
G01 / F04 / R15. When the head is at the left end in state D, the tape is
`D> 1 00 (10)^m T`. One round sends m to about 4m/3 and rewrites the short tail word T. We had the
exact round map, iterated it 100,000 rounds (past 10^24990 steps) without a halt, and searched
90,000 (residue, tail) pairs without finding a halting round. Our page said a proof would need "an
invariant on the tail language". We never found that invariant.

## What the proof does
1. **Run-length encoding with digits.** The left tape is a list of digits d, each written as the
   block `1 1^d 0`. The right tape is a list of digits z, each written as `0^z 1`. There are three
   head modes (A at the boundary, A after a 0, E moving left). About 25 one-shot rules
   (`step_mAR_*` and the like) are proved by direct stepping, and together they give a macro
   simulator, `stepMacroWithCost`, with a soundness proof. Accelerated lemmas on top of it
   (`seg_desc_run`, `seg_drain` (quadratic), `seg_sea_enter`, `seg_era_mod0/2`) cover whole
   sweeps.
2. **The outer loop is a 4/3 counter that only has to stay large.** Write `E k` for the left
   list `0 0 1^k 0`. `loop_safe` shows that from `A at E k` with an arbitrary right tape R, and
   k ≥ 42, the machine reaches `A at E k'` again, with
   `k' = 2·⌊2(k − 10 + c)/3⌋ ≥ 42`, where c ≥ 0 is a number the tail supplies. The tail never has
   to be tracked: only "k ≥ 42" is carried, and a strong induction on step fuel closes the loop.
   From blank tape, the machine reaches `E 78` after 44 steps and 8 explicit eras
   (2, 6, 12, 20, 30, 44, 62, 86, 118).
3. **The tail is handled once, for every tail at the same time.** The hard part of each round is
   the excursion where the head works through the head of the right tape: our "tail rewrite",
   and the only place a halt (D on 0 with a 0 to its left) can happen. Two certificate nodes
   cover it: `E(6, ANY)` (node 576) and `S1(7, ANY)` (node 577). Each says that from this left
   context, with any right tape at all, the excursion either runs forever or exits in one stated
   form. That form is a run of 2s followed by a digit ≥ 5, and the exit leaves the left counter
   intact.
4. **The certificate is a 578-node DAG of summaries.** A node is a left context, `a d`, `s d`,
   `s1 c` or `e k`, with d capped as `capD d = d if d < 9, else 6 + d mod 3`. It also carries an
   abstract right tape from a small domain `RT`: empty, exact head 0 or 3 to 6, ≥7, ≥5, ≥3, ≥2,
   ≥1, runs of 1s or 2s of length 1 to 4 or ≥4, or anything. Each node lists its possible exits
   in 9 buckets (174 different bucket lists in all). Each node's claim, "safe from here to one of
   my exits", is proved from the claims of nodes earlier in a topological order (procedure-call
   summaries). This is the assume-guarantee / CPS style of busycoq PR #112, with an abstract
   domain over run-length digits in place of a DFA. The checks run in 19 kernel `decide` chunks.

## What we can learn
- **Stop tracking the messy end exactly.** Our approach enumerated tail words, found 90,000 of
  them, and never closed. Their proof needs no tail language at all. It shows that one excursion
  is safe for every tail, given only a few abstract facts about the first digits, and that the
  excursion always hands back a counter at least as big as needed. The question to ask is "what is
  the weakest fact about the tail that keeps the excursion safe?" (often nothing), not "which tails
  occur?".
- **The counter only needs a lower bound.** Growth of 4/3 and `k ≥ 42` is enough. There is no
  number theory: the mod-3 dependence appears only through `capD` and `⌊2a/3⌋`.
- **Use summaries, not a closed set.** A DAG of "context, then exits" lemmas, checked by
  kernel decide, worked here and in busycoq #112. Flat closed-language searches (CTL, n-gram, SAT
  DFA) failed on both machines. The summary-certificate method looks like a general tool for
  "counter plus messy end" machines.
- **Where to try it next:** the rest of F04 (48 machines in families_13nov.json) and R15 (95 in
  families.json) have the same shape: a growing counter block next to a short disordered end. A
  generic version would take the machine and a run-length digit encoding, generate the macro
  rules, explore excursions over an abstract-tail domain like `RT` with a capped left digit, emit
  the summary DAG, and check it with kernel decide in Lean. Good first targets are the
  "counter with disordered right end" holdouts where our tail enumerations grew without closing.
