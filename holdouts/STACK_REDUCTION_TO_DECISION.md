# From stack reduction to decision: how the 39 decided machines were settled, and a recipe

Written 3 December 2026. Sources:
- DeepMind's `StackReduction/README.md` at cryptids PR 58 (head `fdfcc90`). Its section "Cross-Directory, Lifted, and Resolved Stack Machines" lists 39 machines that have a `HasStackReduction` proof and were later decided: 16 never halt and 23 halt.
- The Lean proofs of 22 of them in cryptids `BusyBeaver/BB6/Halt/` and `NonHalt/` (PR 58 head).
- The Rocq proofs on busycoq's BB6 branch and in busycoq pull requests 30–125. Each machine was found by grepping the BB6 tree and reading the file headers and git log.

A stack reduction is a rule `T` on states `C(a, L, R)`, where `a` is a counter and `L` and `R` are stacks of block lengths. Lean proves that `T` simulates the machine from the blank tape and that one case of `T` is the halt. **The reduction decides nothing by itself.** In every one of the 39 cases, a second argument was layered on the reduced system.

## 1. Did the reduction cause the decision?

It did for about 16 of the 39, and did not for the rest.

- **About 16 were decided by DeepMind (Alex Havrilla, GitHub `Dahoas`) on their own reduced models.** These are busycoq PRs 22–28 (BEC), 35, 49, 56, 103, 105, 111, 112, 115–119 and 125, plus a proof of 30 November. The Rocq files use the same stack encodings, so here the reduction really was the first step.
- **The other 23 were decided independently, by a different route.** The deciders were Alk, Dennis Koshta, valu42, this project's own busycoq PRs 75, 108 and 109, and ccz181078's merged classes (FIB, SOBC, SOBL, SOMDC, Cubic, and the equivalence files). DeepMind's README lists these as "prior-baseline merged class" or cites the busycoq PR. Their Lean reduction was written after the decision, or alongside it.

So the 39 mainly show *which kinds of second argument close a reduced system*. They are not a proof that reducing first is necessary. In practice, though, every one of these proofs, whoever wrote it, works on a block, stack or counter abstraction of the tape. None works on raw cells.

## 2. The 39 machines

Verdicts: H = halts, N = never halts. Method letters refer to section 3.

| Machine | Verdict | Decided in | Method |
|---|---|---|---|
| `1RB0LC_0LA1RD_1LA0RE_1RE0RF_1LF---_1LB1RF` | N | busycoq PR 112 (Havrilla); later a FAR rewrite | N4: left half read over the tokens {1, 10}; a 10-state DFA on aligned token pairs; 18 step-indexed CPS contracts |
| `1RB0LC_1LC0RE_1RA1LD_1LA1LC_1RF0RA_---0LA` | N | PR 117 (Havrilla), shared `PR115_119Dispatch.v` | N2: 6-mode pair-stack, singleton wall, `EvalF`-closed predicate `W` |
| `1RB0LE_1LC1RD_1LA0RB_1RC1RB_1LF0LC_---0RC` | N | PR 119 (Havrilla) | N2: same 6-mode class. Base machine `tm484` reaches the wall `BR [0] ([1]++[1,1,2]^2)` at macro step 174; after that, doorway avoidance follows from `W` |
| `1RB0LF_1LC0LA_---1RD_1RF1RE_1LF1RD_1LB0RE` | N | PR 115 (Havrilla) | N2 + N3: 4-mode stack, wall reflections with a (+3q) shift, mutual big-step `BigF`/`BigD1`, invariant `InvAt m` by strong induction, mod-3 arithmetic |
| `1RB1LD_1RC0LA_1LA0RE_1LB1LA_1RF0RB_---0LB` | N | PR 116 (Havrilla) | N2: 6-mode class; the 12/12 mirrored conjugacy `tm484 → tm505` reuses `tm484`'s proof |
| `1RB1RF_1LC0RF_1LE0LD_1RC0LB_---1RA_1LB1RA` | N | PR 118 (Havrilla) | N2: 4-mode class shared with PR 115 (`Cfg581`) |
| `1RB1LF_0RC0RB_0LD1RB_1LE0LB_0LA1LC_0LB---` | N | PR 103 (Havrilla) | N2: macro stepper, bijective base-2 algebra, defect erasure, a 16-constructor closed invariant `Inv284` |
| `1RB1RB_0LC0LD_0LE1LD_1LB0RE_1RA0RF_1RD---` | N | PR 56 (Havrilla), "bimachine wave" | N2: unary stack plus a one-sweep transducer; a parametric word algebra and canonicaliser; wave checkers run by `vm_compute` |
| `1RB1RE_1LC1RC_0RF1LD_1LE0LB_1LB0RA_---1RA` | N | PR 125 (Havrilla) | N1: macro simulator over an AVL monoid tree; a 666,924-step orbit certificate, then a 25,928-step translated cycle at the macro level |
| `1RB0LD_0RC1RA_1LD1RC_1LE0RF_---1LA_1LF0LA` | N | Havrilla, 30 November (BB6 file) | N5: a bouncer with a 51-cell right crystal and a 3-cell left crystal |
| `1RB0RC_1LC1RB_0RE1LD_0LC1LA_1RF1RA_---0RB` | N | `PR_BEC.v` (from PRs 22–28, Dahoas and Koshta) | Bell eats counter (N2-type invariant) |
| `1RB0LB_1LC1LB_1RD1LA_0RE0RE_0RA1RF_---1RD` | N | PR 30 / `FIBv6.v` | N5: "fractal in bouncer". Token model with a running-XOR sweep; parity profiles as polynomials over GF(2); induction over epochs 2^k |
| `1RB1RA_1LC1RE_0LD0LD_0LE1LF_1LA0RA_---1LC` | N | PR 31 / `Eqv_v2.v` | N5: second fractal-in-bouncer (the Lean proof imports the first one's machinery) |
| `1RB0LC_1LC0RE_1LA1LD_1LA1LF_0RB1RA_1LC---` | N | equivalence class (`Eqv_v2.v`) | Lean proof of 47 lines: 17 elementary longitudinal tile rules on the flipped machine, taken from a sibling |
| `1RB0LE_1RC---_0RD0RB_1RE0LA_1RF0LF_1LD1RF` | N | `PR_SOBCv10.v` | N1: counter overflows with a tail lead to a translated cycle after a finite sequence of tail-aware rounds |
| `1RB1RA_1RC1LB_1LD0RA_1LA0LE_---0LF_0RC0LB` | N | `CubicMachines.v` | N1: blank tape reaches `cfg_CapCR 38379`, then a closed cycle `CapCR k ⊢⁺ CapCR (k+3)` repeats forever |
| `1RB0LE_0RC---_1RD0LA_1RE0RA_0LF1LD_1LC1RF` | H | PR 45 (Alk) | H3: Skelet-1-like longitudinal segment rules; the wall moves left, signals run through runs of `W`; counts in binary `N` |
| `1RB0RB_0LC1RA_1RD1LC_1LA1LE_1LF0LD_---0LA` | H | PR 64 (Koshta) | H2: a 3-state letter transducer on pair-letters {11, 01}; long runs `b^(12q+12+r)` behave like `b^r` slowed by 4^(q+1); 25 levels; only residues mod 3^k are carried |
| `1RB0RE_1RC0RA_0LD0LB_0LA1LE_1LC1LF_0LA---` | H | PR 49 (Havrilla) | H1/H2: one accelerated RLE semantics for both "RLE tower" siblings |
| `1RB1RF_0RC0RE_0RD1RA_1LE0LA_1LB0LD_0RD---` | H | PR 49 (Havrilla) | same as the row above |
| `1RB1LE_0LC1RE_---1LD_0RD1LA_0RF1RF_1RA0LB` | H | PR 75 (this project) | H2: multi-layer base-8/3 odometer; levels are transparent to hits; 223 symbolic ops cover 3,542 carries, about 1.27e758 steps |
| `1RB1LE_1LC1RE_1LE1LD_1LC0LA_1RF0LA_---0RA` | H | PR 105 (Havrilla) | H1: exact block-list stepper to hub `H 11,120`, then `Nat.rec` drains of 17,410 and 382,700 cycles on shape `[1,6,6,5^a0,3,5^a1,...]`, then the halt (beyond 10^80 steps) |
| `1RB0RB_1RC0RD_1LD1RC_1RF0LE_1LC1LE_---0RA` | H | equivalence class (`Eqv_v4.v`) | (class proof) |
| `1RB0RC_1RC0LD_1LD1RA_1LF0LE_---0RD_1LB0LA` | H | PR 35 (Havrilla), `PR_SOBL.v` | H1: SOBL accelerated simulation |
| `1RB0RD_1LC0RA_---1RD_1RA1LE_1RC0LF_1LE0LB` | H | `Sk1Class2_v4.v` TM12 (Koshta, PR 18) | H3: composition of one-call segments; one boolean computation replaces 22 checkpoints |
| `1RB0LC_1RC1RA_1LD0RE_1LA1LD_0RA0RF_0LD---` | H | PR 108 (this project) | H1: PR 93's ChaoticBell engine with one transition changed |
| `1RB0LE_1RC1RB_1LD0RA_1LA1LC_0LC0LF_0RB---` | H | PR 102 (valu42) | H1: the same engine, 21 macro rules |
| `1RB0RC_1RC1LB_1LD1RA_1LE0LB_---1LF_0LF0LC` | H | PR 111 (Havrilla) | H1: binary-N RLE stack simulator, 44 symbolic rules, 7 closed-form quadratic eras; `vm_compute` of 467,147 macro steps, about 1.87e54 steps |
| `1RB1LB_1RC0RD_0LA1RE_0RF1LC_1LA0RB_---1LC` | H | PR 66 (Koshta) | H2: levels; a counter word of value T counts to 4^(2+2T), then becomes T/3 and the remainder picks the next class; 14 levels; residues mod 2^k and 3^k |
| `1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB0LE` | H | PR 109 (this project) | H1: the ChaoticBell engine for T4, from start A, plus a detour lemma |
| `1RB1RD_1LC0RE_1LD1LC_1RA0LB_0RD0RF_0LC---` | H | PR 100 (valu42) | H1: the same engine; 427,055 `stepFast` calls |
| `1RB---_1RC0LE_0LD0RF_1LB0RE_0RC0LD_1RD1RA` | H | `PR_SOMDC23Halt.v` | H1: shift-overflow counter (binary words 0001/0101, separator 011); INCREMENT and OVERFLOW macros; a lazy run of separators |
| `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_1LB---` | H | `PR_SOMDC23Halt.v` | same as the row above |
| `1RB0LC_1LA1RB_0LD1LC_1RE1LF_0RE0RB_---0LE` | H | `CubicMachines.v` | H1: cubic-family closed forms, then computation |
| `1RB1LA_0RC1RD_1LC0LA_1LE1RE_0RB0LF_---0LD` | H | `CubicMachines.v` | same as the row above |
| `1RB0LE_0RC---_1RD0LA_1RE0RF_1LC1RD_1RE1RA` | H | equivalence class (`Eqv_Misc.v` → `CCAv2.v`) | (class proof) |
| `1RB0RE_1LC0RA_1LA1LD_0LC1LF_0LB1RB_1RA---` | H | PR 33 (Alk) | H1: an item model whose items form a binary counter; one-sweep theorems; batched `vm_compute` in 576,009 macro ticks; halts at step 5.8e17 |
| `1RB1LE_0RC1RF_1LD1RD_1LA0LB_1RC0LD_0RC---` | H | PR 66 class (`Eqv_RegularPairs.v`) | (class proof) |
| `1RB1LF_1LC1RE_1LD1RD_1LA0LB_0RC---_1RC0LD` | H | PR 66 class (`Eqv_RegularPairs.v`) | (class proof) |

## 3. The second arguments that worked

### Halting (23)
- **H1: accelerated exact run to the halt case (most common, about 14 machines).** Implement `T` with binary-`N` counts. Add *era-skip* rules: when a cycle subtracts constants from repeat counts, jump the whole drain in closed form (`Nat.rec`, division). Run the macro trajectory once and let `vm_compute` or `decide` check it. Examples: PR 111 (467,147 macro steps), PR 105 (hub chain, then two drains), PR 33 (576,009 batched ticks), PRs 100, 102, 108 and 109 (one shared engine, re-targeted by table isomorphism).
- **H2: level towers carried by residues (4 machines).** When counts are towers (4^(…), 8^(…)), never compute them. Represent each level's word with *symbolic* run lengths and carry only their residues mod 2^k or 3^k to the next level. Iterate levels until the reduced word halts. Examples: PR 64 (25 levels), PR 66 (14 levels), PR 75 (odometer, 1.27e758 steps), PR 49.
- **H3: longitudinal segment rules (2 machines).** Use the busycoq `segRLs`/`sideRLs` calculus over a moving wall; this is the Skelet-1 style (PR 45, `Sk1Class2`).

### Non-halting (16)
- **N1: the reduced orbit enters an affine or translated cycle (3 machines).** After a transient, `C(k) → C(k+c)`: the same shape with counts shifted by constants. Prove the transient by computation and the cycle by induction. Examples: `1RB1RA_1RC1LB_1LD0RA_1LA0LE_---0LF_0RC0LB` (from `k = 38379`, `c = 3`), PR 125 (cycle of 25,928 macro steps), `SOBCv10` (overflow leads to a translated cycle).
- **N2: closed invariant on the reduced state ("singleton wall", 8 machines).** Often one stack stays a singleton, and each wall cycle applies a big-step relation `EvalF` to the other stack. Find a predicate `W` on stacks that `EvalF` preserves, check that the halting doorway is never reached from `W`, and get eternal safety by strong induction on a step budget. Examples: PRs 115–119 (two transducers, five machines, shared dispatcher), PR 103 (`Inv284`, 16 constructors), PR 56, BEC.
- **N3: residue shields (used inside N2 and in DeepMind's reductions).** A mod-2, mod-3 or mod-4 invariant on counts or weights rules out the halting branch. Many reductions already carry one (`b % 4`, a mod-4 weight, an odd-bottom sentinel). When the shield covers *every* path to the halt case, it is the whole proof.
- **N4: token DFA plus assume-guarantee contracts (1 machine).** When no flat closed language exists, re-tokenise (for example {1, 10}), run a DFA over aligned token pairs, and use CPS contracts `SafeB P Q` nested like procedure calls (PR 112). This is a pushdown-style argument.
- **N5: special structure (3 machines).** Fractal-in-bouncer with GF(2) polynomial identities (PRs 30 and 31), or a bouncer with fixed crystals.

### Propagation
5 of the 39 were settled only by **equivalence to an already-decided machine**. The equivalence files are `Eqv_v2.v`, `Eqv_v3.v`, `Eqv_v4.v`, `Eqv_Misc*.v` and `Eqv_*Pairs.v`. In DeepMind's own proofs, E1 siblings and `TableIso` conjugates reuse one proof core (PRs 115–119; PR 116 reuses `tm484`). DeepMind marks 59 of our 124 reduced machines as siblings, twins or mirrors.

## 4. Recipe for a holdout that has a stack reduction

1. **Check classes first.** Grep busycoq BB6 (`verify/Eqv*.v`, `PR*Dispatch.v`) and DeepMind's README notes ("E1 sibling of …", "twin of …", "TableIso conjugate"). If any member is decided, the job is an equivalence proof, not a decision.
2. **Make `T` executable.** Transcribe the Lean rule (`step`/`next`/`stepAtomic`) into C or Python with big-integer counts. Validate it against the raw simulator on the first 10^6–10^8 steps: each `T` step must match a raw configuration. Record which `T` cases are halt doorways.
3. **Add era-skip rules.** For every case where the head drains a block or a run of identical blocks by a constant per cycle, replace the loop with its closed form. This turns 10^30+ raw steps into thousands of `T` steps (H1 needs this).
4. **Run and classify the reduced orbit.**
   - It **hits a doorway**: H1 certificate. Store the macro trajectory checkpoints, then port the engine to Rocq or Lean and check the run with `vm_compute` or `decide`.
   - **Counts explode into towers**: switch to H2. Make run lengths symbolic, find the per-level map, and carry residues mod 2^k and 3^k (choose k from the moduli that appear in `T`'s case splits).
   - **Shape repeats with counts shifted by constants** (compare successive states with equal stack length and mode, and look at their difference vectors): N1. Prove the cycle by induction on `k`.
   - **One stack stays bounded or singleton and the other is rewritten per cycle**: N2. Learn a closed predicate `W` on the rewritten stack. Start from the observed stacks, generalise to a regular language over block values mod m, and check closure under `EvalF` mechanically. Then check that no `W` state reaches a doorway.
   - **The halt case needs a residue pattern that never appears**: N3. Find the modulus (try 2, 3, 4, 6, 8, 12) that is invariant on every `T` branch and excludes the doorway.
   - **None of these** (chaotic block values, no small modulus, no closed `W`): try N4. Re-tokenise, use DFAs on token pairs or FAR with code, and use contracts. Or accept that the machine is Collatz-like; the 2-adic halving towers are the typical case, and none of the 39 is one.
5. **Certify in the reduced model, then lift.** Every proof of the 39 has the same shape: a soundness lemma for each macro rule, a blank-tape entry lemma, then the argument on the reduced model. Reuse `PairStackA`/`PairStackB` (Lean) or `PR115_119Dispatch.v` (Rocq) when the separators match.

## 5. Which families of our reduced machines to try with which branch

- **Interleaved pair-stacks (66 machines):** N2 first, because PRs 115–119 and 103 are exactly this family. If the orbit hits a doorway, use H1.
- **Bounded-digit counters (16):** H1 or N1. The counter is either an odometer that overflows into the halt (SOMDC) or one that settles into a translated cycle (SOBCv10).
- **Multi-layer odometers (8) and stride-k digit stacks (4):** H2, as in the PR 75 and PR 66 level towers.
- **Quadratic and exponential ladders (8):** H1 with era-skip rules (as in the PR 111 quadratic eras).
- **2-adic halving towers (12):** expect Collatz-like behaviour. Run step 4 to rule out N3, but no example among the 39 shows a way through.
