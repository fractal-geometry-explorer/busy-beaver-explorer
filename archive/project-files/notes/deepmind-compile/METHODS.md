# What we can reuse from DeepMind's BB(6) proofs

Written after compiling 26 of their modules at commit `3647718`. See `tools-deepmind/README.md` for the build and audit.

## How their proofs are structured

- **`IsValidAcceleration M start encode next`.** This is the core object.
  - `encode` maps abstract states to tape configurations, and `next : S → Option S` is a computable map.
  - It has three obligations: blank tape reaches `encode start`; each `next s = some s'` is a `ReachesPlus` step; and each `next s = none` reaches a halt.
  - From these, `isHalt_iff_acceleration : IsHalt M ↔ CollatzHalts next start` follows.
  - This is the same shape as our `halts_iff … ↔ ∃ k, orbit … k = none`.
- **`highLevelNext`.** On 10 of the 15 maps, they compose `next` with a Poincaré section and contract transient states. The result is a second `IsValidAcceleration` that gives a coarser map.
- **`IsClosedPatternSet` / `HasCollatzReduction` say nothing about halting.** They only state that the reachable configurations stay in a finite family of RLE patterns, each of which steps to another pattern or to a halt. Any machine whose orbit is regular satisfies them. Only the `isHalt_iff_*`, `IsHalt` and `IsNotHalt` theorems should be cited as results.
- **The 10 proofs matching busycoq PRs 44–53 are not ports of the Rocq.** (Corrected 18 Nov; see `../deepmind-busycoq-match.md`.) PRs 47–53 are by Alex Havrilla of DeepMind and are Rocq versions of DeepMind's own Lean, which reached cryptids on 6 Nov. PR 44 is Alk's, and DeepMind's Lean proof of that machine uses a different method. The Lean proofs use their `Calculi/` library, which draws on busycoq's `Queue_v1.v` halt-budget calculus, the excursion word algebra, and the `DivModCases` views, so they are not new methods.
- **A6 uses a reflective RLE engine** (`WordRLE`, `AffRLE`, `ElabRLE`).
  - An elaboration-time search finds a return certificate $C(k+8) \to C(k+9)$ for all $k$. It is an affine-exponent replay of 9,844 sweeps and 67 countdown cycles.
  - Lean's kernel then checks it by `decide`, with no `native_decide`.
  - Entry to $C(8)$ takes about $7.5 \cdot 10^{17}$ raw steps, replayed in compressed RLE form.

## What we could reuse

1. **Their A6 engine, for our "regular but huge" machines.** Some open machines on our list reach a configuration family $C(k)$ after a long but regular transient, and then return $C(k) \to C(k+1)$ with affine block counts. For these, `discoverReturnCert` and `verifyReturnCert_sound` are a general non-halting prover. This is the main transferable method. It needs Mathlib and Lean 4.35, so it would be run in their repo against our machine, not ported into our library. Candidates are machines our triage marks as "translated cycler / affine return" but which are too long for our deciders.
2. **Contracting a map to a Poincaré section, for our existing maps.** Several of our maps have many node types, for example the 26-case `inner` recursion in `Map.lean` for `1RB1LF_1RC1RF_0LD1RE_---1LC_0RB1RE_1LA0LE`. Contracting them to one section, as `highLevelNext` does, would give smaller maps that match what our explainer pages describe. We did this once by hand with `Doubling.lean` for `1RB1RA_0LC0RE_…`.
3. **`HardnessEvidence`-style lemmas.**
   - These are explicit witness states with `next s = none`, and parametric residue classes (MOD, EQ, DIV, POW) that halt in one step.
   - They are cheap to prove on our maps.
   - They make the statement "halts iff the orbit hits this set" concrete on each page.
4. **Cite rather than port.**
   - Our library is Lean 4.34 core with no Mathlib. Their proofs use Mathlib tactics such as `ring` and `linarith`, and their own large calculi, about 2.5 MB for the 11 modules.
   - Porting the proofs would cost far more than citing them with a reproducible build, which is what `tools-deepmind/` does.
   - The 15 maps are best cited as "halts-iff map, DeepMind's Lean, compiled here". One exception may be worth porting: for `1RB1LF_0RC1RD_1LA1LD_1LE0RA_---1LC_0LA1LA`, their unconditional map removes our `.small` assumption, and porting just the missing small-case lemmas may be cheap.
