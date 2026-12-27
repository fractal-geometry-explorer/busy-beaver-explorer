# Halts-iff maps for DeepMind's cryptids PR 109 one-sided word-stack reductions

[google-deepmind/cryptids pull request 109](https://github.com/google-deepmind/cryptids/pull/109) (Tom Zahavy,
head `3392f63`, opened 14 December 2026, not merged as of 21 December) proves `HasOneSidedWordStackReduction` for 19
of our holdouts. That trusted definition is an existential: it says *some* word-stack system simulates the machine,
so on its own it is not a statement about any particular map. This folder turns each file into a concrete halts-iff
map without waiting for the merge:

    IsHalt target ↔ ∃ j, iterGuardedStack stepStack j s₀ = none

with `stepStack` and `s₀` the file's own macro step and start state.

## How

The trusted definition requires, for the file's concrete witnesses, that every valid state either takes a macro step
of `n ≥ 1` machine steps (`UnifiedJBLU` starts with `1 ≤ n`) to another valid state, or halts within 64 steps, and
that blank tape reaches `s₀`. One generic lemma (`isHalt_iff_orbit_none` in `thm_A.lean`) turns those three facts into
the iff. The facts themselves are DeepMind's: `osws_part% thm i` (`elab_A.lean`) reads the `i`-th component off the
proof term of the file's goal proof `has_one_sided_word_stack_reduction_tm` (31 step soundness, 32 halt soundness,
36 validity of `s₀`, 38 blank-tape entry). Two files prove the goal as `witnessN.toHasOneSidedWordStackReduction`;
there the witness structure's fields are used instead. Lean type-checks every use, so a wrong position could only
fail the build, never give a false theorem.

Everything is appended after DeepMind's text; their files stay byte-identical up to that point. All appended
theorems are `private` (some witnesses, such as `s₀`, are private in DeepMind's files, and a public statement cannot
mention them) and are checked in the same file with `#print axioms`. Where DeepMind split a proof into `Proof.lean`
and `SolutionPart*.lean` (7 machines), `Proof.lean` gets the map on `target_tm` and the parent file gets
`IsHalt target ↔ IsHalt target_tm` from DeepMind's own `target_eq_target_tm`.

## Files

| file | what |
|---|---|
| `build.sh` | fetch cryptids at `3392f63`, Mathlib cache, append, build the 19 modules, collect the axiom report |
| `append.py` | `probe` (find each goal proof's witnesses, by Lean) and `final` (append the maps) |
| `elab_A.lean`, `thm_A.lean`, `suffix_B.lean`, `suffix_B_split.lean` | the appended Lean text (templates) |
| `probed.json` | witnesses found by `append.py probe` (Lean's own printout of each goal proof's components) |
| `goalfiles.txt`, `targets.txt` | the 19 modules holding the goal proofs, and the 19 top modules to build |
| `axioms.log` | `#print axioms` of all 38 appended theorems from the build of 21 December 2026 |

## Result (21 December 2026)

All 19 modules build (Lean v4.35.0-rc4, Mathlib from cache.mathlib.org, about 10 minutes on 4 cores). Every
appended theorem, and DeepMind's own `has_one_sided_word_stack_reduction` for each machine, depends only on
`propext`, `Classical.choice` and `Quot.sound`. Recorded as `dm_onesided` (with `halts_iff`) in
`holdouts/external.json`, which puts a "compiled here, with a halts-iff map" box on each machine page.

These are reductions, not verdicts. As `holdouts/recent-proofs/deepmind-pr109-dec14.md` says, such a system is a
faithful accelerated simulator of the run; the map makes it a citable one. Halting stays open for all 19.
