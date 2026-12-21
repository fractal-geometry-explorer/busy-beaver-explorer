# Lead 8 (Discharge NoBreak) — assessment, 6 December 2026

Verdict: not dischargeable as a separate piece of work. Closed without repo changes.

1. 1RB0RE_1RC0RC_1LD---_0LB1LE_1RF0LD_1RA1RF: `NoBreak.lean` already proves
   `(∀ k, (H75625W.arun k (.EO [true,false] none true)).isSome) → ¬halts ∧ ¬twin halts`.
   That hypothesis is word for word the open question of the Pascal holdout
   1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF (its `not_halts_of_arun`, End.lean). "Proving it from the
   twin's list map" means settling that holdout. Its README records that perturbed list orbits halt at
   ~0.5-1% per crossing (Collatz-like probabilistic halter), and 2.35e8+ list steps of the real orbit
   show no failure; no invariant is known. No cheaper route: a break is exactly a failure point of
   the same list program (watched twin), so a weaker hypothesis would need new list-level structure.
2. The two "Twin.lean partners" named in the lead are not in this situation at all:
   1RB1RD_1LC0RE_1LD1LC_1RA0LB_0RD0RF_0RD--- (busycoq PR 93) and
   1RB0LB_0RC0LD_1LD1RE_0LA0RF_0RD1RB_0RC--- (busycoq PR 59) both HALT by outside Rocq proofs,
   as do their twins 1RB1RD_1LC0RE_1LD1LC_1RA0LE_1LC0RF_0RD--- (PR 93) and
   1RB0LB_0RC0LD_1LD1RE_0LA0RF_0RD1RF_0RC--- (PR 59). For halting machines NoBreak is false
   (a halt is itself a break), so there is nothing to discharge.
   For the "one lemma away" board (lead 37): list 1RB0RE_1RC0RC... under "same as the Pascal
   holdout", not as a separate one-lemma item; drop the two partners.
