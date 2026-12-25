# What others know about 1RB0RF_1RC1LB_1LD1RE_1LB0LD_1RF0RC_1RA---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB0RF_1RC1LB_1LD1RE_1LB0LD_1RF0RC_1RAHHH.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/WordRunReduction/M_1RB0RF_1RC1LB_1LD1RE_1LB0LD_1RF0RC_1RAHHH.lean) (main at `b4d84c3`): reduction to runs of repeated words.
- Their family name: Bidirectional Multi-Bit Word-Stack Transducer. Their stated simulation reach: 10^998.7 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their step function `stepMacro`. The first 500 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Formal `HasWordRunReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
> `1RB0RF_1RC1LB_1LD1RE_1LB0LD_1RF0RC_1RA---`.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
step_to_HL
    (q q' : Fin 6) (x w : Fin 2) (rs : List (Fin 2)) (l r : zB) (hm : target_tm q x = some (some q', Stmt.write w Dir.left)) : ((l {{q}}> ((x :: rs) +> r)) [target_tm]⊢^{1} (l <{{q'}} ((w :: rs) +> r)))
d_scan_true
    ∀ (k : ℕ) (L R : zB), (L {{2}}> (rdataOn (List.replicate k true) R)) [target_tm]⊢^{5 * k} ((ones5 ^ k +> L) {{2}}> R)
e_sweep5_step
    (L R : zB) : ((ones5 +> L) <{{3}} R) [target_tm]⊢^{5} (L <{{3}} (rd0 +> R))
e_sweep5
    ∀ (k : ℕ) (L R : zB), ((ones5 ^ k +> L) <{{3}} R) [target_tm]⊢^{5 * k} (L <{{3}} (rdataOn (List.replicate k false) R))
b_sweep5_HL_step
    (L R : zB) : ((ones5 +> L) <{{1}} R) [target_tm]⊢^{5} (L <{{1}} (ones5 +> R))
b_sweep5_HL
    ∀ (k : ℕ) (L R : zB), ((ones5 ^ k +> L) <{{1}} R) [target_tm]⊢^{5 * k} (L <{{1}} (ones5 ^ k +> R))
b_sweep5_HR_step
    (L R : zB) : ((ones5 +> L) {{1}}> ([1] +> R)) [target_tm]⊢^{5} (L {{1}}> ([1] +> (ones5 +> R)))
b_sweep5_HR
    ∀ (k : ℕ) (L R : zB), ((ones5 ^ k +> L) {{1}}> ([1] +> R)) [target_tm]⊢^{5 * k} (L {{1}}> ([1] +> (ones5 ^ k +> R)))
push_false_step
    (w : List Bool) (R : zB) : (Conf w ([11] +> R)) [target_tm]⊢^{2} (Conf (false :: w) R)
push_false_rep
    ∀ (k : ℕ) (w : List Bool) (R : zB), (Conf w (([11] ^ k) +> R)) [target_tm]⊢^{2 * k} (Conf (List.replicate k false ++ w) R)
push_ones5_pair
    ∀ (q : ℕ) (w : List Bool) (R : zB), (Conf w (ones5 ^ (2 * q) +> R)) [target_tm]⊢^{10 * q} (Conf (List.replicate (5 * q) false ++ w) R)
de_scan_true
    (k : ℕ) (L R : zB) : (L {{2}}> (rdataOn (List.replicate k true) ([0] +> R))) [target_tm]⊢^{10 * k + 1} (L <{{3}} (rdataOn (List.replicate k false) ([1] +> R)))
de_scan_on
    ∀ (z : List Bool) (L R : zB), 0 < remB z → ∃ n, 1 ≤ n ∧ (L {{2}}> (rdataOn z R)) [target_tm]⊢^{n} (L <{{3}} (rdataOn (incB z) R))
bl_l1_step
    (L R : zB) : (([11] +> L) <{{1}} ([1] +> R)) [target_tm]⊢^{2} (L <{{1}} ([111] +> R))
bl_l1_rep
    ∀ (k : ℕ) (L R : zB), ((([11] ^ k) +> L) <{{1}} ([1] +> R)) [target_tm]⊢^{2 * k} (L <{{1}} ([1] +> (([11] ^ k) +> R)))
cInc
    (w : List Bool) (R : zB) (hw : 0 < remB w) : ∃ n, 5 ≤ n ∧ (([0] +> data w) <{{3}} R) [target_tm]⊢^{n} (Conf (incB w) R)
cReset_0
    (R : zB) : ((data []) <{{1}} ([1] +> R)) [target_tm]⊢^{5} (Conf [] ([1] +> R))
cReset
    (k : ℕ) (R : zB) : ((data (List.replicate k true)) <{{1}} ([1] +> R)) [target_tm]⊢^{2 * k + 5} (Conf [] ([1] +> (([11] ^ k) +> R)))
step_inc_on
    (w z : List Bool) (R : zB) (hw : 0 < remB w) (hz : 0 < remB z) : ∃ n, 6 ≤ n ∧ (Conf w (rdataOn z R)) [target_tm]⊢^{n} (Conf (incB w) (rdataOn (incB z) R))
steps_inc_on
    ∀ (m : ℕ) (w z : List Bool) (R : zB), m ≤ remB w → m ≤ remB z → ∃ n, 6 * m ≤ n ∧ (Conf w (rdataOn z R)) [target_tm]⊢^{n} (Conf (iterInc m w) (rdataOn (iterInc m z) R))
step_inc_true
    (w : List Bool) (k : ℕ) (R : zB) (hw : 0 < remB w) : ∃ n, 6 ≤ n ∧ (Conf w (rdataOn (List.replicate k true) ([0] +> R))) [target_tm]⊢^{n} (Conf (incB w) (rdataOn (List.replicate k false) ([1] +> R)))
LOverflow_from_DL
    (L : ℕ) (R : zB) : ∃ n, 5 ≤ n ∧ (([0] +> data (List.replicate L true)) <{{3}} R) [target_tm]⊢^{n} (Conf (List.replicate L false) ([1] +> R))
LOverflow_default
    (L : ℕ) (z : List Bool) (hz : 0 < remB z) : ∃ n, 6 ≤ n ∧ (Conf (List.replicate L true) (rdata z)) [target_tm]⊢^{n} (Conf (List.replicate L false) ([1] +> rdata (incB z)))
R10001_core
    (k : ℕ) (w : List Bool) (r : zB) : (Conf w (rdataOn (List.replicate k true) ([1] +> ([0001] +> r)))) [target_tm]⊢^{10 * k + 12} (Conf (true :: w) (ones5 ^ k +> ([111] +> r)))
mode2_count
    ∀ (k : ℕ) (w : List Bool) (r : zB), 2 ^ (k + 1) - 1 ≤ remB w → ∃ n, 6 ≤ n ∧ (Conf w (rdataOn (List.replicate k false) ([0] +> r))) [target_tm]⊢^{n} (Conf (iterInc (2 ^ (k + 1) - 1) w) (rdataOn (List.replicate k true) ([1] +> r)))
default_count
    (k0 : ℕ) (w : List Bool) (r : zB) (hw : 2 ^ (k0 + 2) - 2 ≤ remB w) : ∃ n, 6 ≤ n ∧ (Conf w (rdataOn (true :: List.replicate k0 false) ([0] +> r))) [target_tm]⊢^{n} (Conf (iterInc (2 ^ (k0 + 2) - 2) w) (rdataOn (List.replicate (k0 + 1) true) ([1] +> r)))
step_C_11
    (L R : zB) : (L {{2}}> ([11] +> R)) [target_tm]⊢^{2} (([01] +> L) {{2}}> R)
odd_ones5_C_to_pad3
    (p : ℕ) (u : List Bool) (r : zB) : ∃ n, 14 ≤ n ∧ ((ones5 ^ (2 * p + 1) +> ([0] +> data u)) {{2}}> ([110000] +> r)) [target_tm]⊢^{n} (Conf (List.replicate (5 * p + 3) false ++ (true :: u)) ([000] +> r))
qa_1001_even
    (q : ℕ) (w : List Bool) (r : zB) : (([111] +> (ones5 ^ (2 * q) +> ([0] +> data w))) {{0}}> ([10000] +> r)) [target_tm]⊢^{20 * q + 26} (([1110] +> data (true :: List.replicate (5 * q) false ++ (true :: w))) {{0}}> ([1] +> r))
qa_1001_odd
    (q : ℕ) (w : List Bool) (r : zB) : (([111] +> (ones5 ^ (2 * q + 1) +> ([0] +> data w))) {{0}}> ([10000] +> r)) [target_tm]⊢^{20 * q + 40} (Conf (false :: true :: List.replicate (5 * q + 3) false ++ (true :: w)) ([1] +> r))
pad3_to_qa1001
    (r0 : ℕ) (w z_rest : List Bool) (hrem : 2 ^ (r0 + 1) - 1 ≤ remB w) : ∃ n, 9 ≤ n ∧ (Conf w ([000] +> rdata (List.replicate r0 false ++ (true :: z_rest)))) [target_tm]⊢^{n} (([111] +> (ones5 ^ r0 +> ([0] +> data (iterInc (2 ^ (r0 + 1) - 1) w)))) {{0}}> ([10000] +> rdata z_rest))
resolveA1_sound
    ∀ (fuel : ℕ) (w z : List Bool), (trimB z).length < fuel → (trimB z).length + 1 ≤ w.length → 2 ^ (trimB z).length ≤ remB w → ValidState (resolveA1 fuel w z) ∧ ∃ n, (([1110] +> data w) {{0}}> ([1] +> rdata z)) [target_tm]⊢^{n} evalCfg (resolveA1 fuel w z)
resolvePad3_sound
    (w : List Bool) (r0 : ℕ) (z_rest : List Bool) (hz_trim : trimB z_rest = z_rest) (hlen : r0 + 1 + z_rest.length + 1 ≤ w.length) (hrem : 2 ^ (r0 + 1 + z_rest.length) ≤ remB w) : ValidState (resolvePad3 w r0 z_rest) ∧ ∃ n, 9 ≤ n ∧ (Conf w ([000] +> rdata (List.replicate r0 false ++ (true :: z_rest)))) [target_tm]⊢^{n} evalCfg (resolvePad3 w r0 z_rest)
resolveC1R0_sound
    (w : List Bool) (k0 : ℕ) (z3 : List Bool) (hcond : ((k0 + 1 + (trimB z3).length ≤ w.length ∧ 2 ^ (k0 + 2) - 2 ≤ remB w ∧ 2 ^ (trimB z3).length ≤ 2 * (remB w - (2 ^ (k0 + 2) - 2))) ∨ (trimB z3 = [] ∧ k0 + 1 = w.length ∧ remB w = 2 ^ w.length - 1))) : ValidState (resolveC1R0 w k0 z3) ∧ ∃ n, 12 ≤ n ∧ (Conf w ([1] +> rdata (List.replicate (k0 + 1) false ++ (true :: z3)))) [target_tm]⊢^{n} evalCfg (resolveC1R0 w k0 z3)
word_run_step_sound
    (s s' : Sys) (hv : ValidState s) (hsm : stepMacro s = some s') : ValidState s' ∧ ∃ n, StrictFrameProgress specL specR s s' n ∧ ((evalCfg s) [target_tm]⊢^{n} evalCfg s')
stepMacro_none_halts
    (s : Sys) (hv : ValidState s) (hsm : stepMacro s = none) : ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)), 1 ≤ n_h ∧ n_h ≤ 32 ∧ ((evalCfg s) [target_tm]⊢^{n_h} cfg_h) ∧ (step target_tm cfg_h).isNone
cInc_aux
    ∀ (w : List Bool) (R : zB), 0 < remB w → ∃ n, 4 ≤ n ∧ ((data w) <{{1}} ([1] +> R)) [target_tm]⊢^{n} (Conf (incB w) R)
```

## Wiki and community tracker

- Tracker class: Shift-overflow counter.
- Newer tracker: Halts if and only if some overflow value has only base-4 digits 0 or 1.
- Tracker: simulated to: 1e183 steps

## Used here

- DeepMind's word-run map ran here for 100,000,000 macro steps (5 December), no halt.
- DeepMind's map ran here for 16,777,215 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^165.5 steps (trusted).
- Our own model ran deeper, a run that the ledger does not count: 10^9,553 steps without a halt (`README.md`, computed; `tools/outside/our_depths.json`).
