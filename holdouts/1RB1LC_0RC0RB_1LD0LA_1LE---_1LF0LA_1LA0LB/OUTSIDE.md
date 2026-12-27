# What others know about 1RB1LC_0RC0RB_1LD0LA_1LE---_1LF0LA_1LA0LB

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1LC_0RC0RB_1LD0LA_1LEHHH_1LF0LA_1LA0LB.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/WordRunReduction/M_1RB1LC_0RC0RB_1LD0LA_1LEHHH_1LF0LA_1LA0LB.lean) (main at `b4d84c3`): reduction to runs of repeated words.
- Their family name: Bidirectional Multi-Bit Word-Stack Transducer. Their stated simulation reach: 10^10,286 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their step function `stepMacro`. The first 191 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Formal `HasWordRunReduction` proof for the 6-state, 2-symbol Busy Beaver holdout
> `1RB1LC_0RC0RB_1LD0LA_1LE---_1LF0LA_1LA0LB`.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
step_to_HL
    (q q' : Fin 6) (x w : Fin 2) (rs : List (Fin 2)) (l r : zB) (hm : target_tm q x = some (some q', Stmt.write w Dir.left)) : ((l {{q}}> ((x :: rs) +> r)) [target_tm]⊢^{1} (l <{{q'}} ((w :: rs) +> r)))
b_sweep1_right
    ∀ (m : ℕ) (L R : zB), (L {{1}}> ((ones1 ^ m) +> R)) [target_tm]⊢^{m} (((zeros1 ^ m) +> L) {{1}}> R)
b_sweep5_R5
    (k : ℕ) (L R : zB) : (([0] +> L) {{1}}> ((ones5 ^ k) +> R)) [target_tm]⊢^{5 * k} (([0] +> ldataOn (List.replicate k false) L) {{1}}> R)
b_push1_to_L
    ∀ (m : ℕ) (L R : zB), (L {{1}}> ([0] +> ((ones1 ^ m) +> R))) [target_tm]⊢^{3 * m} (((ones1 ^ m) +> L) {{1}}> ([0] +> R))
c_pop11_step
    (L R : zB) : (([11] +> L) <{{2}} R) [target_tm]⊢^{2} (L <{{2}} ([10] +> R))
c_pop11_to_R
    ∀ (k : ℕ) (L R : zB), (((twos1 ^ k) +> L) <{{2}} R) [target_tm]⊢^{2 * k} (L <{{2}} ((zo ^ k) +> R))
b_hit00_11
    (L R : zB) : (([11] +> L) {{1}}> ([00] +> R)) [target_tm]⊢^{5} (L <{{2}} ([1011] +> R))
b_hit00_11_default
    (L : zB) : (([11] +> L) {{1}}> ([0] +> default)) [target_tm]⊢^{5} (L <{{2}} ([1011] +> default))
c_pop_L1_to_FL
    (L R : zB) : ((ld1 +> L) <{{2}} ([1] +> R)) [target_tm]⊢^{3} (([01] +> L) <{{5}} ([1111] +> R))
fl_L01_to_CL
    (L R : zB) : (([01] +> L) <{{5}} ([1111] +> R)) [target_tm]⊢^{2} (L <{{2}} ([1] +> (ones5 +> R)))
c_pop_L1_step
    (L R : zB) : ((ld1 +> L) <{{2}} R) [target_tm]⊢^{5} (L <{{2}} (ones5 +> R))
c_pop_L1_rep
    ∀ (k : ℕ) (L R : zB), (ldataOn (List.replicate k true) L <{{2}} R) [target_tm]⊢^{5 * k} (L <{{2}} ((ones5 ^ k) +> R))
c_hit_L0
    (L R : zB) : ((ld0 +> L) <{{2}} ([1] +> R)) [target_tm]⊢^{10} (([0] +> (ld1 +> L)) {{1}}> R)
c_hit_default
    (R : zB) : (default <{{2}} ([1] +> R)) [target_tm]⊢^{10} (([0] +> (ld1 +> default)) {{1}}> R)
carry_ldata_clean
    ∀ (z : List Bool) (R : zB), ∃ n, 10 ≤ n ∧ (ldata z <{{2}} ([1] +> R)) [target_tm]⊢^{n} (([0] +> ldata (incB_grow z)) {{1}}> R)
b0_inc_R
    (L : zB) (w0 : Bool) (w_hi : List Bool) (hrem : 0 < remB w_hi) : ∃ n, 24 ≤ n ∧ (([0] +> L) {{1}}> ([01] +> rdata (w0 :: w_hi))) [target_tm]⊢^{n} (L <{{2}} ([101] +> rdata (w0 :: incB w_hi)))
conf_step_on
    (c : List Bool) (L : zB) (w0 : Bool) (w_hi : List Bool) (hc : 0 < remB c) (hw : 0 < remB w_hi) : ∃ n, 34 ≤ n ∧ (([0] +> ldataOn c L) {{1}}> ([01] +> rdata (w0 :: w_hi))) [target_tm]⊢^{n} (([0] +> ldataOn (incB c) L) {{1}}> ([01] +> rdata (w0 :: incB w_hi)))
conf_iter_on
    ∀ (m : ℕ) (c : List Bool) (L : zB) (w0 : Bool) (w_hi : List Bool), m ≤ remB c → m ≤ remB w_hi → ∃ n, 34 * m ≤ n ∧ (([0] +> ldataOn c L) {{1}}> ([01] +> rdata (w0 :: w_hi))) [target_tm]⊢^{n} (([0] +> ldataOn (addNatB m c) L) {{1}}> ([01] +> rdata (w0 :: addNatB m w_hi)))
conf_carry_on
    (k : ℕ) (L : zB) (w0 : Bool) (w_hi : List Bool) (hw : 0 < remB w_hi) : ∃ n, 24 + 5 * k ≤ n ∧ (([0] +> ldataOn (List.replicate k true) L) {{1}}> ([01] +> rdata (w0 :: w_hi))) [target_tm]⊢^{n} (L <{{2}} ((ones5 ^ k) +> ([101] +> rdata (w0 :: incB w_hi))))
conf_zeros_to_seam
    (k : ℕ) (L : zB) (w : List Bool) (hw : 1 ≤ w.length) (hrem : 2 ^ k ≤ remB w.tail) : ∃ n, 24 ≤ n ∧ (([0] +> ldataOn (List.replicate k false) L) {{1}}> ([01] +> rdata w)) [target_tm]⊢^{n} (L <{{2}} ((ones5 ^ k) +> ([101] +> rdata (wTailInc (2 ^ k) w))))
conf_one_zeros_to_seam
    (a : ℕ) (L : zB) (w : List Bool) (hw : 1 ≤ w.length) (hrem : 2 ^ (a + 1) - 1 ≤ remB w.tail) : ∃ n, 24 ≤ n ∧ (([0] +> (ld1 +> ldataOn (List.replicate a false) L)) {{1}}> ([01] +> rdata w)) [target_tm]⊢^{n} (L <{{2}} ((ones5 ^ (a + 1)) +> ([101] +> rdata (wTailInc (2 ^ (a + 1) - 1) w))))
b_sweep_odd_L
    (r : ℕ) (L : zB) (w : List Bool) : (L {{1}}> ([0] +> ((ones1 ^ (2 * r + 2)) +> ([01] +> rdata w)))) [target_tm]⊢^{8 * r + 11} (L <{{2}} ([101] +> rdata (List.replicate r false ++ true :: w)))
core_sweep_even
    (r : ℕ) (L : zB) (w : List Bool) : (([1] +> L) {{1}}> ([0] +> ((ones1 ^ (2 * r + 1)) +> ([01] +> rdata w)))) [target_tm]⊢^{8 * r + 8} (L <{{2}} ([101] +> rdata (List.replicate r false ++ true :: w)))
core_sweep_odd
    (r : ℕ) (L : zB) (w : List Bool) : (([1] +> L) {{1}}> ([0] +> ((ones1 ^ (2 * r + 2)) +> ([01] +> rdata w)))) [target_tm]⊢^{8 * r + 11} (([1] +> L) <{{2}} ([101] +> rdata (List.replicate r false ++ true :: w)))
p1_entry
    (L R : zB) : (([10] +> L) <{{2}} ([1] +> R)) [target_tm]⊢^{2} (([1] +> L) {{1}}> ([01] +> R))
p3_entry
    (L R : zB) : (([0010] +> L) <{{2}} ([1] +> R)) [target_tm]⊢^{4} (([1] +> L) {{1}}> ([0111] +> R))
p31_entry
    (L R : zB) : (([0011] +> L) <{{2}} ([1] +> R)) [target_tm]⊢^{4} (L <{{2}} ([10111] +> R))
c_pop10_step
    (L R : zB) : (([10] +> L) <{{2}} ([101] +> R)) [target_tm]⊢^{10} (L <{{2}} ([10111] +> R))
p4_step
    (k : ℕ) (L R : zB) : (([00010000] +> L) <{{2}} ((ones5 ^ k) +> ([101] +> R))) [target_tm]⊢^{5 * k + 18} (([0] +> ldataOn (List.replicate (k + 1) false) ([001] +> L)) {{1}}> ([01] +> R))
p13_entry_step
    (pad k : ℕ) (hpad : pad = 0 ∨ pad = 1) (L : zB) (w : List Bool) : ∃ n, 2 ≤ n ∧ ((seamPrefix pad +> ([0] +> L)) <{{2}} ((ones5 ^ k) +> ([101] +> rdata w))) [target_tm]⊢^{n} (([1] +> L) {{1}}> ([0] +> ((ones1 ^ (5 * k + 2 * pad + 1)) +> ([01] +> rdata w))))
b0_overflow_w1
    (N : ℕ) (L : zB) : (([0] +> L) {{1}}> ([01] +> rdata (List.replicate N true))) [target_tm]⊢^{8 * N + 11} (([0] +> L) <{{2}} ([101] +> rdata (List.replicate N false)))
b0_overflow_w0
    (M : ℕ) (L : zB) : (([0] +> L) {{1}}> ([01] +> rdata (false :: List.replicate M true))) [target_tm]⊢^{8 * (M + 1) + 19} (([1] +> L) <{{2}} ([101] +> rdata (List.replicate (M + 1) false)))
w1_edge_entry
    (k : ℕ) (R : zB) : (([00011] +> default) <{{2}} ((ones5 ^ k) +> ([101] +> R))) [target_tm]⊢^{5} (default {{1}}> ([0] +> ((ones1 ^ (5 * k + 4)) +> ([01] +> R))))
w0_edge_odd_finish
    (w : List Bool) : (([101] +> default) <{{2}} ([101] +> rdata w)) [target_tm]⊢^{30} (([0] +> ldata [true]) {{1}}> ([01] +> rdata (true :: true :: w)))
word_run_step_sound
    (s s' : Sys) (hv : ValidState s) (hstep : stepMacro s = some s') : ValidState s' ∧ ∃ n, StrictFrameProgress specL specR s s' n ∧ ((evalCfg s) [target_tm]⊢^{n} evalCfg s')
stepMacro_none_halts
    (s : Sys) (hv : ValidState s) (hsm : stepMacro s = none) : ∃ (n_h : ℕ) (cfg_h : Cfg (Fin 2) (Fin 6)), 1 ≤ n_h ∧ n_h ≤ 32 ∧ ((evalCfg s) [target_tm]⊢^{n_h} cfg_h) ∧ (step target_tm cfg_h).isNone
```

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_v3.v, line 3141](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v3.v#L3141): proved to halt together with `1LB1RC_0LC0LB_1RD0RA_1RE---_1RF1LA_1RA0RB`

## Wiki and community tracker

- Tracker class: Shift-overflow counter.
- Newer tracker: A counter overflow moves a digit from the left counter to the right.
- Tracker: simulated to: 1e289 steps

## Used here

- DeepMind's word-run map ran here for 600,000 macro steps (5 December), no halt.
- DeepMind's map ran here for 49,151 macro steps (10 seconds, 25 December 2026), no halt (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^17,730 steps (trusted).
