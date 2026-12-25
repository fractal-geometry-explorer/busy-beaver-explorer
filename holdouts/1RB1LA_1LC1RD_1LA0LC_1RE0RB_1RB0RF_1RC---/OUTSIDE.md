# What others know about 1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_1RC---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_1RCHHH.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_1RCHHH.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^706,745 steps (7 December snapshot, method not stated).
- **Program:** [`tools/outside/counters/needle3.py`](../../tools/outside/counters/needle3.py), written by hand from the rules inside their proof. Every rule was compared with direct runs from random states (`tools/outside/counters/run.py check`).

### Their description

> ## Exact Halting Trajectory on the Overflow Boundary (`mode2_overflow_halts`)

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_inv_mode0
    ∃ c, ((init []) [target_tm]⊢⁺ c) ∧ Inv c
init_reaches_segmented_system
    ∃ s₀, ValidSeg s₀ ∧ ((init []) [target_tm]⊢⁺ evalCfg s₀)
z03
    {tm : Machine zG_ zL_} {c_1 c_2 c_3 : Cfg zG_ zL_} (h₁ : c_1 [tm]⊢* c_2) (h₂ : c_2 [tm]⊢⁺ c_3) : c_1 [tm]⊢⁺ c_3
z04
    {tm : Machine zG_ zL_} {c_1 c_2 c_3 : Cfg zG_ zL_} (h₁ : c_1 [tm]⊢ c_2) (h₂ : c_2 [tm]⊢* c_3) : c_1 [tm]⊢⁺ c_3
d_scan_true
    (k : Nat) (L r : zB) : (L {{|Q_B|}}> rdataOn (List.replicate k true) r) [target_tm]⊢* ((ones3 ^ k +> L) {{|Q_B|}}> r)
e_sweep3
    (k : Nat) (L R : zB) : ((ones3 ^ k +> L) <{{|Q_C|}} R) [target_tm]⊢* (L <{{|Q_C|}} (rd0 ^ k +> R))
c_sweep3
    (k : Nat) (L R : zB) : ((ones3 ^ k +> L) <{{|Q_A|}} R) [target_tm]⊢* (L <{{|Q_A|}} (ones3 ^ k +> R))
de_scan_true
    (k : Nat) (L r : zB) : (([0] +> L) {{|Q_B|}}> rdataOn (List.replicate k true) ([0] +> r)) [target_tm]⊢⁺ (L <{{|Q_A|}} ([1] +> rdataOn (List.replicate k false) ([1] +> r)))
de_scan_on
    (z : List Bool) (hz : 0 < rem z) (L r : zB) : (([0] +> L) {{|Q_B|}}> rdataOn z r) [target_tm]⊢⁺ (L <{{|Q_A|}} ([1] +> rdataOn (incB z) r))
push_false_step
    (w : List Bool) (s : zB) : (Conf w ([11] +> s)) [target_tm]⊢⁺ (Conf (false :: w) s)
push_ones3_pair
    (m : Nat) (u : List Bool) (s : zB) : (Conf u (ones3 ^ (2 * m) +> s)) [target_tm]⊢* (Conf (List.replicate (3 * m) false ++ u) s)
cInc
    (w : List Bool) (s : zB) (hw : 0 < rem w) : (data w <{{|Q_A|}} ([1] +> s)) [target_tm]⊢⁺ (Conf (incB w) s)
cReset
    (L : Nat) (s : zB) : (data (List.replicate L true) <{{|Q_A|}} ([1] +> s)) [target_tm]⊢⁺ (Conf (List.replicate L false) ([1] +> s))
step_inc_on
    (w z : List Bool) (r : zB) (hw : 0 < rem w) (hz : 0 < rem z) : (Conf w (rdataOn z r)) [target_tm]⊢⁺ (Conf (incB w) (rdataOn (incB z) r))
steps_inc_on
    (n : Nat) (w z : List Bool) (r : zB) (hw : n ≤ rem w) (hz : n ≤ rem z) : (Conf w (rdataOn z r)) [target_tm]⊢* (Conf (iterInc n w) (rdataOn (iterInc n z) r))
step_inc_true
    (w : List Bool) (k : Nat) (r : zB) (hw : 0 < rem w) : (Conf w (rdataOn (List.replicate k true) ([0] +> r))) [target_tm]⊢⁺ (Conf (incB w) (rdataOn (List.replicate k false) ([1] +> r)))
LOverflow_default
    (L : Nat) (z_1 : List Bool) (hz : 0 < rem z_1) : (Conf (List.replicate L true) (rdata z_1)) [target_tm]⊢⁺ (Conf (List.replicate L false) ([1] +> rdata (incB z_1)))
R101_on_core
    (k : Nat) (u z : List Bool) (hz : 0 < rem z) (r : zB) : (Conf u (rdataOn (List.replicate k true) ([10100] +> rdataOn z r))) [target_tm]⊢⁺ (Conf (true :: u) (ones3 ^ (k + 1) +> rdataOn (incB z) r))
mode2_count
    (k : Nat) (w : List Bool) (r : zB) (hw : 2 ^ (k + 1) - 1 ≤ rem w) : (Conf w (rdataOn (List.replicate k false) ([0] +> r))) [target_tm]⊢* (Conf (iterInc (2 ^ (k + 1) - 1) w) (rdataOn (List.replicate k true) ([1] +> r)))
default_count
    (k0 : Nat) (w : List Bool) (r : zB) (hw : 2 ^ (k0 + 2) - 2 ≤ rem w) : (Conf w (rdataOn (true :: List.replicate k0 false) ([0] +> r))) [target_tm]⊢* (Conf (iterInc (2 ^ (k0 + 2) - 2) w) (rdataOn (List.replicate (k0 + 1) true) ([1] +> r)))
step_B_11
    (L R : zB) : (L {{|Q_B|}}> ([1100] +> R)) [target_tm]⊢⁺ (([0] +> ([1] +> L)) {{|Q_B|}}> ([00] +> R))
odd_ones3_QB_to_pad1
    (p : Nat) (u : List Bool) (r : zB) : ((ones3 ^ (2 * p + 1) +> ([0] +> data u)) {{|Q_B|}}> ([1100] +> r)) [target_tm]⊢⁺ (Conf (List.replicate (3 * p + 2) false ++ (true :: u)) ([0] +> r))
step_default_to_mode0
    (w_new : List Bool) (h_len2 : w_new.length ≥ 2) (h_rem3 : rem w_new ≥ 3) : ∃ c', ((Conf w_new default) [target_tm]⊢⁺ c') ∧ Inv c'
ones3_1100_step
    (K : Nat) (w_2 s : List Bool) (h_len : w_2.length ≥ s.length + 1) (h_rem : rem w_2 ≥ 2 ^ s.length - 1) (h_cap : K ≥ 1 ∨ (w_2.length ≥ 2 ∧ rem w_2 ≥ 1)) : ∃ c', (((ones3 ^ K +> ([0] +> data w_2)) {{|Q_B|}}> ([1100] +> rdata s)) [target_tm]⊢⁺ c') ∧ Inv c'
step_one_rdata_true
    (w0 s' : List Bool) (h_len : w0.length ≥ s'.length) (h_len1 : w0.length ≥ 1) (h_rem : 2 * rem w0 + 1 ≥ 2 ^ s'.length) (h_rem1 : rem w0 ≥ 1) : ∃ c', ((Conf w0 ([1] +> rdata (true :: s'))) [target_tm]⊢⁺ c') ∧ Inv c'
step_one_rdata_false
    (k0 : Nat) (w0 s' : List Bool) (h_len : w0.length ≥ s'.length + 1) (h_rem : rem w0 ≥ (2 ^ (k0 + 2) - 2) + (2 ^ s'.length - 1)) : ∃ c', ((Conf w0 ([1] +> rdata (false :: List.replicate k0 false ++ (true :: s')))) [target_tm]⊢⁺ c') ∧ Inv c'
mode1_step
    (w z : List Bool) (hz : true ∈ z) (h_len : w.length ≥ z.length + 1) (h_rem : rem w ≥ 2 ^ z.length) : ∃ c', ((Conf w ([0] +> rdata z)) [target_tm]⊢⁺ c') ∧ Inv c'
mode2_step
    (w z : List Bool) (hz : true ∈ z) (h_len : w.length ≥ z.length + 1) (h_rem : rem w ≥ 2 ^ z.length) : ∃ c', ((Conf w ([00] +> rdata z)) [target_tm]⊢⁺ c') ∧ Inv c'
qb_1011_halts
    (L R : zB) : ∃ cfg, ((L {{|Q_B|}}> ([1011] +> R)) [target_tm]⊢⁺ cfg) ∧ (step target_tm cfg).isNone
mode2_overflow_halts
    (m : Nat) : ∃ cfg, ((Conf (List.replicate (m + 1) false) ([1] +> rdata (List.replicate (m + 1) false ++ [true]))) [target_tm]⊢⁺ cfg) ∧ (step target_tm cfg).isNone
mode0_cryptid_step
    (w z : List Bool) (hz : true ∈ z) (h_len : w.length ≥ z.length + 1) (h_rem : rem w ≥ 2 ^ z.length) : ∃ c', ((Conf w (rdata z)) [target_tm]⊢⁺ c') ∧ (Inv c' ∨ (step target_tm c').isNone)
segmented_step_sound
    (s : SegState) (h : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
inv_cryptid_closed
    (c : Cfg (Fin 2) (Fin 6)) (h : Inv c) : ∃ c', (c [target_tm]⊢⁺ c') ∧ (Inv c' ∨ (step target_tm c').isNone)
segmented_system_closed
    (s : SegState) (h : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
```

### Tapes they prove halting

- No tape obtained from: `qb_1011_halts`, `mode2_overflow_halts`. Read them in their file.
- Against our open condition "The two binary counters reach a corner": no tape obtained. No tape could be sampled. By their text the statements say that the two overflow cases halt, which is the corner of our theorem.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_SOC23PairsShort.v, line 8](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_SOC23PairsShort.v#L8): `raw_LInc:  forall l r n, l <* ld0 <* ld1^^n <|[b] r -[b]=> l <* ld1 <* ld0^^n <* [0;1] {{B}}> r`
- [verify/Eqv_v2.v, line 12500](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_v2.v#L12500): proved to halt together with `1RB0RF_1LC1RE_1LD0LC_1RB1LD_1RA0RB_1RC---`

## Wiki and community tracker

- Tracker class: Shift-overflow counter.
- Newer tracker: Neighbour of a proved counter. A halt needs a number to equal an exact power of 2, decided by a queue the machine writes itself.
- Tracker: simulated to: 1e195 steps

## Used here

- DeepMind's map ran here for 582,800 macro steps (400 seconds, 25 December 2026), no halt. That is more than 10^7,924,112 machine steps (`tools/outside/counters/runs.json`).
- No runnable outside map, so no simulation here uses one.
- Deepest run in our ledger: 10^7,924,112 steps (trusted).
