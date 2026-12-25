# What others know about 1RB1LD_1RC0RB_1LA1RC_1LE0LA_1LF---_1LC---

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1LD_1RC0RB_1LA1RC_1LE0LA_1LFHHH_1LCHHH.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB1LD_1RC0RB_1LA1RC_1LE0LA_1LFHHH_1LCHHH.lean) (main at `b4d84c3`): reduction to a list of tape segments.
- Their family name: Segmented Multi-Region Half-Tape. Their stated simulation reach: 10^1,125,544 steps (7 December snapshot, method not stated).
- **Program:** [`tools/outside/counters/needle5.py`](../../tools/outside/counters/needle5.py), written by hand from the rules inside their proof. Every rule was compared with direct runs from random states (`tools/outside/counters/run.py check`).

### Their description

> ## Part 4: Parametric Halting on the `k ≡ 3 (mod 4)` Pure Power-of-2 Branch & Unconditional Cryptid-Style Closure of `Inv`

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above.

```text
init_to_step_stem
    ((init []) : Cfg (Fin 2) (Fin 6)) [target_tm]⊢⁺ (Conf [false, false, true, true, false] (rdata (List.replicate 5 false)))
init_inv_mode2
    ∃ c, ((init []) [target_tm]⊢⁺ c) ∧ Inv c
init_reaches_segmented_system
    ∃ s₀, ValidSeg s₀ ∧ ((init []) [target_tm]⊢⁺ evalCfg s₀)
z03
    {tm : Machine zG_ zL_} {c_1 c_2 c_3 : Cfg zG_ zL_} (h₁ : c_1 [tm]⊢* c_2) (h₂ : c_2 [tm]⊢⁺ c_3) : c_1 [tm]⊢⁺ c_3
z04
    {tm : Machine zG_ zL_} {c_1 c_2 c_3 : Cfg zG_ zL_} (h₁ : c_1 [tm]⊢ c_2) (h₂ : c_2 [tm]⊢* c_3) : c_1 [tm]⊢⁺ c_3
d_scan_true
    (k : Nat) (L r : zB) : (L {{|Q_A|}}> rdataOn (List.replicate k true) r) [target_tm]⊢* ((ones5 ^ k +> L) {{|Q_A|}}> r)
e_sweep5
    (k : Nat) (L R : zB) : ((ones5 ^ k +> L) <{{|Q_B|}} R) [target_tm]⊢* (L <{{|Q_B|}} (rd0 ^ k +> R))
c_sweep5
    (k : Nat) (L R : zB) : ((ones5 ^ k +> L) <{{|Q_C|}} R) [target_tm]⊢* (L <{{|Q_C|}} (ones5 ^ k +> R))
de_scan_true
    (k : Nat) (L r : zB) : (([0] +> L) {{|Q_A|}}> rdataOn (List.replicate k true) ([0] +> r)) [target_tm]⊢⁺ (L <{{|Q_C|}} ([1] +> rdataOn (List.replicate k false) ([1] +> r)))
de_scan_on
    (z : List Bool) (hz : 0 < rem z) (L r : zB) : (([0] +> L) {{|Q_A|}}> rdataOn z r) [target_tm]⊢⁺ (L <{{|Q_C|}} ([1] +> rdataOn (incB z) r))
push_false_step
    (w : List Bool) (s : zB) : (Conf w ([11] +> s)) [target_tm]⊢⁺ (Conf (false :: w) s)
push_ones5_pair
    (m : Nat) (u : List Bool) (s : zB) : (Conf u (ones5 ^ (2 * m) +> s)) [target_tm]⊢* (Conf (List.replicate (5 * m) false ++ u) s)
cInc
    (w : List Bool) (s : zB) (hw : 0 < rem w) : (data w <{{|Q_C|}} ([1] +> s)) [target_tm]⊢⁺ (Conf (incB w) s)
cReset
    (L : Nat) (s : zB) : (data (List.replicate L true) <{{|Q_C|}} ([1] +> s)) [target_tm]⊢⁺ (Conf (List.replicate L false) ([1] +> s))
step_inc_on
    (w z : List Bool) (r : zB) (hw : 0 < rem w) (hz : 0 < rem z) : (Conf w (rdataOn z r)) [target_tm]⊢⁺ (Conf (incB w) (rdataOn (incB z) r))
steps_inc_on
    (n : Nat) (w z : List Bool) (r : zB) (hw : n ≤ rem w) (hz : n ≤ rem z) : (Conf w (rdataOn z r)) [target_tm]⊢* (Conf (iterInc n w) (rdataOn (iterInc n z) r))
step_inc_true
    (w : List Bool) (k : Nat) (r : zB) (hw : 0 < rem w) : (Conf w (rdataOn (List.replicate k true) ([0] +> r))) [target_tm]⊢⁺ (Conf (incB w) (rdataOn (List.replicate k false) ([1] +> r)))
LOverflow
    (L : Nat) (z_tail : List Bool) : (Conf (List.replicate L true) (rdata (false :: z_tail))) [target_tm]⊢⁺ (Conf (List.replicate (L + 1) false) ([0000] +> rdata z_tail))
LOverflow_default
    (L : Nat) (z_1 : List Bool) (hz : 0 < rem z_1) : (Conf (List.replicate L true) (rdata z_1)) [target_tm]⊢⁺ (Conf (List.replicate L false) ([1] +> rdata (incB z_1)))
R10001_core
    (k : Nat) (u : List Bool) (r : zB) : (Conf u (rdataOn (List.replicate k true) ([10001] +> r))) [target_tm]⊢⁺ (Conf (true :: u) (ones5 ^ k +> ([111] +> r)))
mode2_count
    (k : Nat) (w : List Bool) (r : zB) (hw : 2 ^ (k + 1) - 1 ≤ rem w) : (Conf w (rdataOn (List.replicate k false) ([0] +> r))) [target_tm]⊢* (Conf (iterInc (2 ^ (k + 1) - 1) w) (rdataOn (List.replicate k true) ([1] +> r)))
default_count
    (k0 : Nat) (w : List Bool) (r : zB) (hw : 2 ^ (k0 + 2) - 2 ≤ rem w) : (Conf w (rdataOn (true :: List.replicate k0 false) ([0] +> r))) [target_tm]⊢* (Conf (iterInc (2 ^ (k0 + 2) - 2) w) (rdataOn (List.replicate (k0 + 1) true) ([1] +> r)))
mode1_step
    (w z : List Bool) (hw_head : ∃ w_tail, w = false :: w_tail) (hz_head : ∃ z_tail, z = true :: z_tail) (h_len : w.length ≥ z.length + 1) (h_rem : rem w ≥ 2 ^ z.length) : ∃ c', ((Conf w (rdata z)) [target_tm]⊢⁺ c') /\ Inv c'
mode2_step_even
    (w s : List Bool) (m : Nat) (h_len : w.length ≥ (List.replicate (m + m) false ++ (true :: s)).length + 1) (h_rem : rem w ≥ 2 ^ (List.replicate (m + m) false ++ (true :: s)).length) : ∃ c', ((Conf w ([0000] +> rdata (List.replicate (m + m) false ++ (true :: s)))) [target_tm]⊢⁺ c') /\ Inv c'
mode2_step_odd_mem
    (w s : List Bool) (m : Nat) (hs_mem : true ∈ s) (h_len : w.length ≥ (List.replicate (2 * m + 1) false ++ (true :: s)).length + 1) (h_rem : rem w ≥ 2 ^ (List.replicate (2 * m + 1) false ++ (true :: s)).length) : ∃ c', ((Conf w ([0000] +> rdata (List.replicate (2 * m + 1) false ++ (true :: s)))) [target_tm]⊢⁺ c') /\ Inv c'
step_A_11
    (L R : zB) : (L {{|Q_A|}}> ([1] +> ([1] +> R))) [target_tm]⊢⁺ (([0] +> ([1] +> L)) {{|Q_A|}}> R)
mode2_step_odd_nil_even_m
    (w s : List Bool) (j : Nat) (hs_not_mem : true ∉ s) (h_len : w.length ≥ (List.replicate (2 * (2 * j) + 1) false ++ (true :: s)).length + 1) (h_rem : rem w ≥ 2 ^ (List.replicate (2 * (2 * j) + 1) false ++ (true :: s)).length) : ∃ c', ((Conf w ([0000] +> rdata (List.replicate (2 * (2 * j) + 1) false ++ (true :: s)))) [target_tm]⊢⁺ c') ∧ Inv c'
step430_to_step581
    (Conf (List.replicate 5 false) ([1] +> rdata [false, false, true, false, true])) [target_tm]⊢⁺ (Conf [true, true, true, true, true, false, false, true, true, false, false] ([0000] +> rdata [false, true]))
qa_1001_halts
    (L R : zB) : ∃ cfg, ((L {{|Q_A|}}> ([1] +> ([001] +> R))) [target_tm]⊢⁺ cfg) ∧ (step target_tm cfg).isNone
pad3_rdata_halts
    (w z : List Bool) (hz_mem : true ∈ z) (h_rem : rem w ≥ 2 ^ z.length - 1) : ∃ cfg, ((Conf w ([000] +> rdata z)) [target_tm]⊢⁺ cfg) ∧ (step target_tm cfg).isNone
odd_ones5_QA_to_pad3
    (p : Nat) (u : List Bool) (r : zB) : ((ones5 ^ (2 * p + 1) +> ([0] +> data u)) {{|Q_A|}}> ([1] +> ([1] +> ([0000] +> r)))) [target_tm]⊢⁺ (Conf (List.replicate (5 * p + 3) false ++ (true :: u)) ([000] +> r))
mode2_step_odd_nil_odd_m_halts
    (w s : List Bool) (j : Nat) (hs_not_mem : true ∉ s) (h_len : w.length ≥ (List.replicate (2 * (2 * j + 1) + 1) false ++ (true :: s)).length + 1) (h_rem : rem w ≥ 2 ^ (List.replicate (2 * (2 * j + 1) + 1) false ++ (true :: s)).length) : ∃ cfg, ((Conf w ([0000] +> rdata (List.replicate (2 * (2 * j + 1) + 1) false ++ (true :: s)))) [target_tm]⊢⁺ cfg) ∧ (step target_tm cfg).isNone
mode2_cryptid_step
    (w z : List Bool) (hz : true ∈ z) (h_len : w.length ≥ z.length + 1) (h_rem : rem w ≥ 2 ^ z.length) : ∃ c', ((Conf w ([0000] +> rdata z)) [target_tm]⊢⁺ c') ∧ (Inv c' ∨ (step target_tm c').isNone)
segmented_step_sound
    (s : SegState) (h : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
inv_cryptid_closed
    (c : Cfg (Fin 2) (Fin 6)) (h : Inv c) : ∃ c', (c [target_tm]⊢⁺ c') ∧ (Inv c' ∨ (step target_tm c').isNone)
segmented_system_closed
    (s : SegState) (h : ValidSeg s) : ∃ cfg', ((evalCfg s) [target_tm]⊢⁺ cfg') ∧ ((∃ s', ValidSeg s' ∧ cfg' = evalCfg s') ∨ (step target_tm cfg').isNone)
```

### Tapes they prove halting

- No tape obtained from: `qa_1001_halts`, `pad3_rdata_halts`, `mode2_step_odd_nil_odd_m_halts`. Read them in their file.
- Against our open condition "The up/down counters' rebuild walk always stops below the top": end of a case we reduce to. For the second machine the shape is the last 3 steps before the halt; the other one was not decoded. Our proof has one direction: no halt unless the orbit reaches the named case. The shape is the tape at the end of such a case. That it halts was never in doubt; what is open is whether the orbit gets there.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## busycoq (github.com/ccz181078/busycoq, BB6 at `2e09779`)

- [verify/Eqv_WordPairs.v, line 1279](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_WordPairs.v#L1279): `init:  c0 -[machine b]->* to_config (model b) (cfgL 1 1 1)`
- [verify/Eqv_WordPairs.v, line 1309](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_WordPairs.v#L1309): `init:  c0 -[tm]->* to_config model (cfgL 1 1 1)`
- [verify/Eqv_WordPairs.v, line 1337](https://github.com/ccz181078/busycoq/blob/2e09779/verify/Eqv_WordPairs.v#L1337): `init:  c0 -[tm]->* to_config model (cfgL 1 1 1)`

## Wiki and community tracker

- Tracker class: Shift-overflow counter.
- Tracker note: One of 3 holdouts with 2 undefined transitions
- Newer tracker: Others have worked on it or discussed it. Open PR 40, by amcknight, reduces it to a small integer map.
- Tracker: simulated to: 1e183 steps

## Used here

- DeepMind's map ran here for 1,654,400 macro steps (400 seconds, 25 December 2026), no halt. That is more than 10^1,725,922 machine steps (`tools/outside/counters/runs.json`).
- Deepest run in our ledger: 10^2,368 steps (trusted).
- Our own model ran deeper, a run that the ledger does not count: 10^257,000,000 steps without a halt (`README.md`, computed; `tools/outside/our_depths.json`).
