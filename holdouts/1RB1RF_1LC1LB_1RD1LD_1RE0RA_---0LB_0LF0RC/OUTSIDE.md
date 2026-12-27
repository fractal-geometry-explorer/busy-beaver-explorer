# What others know about 1RB1RF_1LC1LB_1RD1LD_1RE0RA_---0LB_0LF0RC

Collected by `tools/outside/folders.py` on 25 December 2026. These are other people's results, quoted; they are checked here only where the text says so. Our own results are in `README.md` and `status.json`.

## DeepMind (google-deepmind/cryptids, Lean 4, Apache 2.0)

- [M_1RB1RF_1LC1LB_1RD1LD_1RE0RA_HHH0LB_0LF0RC.lean](https://github.com/google-deepmind/cryptids/blob/b4d84c3/BusyBeaver/BB6/Accelerations/FixedArityReduction/M_1RB1RF_1LC1LB_1RD1LD_1RE0RA_HHH0LB_0LF0RC.lean) (main at `b4d84c3`): reduction to a map on a fixed list of numbers.
- Their family name: Hydra / Antihydra. Their stated simulation reach: 10^5,165 steps (7 December snapshot, method not stated).
- **Runnable copy:** [`outside/dm_map.lean`](outside/dm_map.lean), their map `next`. The first 117 tapes it gives were found, in order, in this machine's own run from blank tape.

### Their description

> Formal `IsClosedPatternSet`, `HasFixedArityReduction`, and `IsCryptid` proofs for the 6-state,
> 2-symbol Busy Beaver holdout `1RB1RF_1LC1LB_1RD1LD_1RE0RA_---0LB_0LF0RC`.

### Their proved rules

Lean statements, shortened (`[011]` is a word on the tape, `⊢⁺` means "reaches in one or more steps", `⊢*` "in any number of steps"); the names are the theorems in the file above. 25 longer or further statements are only in the file.

```text
init_reaches_start
    ReachesStar target_tm (init []) (encode start)
init_reaches_pat0
    ReachesStar target_tm (init []) (encode (.c0 [] [.w110 0, .w1110 0, .b0, .w1110 0, .b1 0]))
reachesIn_cast_flip
    {M : Machine Γ Λ} {m n : ℕ} {c₁ c₂ : Cfg Γ Λ} (e : m = n) (h : ReachesIn M m c₁ c₂) : ReachesIn M n c₁ c₂
entry_steps
    ReachesIn target_tm 3 (init []) (encode start)
step_c0_halt
    (L R : tape) : ReachesStar target_tm ⟨some 2, ⟨0, L, ListBlank.cons 0 (ListBlank.cons 0 R)⟩⟩ ⟨some 4, ⟨0, ListBlank.cons 1 (ListBlank.cons 1 L), R⟩⟩
step_c0_01
    (L R : tape) : ReachesIn target_tm 1 ⟨some 2, ⟨0, L, ListBlank.cons 0 (ListBlank.cons 1 R)⟩⟩ ⟨some 3, ⟨0, ListBlank.cons 1 L, ListBlank.cons 1 R⟩⟩
step_c0_100
    (L R : tape) : ReachesIn target_tm 5 ⟨some 2, ⟨0, L, ListBlank.cons 1 (ListBlank.cons 0 (ListBlank.cons 0 R))⟩⟩ ⟨some 3, ⟨0, ListBlank.cons 1 L, ListBlank.cons 1 (ListBlank.cons 1 R)⟩⟩
step_c0_101_0
    (L R : tape) : ReachesIn target_tm 7 ⟨some 2, ⟨0, ListBlank.cons 0 L, ListBlank.cons 1 (ListBlank.cons 0 (ListBlank.cons 1 R))⟩⟩ ⟨some 3, ⟨0, L, ListBlank.cons 1 (encodeRep [1] 3 R)⟩⟩
step_c0_101_1
    (L R : tape) : ReachesIn target_tm 11 ⟨some 2, ⟨0, ListBlank.cons 1 L, ListBlank.cons 1 (ListBlank.cons 0 (ListBlank.cons 1 R))⟩⟩ ⟨some 3, ⟨0, ListBlank.cons 1 (ListBlank.cons 0 L), ListBlank.cons 1 (ListBlank.cons 1 R)⟩⟩
step_c0_110
    (L R : tape) : ReachesIn target_tm 5 ⟨some 2, ⟨0, L, encodePrepend [110] R⟩⟩ ⟨some 2, ⟨0, encodePrepend [001] L, R⟩⟩
step_c0_1110
    (L R : tape) : ReachesIn target_tm 4 ⟨some 2, ⟨0, L, encodePrepend [1110] R⟩⟩ ⟨some 2, ⟨0, encodeRep [01] 2 L, R⟩⟩
step_c0_1111
    (L R : tape) : ReachesIn target_tm 5 ⟨some 2, ⟨0, L, ListBlank.cons 1 (ListBlank.cons 1 (ListBlank.cons 1 (ListBlank.cons 1 R)))⟩⟩ ⟨some 3, ⟨0, ListBlank.cons 1 (ListBlank.cons 0 (ListBlank.cons 1 L)), ListBlank.cons 1 R⟩⟩
step_d0_00
    (L R : tape) : ReachesIn target_tm 4 ⟨some 3, ⟨0, ListBlank.cons 0 (ListBlank.cons 0 L), ListBlank.cons 1 R⟩⟩ ⟨some 2, ⟨0, L, encodePrepend [110] R⟩⟩
step_d0_010
    (L R : tape) : ReachesIn target_tm 5 ⟨some 3, ⟨0, ListBlank.cons 0 (ListBlank.cons 1 (ListBlank.cons 0 L)), ListBlank.cons 1 R⟩⟩ ⟨some 3, ⟨0, L, ListBlank.cons 1 (encodePrepend [110] R)⟩⟩
step_d0_011
    (L R : tape) : ReachesIn target_tm 9 ⟨some 3, ⟨0, ListBlank.cons 0 (ListBlank.cons 1 (ListBlank.cons 1 L)), ListBlank.cons 1 R⟩⟩ ⟨some 3, ⟨0, ListBlank.cons 1 (ListBlank.cons 0 L), ListBlank.cons 1 (ListBlank.cons 0 R)⟩⟩
step_d0_100
    (L R : tape) : ReachesIn target_tm 5 ⟨some 3, ⟨0, ListBlank.cons 1 (ListBlank.cons 0 (ListBlank.cons 0 L)), ListBlank.cons 1 R⟩⟩ ⟨some 2, ⟨0, L, encodePrepend [1110] R⟩⟩
step_d0_1010
    (L R : tape) : ReachesIn target_tm 6 ⟨some 3, ⟨0, ListBlank.cons 1 (ListBlank.cons 0 (ListBlank.cons 1 (ListBlank.cons 0 L))), ListBlank.cons 1 R⟩⟩ ⟨some 3, ⟨0, L, ListBlank.cons 1 (encodePrepend [1110] R)⟩⟩
step_d0_1011
    (L R : tape) : ReachesIn target_tm 10 ⟨some 3, ⟨0, ListBlank.cons 1 (ListBlank.cons 0 (ListBlank.cons 1 (ListBlank.cons 1 L))), ListBlank.cons 1 R⟩⟩ ⟨some 3, ⟨0, ListBlank.cons 1 (ListBlank.cons 0 L), ListBlank.cons 1 (ListBlank.cons 1 (ListBlank.cons 0 R))⟩⟩
step_d0_11
    (L R : tape) : ReachesIn target_tm 3 ⟨some 3, ⟨0, ListBlank.cons 1 (ListBlank.cons 1 L), ListBlank.cons 1 R⟩⟩ ⟨some 1, ⟨1, ListBlank.cons 1 L, ListBlank.cons 1 (ListBlank.cons 0 R)⟩⟩
step_b1_1
    (L R : tape) : ReachesIn target_tm 1 ⟨some 1, ⟨1, ListBlank.cons 1 L, R⟩⟩ ⟨some 1, ⟨1, L, ListBlank.cons 1 R⟩⟩
step_b1_00
    (L R : tape) : ReachesIn target_tm 2 ⟨some 1, ⟨1, ListBlank.cons 0 (ListBlank.cons 0 L), R⟩⟩ ⟨some 2, ⟨0, L, ListBlank.cons 1 (ListBlank.cons 1 R)⟩⟩
step_b1_010
    (L R : tape) : ReachesIn target_tm 3 ⟨some 1, ⟨1, ListBlank.cons 0 (ListBlank.cons 1 (ListBlank.cons 0 L)), R⟩⟩ ⟨some 3, ⟨0, L, ListBlank.cons 1 (ListBlank.cons 1 (ListBlank.cons 1 R))⟩⟩
step_b1_011
    (L R : tape) : ReachesIn target_tm 7 ⟨some 1, ⟨1, ListBlank.cons 0 (ListBlank.cons 1 (ListBlank.cons 1 L)), R⟩⟩ ⟨some 3, ⟨0, ListBlank.cons 1 (ListBlank.cons 0 L), ListBlank.cons 1 R⟩⟩
step_loopI_exit_21
    (L R : tape) : ReachesIn target_tm 21 ⟨some 2, ⟨0, ListBlank.cons 1 L, encodePrepend [1110101] R⟩⟩ ⟨some 3, ⟨0, ListBlank.cons 1 (ListBlank.cons 0 L), ListBlank.cons 1 (ListBlank.cons 1 (ListBlank.cons 0 (encodeRep [1] 3 R)))⟩⟩
step_pre_loopII_27
    (L R : tape) : ReachesIn target_tm 27 ⟨some 3, ⟨0, encodePrepend [1000100] L, ListBlank.cons 1 (encodePrepend [101] R)⟩⟩ ⟨some 2, ⟨0, L, encodeRep [1110] 2 (encodeRep [1] 3 R)⟩⟩
step_climb_w001_35
    (L R : tape) : ReachesIn target_tm 35 ⟨some 3, ⟨0, encodePrepend [11001001] L, ListBlank.cons 1 R⟩⟩ ⟨some 3, ⟨0, ListBlank.cons 1 (encodeRep [01] 3 L), ListBlank.cons 1 (ListBlank.cons 1 R)⟩⟩
step_climb_d0_11_7
    (L R : tape) : ReachesIn target_tm 7 ⟨some 3, ⟨0, encodePrepend [11010] L, ListBlank.cons 1 R⟩⟩ ⟨some 3, ⟨0, L, ListBlank.cons 1 (encodePrepend [11110] R)⟩⟩
step_bridge_even_1
    (R : tape) : ReachesIn target_tm 60 ⟨some 2, ⟨0, ListBlank.cons 1 default, encodePrepend [111011101111101] R⟩⟩ ⟨some 1, ⟨0, default, encodePrepend [1011101111101110101] R⟩⟩
step_bridge_even_2
    (R : tape) : ReachesIn target_tm 60 ⟨some 1, ⟨0, default, encodePrepend [1011101111101110101] R⟩⟩ ⟨some 2, ⟨1, encodePrepend [01010101001001] default, encodePrepend [111110101] R⟩⟩
step_bridge_even_3
    (R : tape) : ReachesIn target_tm 60 ⟨some 2, ⟨1, encodePrepend [01010101001001] default, encodePrepend [111110101] R⟩⟩ ⟨some 2, ⟨1, encodePrepend [01010101001001001] default, encodePrepend [111010101] R⟩⟩
step_bridge_even_4
    (R : tape) : ReachesIn target_tm 60 ⟨some 2, ⟨1, encodePrepend [01010101001001001] default, encodePrepend [111010101] R⟩⟩ ⟨some 2, ⟨0, encodePrepend [01010101001001001001] default, encodePrepend [111010101] R⟩⟩
step_bridge_even_5
    (R : tape) : ReachesIn target_tm 53 ⟨some 2, ⟨0, encodePrepend [01010101001001001001] default, encodePrepend [111010101] R⟩⟩ ⟨some 2, ⟨0, default, encodeRep [110] 5 (encodeRep [1110] 4 (ListBlank.cons 1 R))⟩⟩
step_bridge_even
    (R : tape) : ReachesIn target_tm 293 ⟨some 2, ⟨0, ListBlank.cons 1 default, encodePrepend [111011101111101] R⟩⟩ ⟨some 2, ⟨0, default, encodeRep [110] 5 (encodeRep [1110] 4 (ListBlank.cons 1 R))⟩⟩
step_bridge_odd_1
    (R : tape) : ReachesIn target_tm 60 ⟨some 2, ⟨0, encodePrepend [1001] default, encodePrepend [111011101111101] R⟩⟩ ⟨some 1, ⟨1, default, encodePrepend [1011101111101110101] R⟩⟩
step_bridge_odd_2
    (R : tape) : ReachesIn target_tm 60 ⟨some 1, ⟨1, default, encodePrepend [1011101111101110101] R⟩⟩ ⟨some 2, ⟨1, encodePrepend [010101010101001] default, encodePrepend [111110101] R⟩⟩
step_bridge_odd_3
    (R : tape) : ReachesIn target_tm 60 ⟨some 2, ⟨1, encodePrepend [010101010101001] default, encodePrepend [111110101] R⟩⟩ ⟨some 2, ⟨1, encodePrepend [010101010101001001] default, encodePrepend [111010101] R⟩⟩
step_bridge_odd_4
    (R : tape) : ReachesIn target_tm 60 ⟨some 2, ⟨1, encodePrepend [010101010101001001] default, encodePrepend [111010101] R⟩⟩ ⟨some 2, ⟨0, encodePrepend [010101010101001001001] default, encodePrepend [111010101] R⟩⟩
step_bridge_odd_5
    (R : tape) : ReachesIn target_tm 54 ⟨some 2, ⟨0, encodePrepend [010101010101001001001] default, encodePrepend [111010101] R⟩⟩ ⟨some 2, ⟨0, default, encodeRep [110] 4 (encodeRep [1110] 5 (ListBlank.cons 1 R))⟩⟩
step_bridge_odd
    (R : tape) : ReachesIn target_tm 294 ⟨some 2, ⟨0, encodePrepend [1001] default, encodePrepend [111011101111101] R⟩⟩ ⟨some 2, ⟨0, default, encodeRep [110] 4 (encodeRep [1110] 5 (ListBlank.cons 1 R))⟩⟩
sweep_c0_w110
    (m : ℕ) (L R : tape) : ReachesIn target_tm (5 * m) ⟨some 2, ⟨0, L, encodeRep [110] m R⟩⟩ ⟨some 2, ⟨0, encodeRep [001] m L, R⟩⟩
sweep_c0_w1110
    (m : ℕ) (L R : tape) : ReachesIn target_tm (4 * m) ⟨some 2, ⟨0, L, encodeRep [1110] m R⟩⟩ ⟨some 2, ⟨0, encodeRep [01] (2 * m) L, R⟩⟩
sweep_d0_w01
    (m : ℕ) (L R : tape) : ReachesIn target_tm (6 * m) ⟨some 3, ⟨0, ListBlank.cons 1 (encodeRep [01] (2 * m) L), ListBlank.cons 1 R⟩⟩ ⟨some 3, ⟨0, ListBlank.cons 1 L, ListBlank.cons 1 (encodeRep [1110] m R)⟩⟩
sweep_d0_w001
    (m : ℕ) (L R : tape) : ReachesIn target_tm (5 * m) ⟨some 3, ⟨0, ListBlank.cons 0 (ListBlank.cons 1 (encodeRep [001] m L)), ListBlank.cons 1 R⟩⟩ ⟨some 3, ⟨0, ListBlank.cons 0 (ListBlank.cons 1 L), ListBlank.cons 1 (encodeRep [110] m R)⟩⟩
step_dive_b0
    (nc : ℕ) (Lrem Rb : tape) : ReachesIn target_tm (10 * (nc + 1) + 6) ⟨some 2, ⟨0, ListBlank.cons 0 (ListBlank.cons 0 Lrem), encodeRep [1110] (nc + 1) (ListBlank.cons 0 (ListBlank.cons 1 Rb))⟩⟩ ⟨some 2, ⟨0, Lrem, encodeRep [1110] (nc + 2) Rb⟩⟩
step_turnaround_100
    (nb : ℕ) (L R : tape) : ReachesIn target_tm (10 * (nb + 1) + 5) ⟨some 2, ⟨0, L, encodeRep [1110] (nb + 1) (ListBlank.cons 1 (ListBlank.cons 0 (ListBlank.cons 0 R)))⟩⟩ ⟨some 3, ⟨0, ListBlank.cons 1 L, ListBlank.cons 1 (encodeRep [1110] (nb + 1) (ListBlank.cons 1 R))⟩⟩
step_climb_1111
    (nb : ℕ) (L R4 : tape) : ReachesIn target_tm (10 * (nb + 1) + 15) ⟨some 2, ⟨0, ListBlank.cons 1 L, encodeRep [1110] (nb + 1) (encodePrepend [1111] R4)⟩⟩ ⟨some 3, ⟨0, ListBlank.cons 1 (ListBlank.cons 0 L), ListBlank.cons 1 (ListBlank.cons 1 (ListBlank.cons 0 (encodeRep [1110] (nb + 1) R4)))⟩⟩
step_climb_d0_11_w01
    (p : ℕ) (L R : tape) : ReachesIn target_tm (6 * p + 7) ⟨some 3, ⟨0, ListBlank.cons 1 (ListBlank.cons 1 (encodeRep [01] (2 * p + 2) L)), ListBlank.cons 1 R⟩⟩ ⟨some 3, ⟨0, ListBlank.cons 1 L, ListBlank.cons 1 (encodeRep [1110] p (encodePrepend [11110] R))⟩⟩
step_loopI_one
    (L R : tape) : ReachesIn target_tm 26 ⟨some 2, ⟨0, ListBlank.cons 1 (encodePrepend [01] L), encodePrepend [111010] (ListBlank.cons 1 (ListBlank.cons 1 R))⟩⟩ ⟨some 2, ⟨0, ListBlank.cons 1 L, encodePrepend [111010] (encodeRep [1] 2 (ListBlank.cons 1 (ListBlank.cons 1 R)))⟩⟩
loopI_run
    (m : ℕ) (L R : tape) : ReachesIn target_tm (26 * m) ⟨some 2, ⟨0, ListBlank.cons 1 (encodeRep [01] m L), encodePrepend [111010] (ListBlank.cons 1 (ListBlank.cons 1 R))⟩⟩ ⟨some 2, ⟨0, ListBlank.cons 1 L, encodePrepend [111010] (encodeRep [1] (2 * m) (ListBlank.cons 1 (ListBlank.cons 1 R)))⟩⟩
loopI_exit_run
    (m : ℕ) (L R : tape) : ReachesIn target_tm (26 * m + 21) ⟨some 2, ⟨0, ListBlank.cons 1 (encodeRep [01] m L), encodePrepend [111010] (ListBlank.cons 1 (ListBlank.cons 1 R))⟩⟩ ⟨some 3, ⟨0, ListBlank.cons 1 (ListBlank.cons 0 L), ListBlank.cons 1 (ListBlank.cons 1 (ListBlank.cons 0 (encodeRep [1] (2 * m + 4) R)))⟩⟩
step_loopII_one
    (L R : tape) : ReachesIn target_tm 62 ⟨some 2, ⟨0, ListBlank.cons 1 (encodeRep [001] 2 L), encodePrepend [11101110111110] R⟩⟩ ⟨some 2, ⟨0, ListBlank.cons 1 L, encodePrepend [11101110111110] (encodePrepend [111010] R)⟩⟩
loopII_run
    (m : ℕ) (L R : tape) : ReachesIn target_tm (62 * m) ⟨some 2, ⟨0, ListBlank.cons 1 (encodeRep [001] (2 * m) L), encodePrepend [11101110111110] R⟩⟩ ⟨some 2, ⟨0, ListBlank.cons 1 L, encodePrepend [11101110111110] (encodeRep [111010] m R)⟩⟩
d0_tail_to_blank_c0
    (na : ℕ) (R : tape) : ReachesIn target_tm (5 * na + 15) ⟨some 3, ⟨0, ListBlank.cons 1 (ListBlank.cons 0 (ListBlank.cons 1 (encodeRep [001] (na + 1) default))), ListBlank.cons 1 R⟩⟩ ⟨some 2, ⟨0, default, encodeRep [110] (na + 2) (encodePrepend [1110] R)⟩⟩
step_bounce_ge4
    (na b : ℕ) (R4 : tape) : ReachesIn target_tm (10 * (na + 1) + 10 * b + 15) ⟨some 2, ⟨0, default, encodeRep [110] (na + 1) (encodeRep [1110] b (encodePrepend [1111] R4))⟩⟩ ⟨some 2, ⟨0, default, encodeRep [110] (na + 2) (encodeRep [1110] (b + 1) R4)⟩⟩
loopIV_run
    (m na nb : ℕ) (Rend : tape) : ReachesIn target_tm (m * (10 * (na + 1 + (nb + 1) + m) + 5)) ⟨some 2, ⟨0, default, encodeRep [110] (na + 1) (encodeRep [1110] (nb + 1) (encodeRep [1111] m Rend))⟩⟩ ⟨some 2, ⟨0, default, encodeRep [110] (na + m + 1) (encodeRep [1110] (nb + m + 1) Rend)⟩⟩
step_bounce_101
    (na nb : ℕ) (Rb : tape) : ReachesIn target_tm (10 * (na + 1) + 10 * (nb + 1) + 11) ⟨some 2, ⟨0, default, encodeRep [110] (na + 1) (encodeRep [1110] (nb + 1) (ListBlank.cons 1 (ListBlank.cons 0 (ListBlank.cons 1 Rb))))⟩⟩ ⟨some 2, ⟨0, default, encodeRep [110] (na + 2) (encodeRep [1110] (nb + 1) (encodeRep [1] 3 Rb))⟩⟩
step_loopV_one
    (na nb : ℕ) (R : tape) : ReachesIn target_tm (20 * (na + 1) + 20 * (nb + 1) + 36) ⟨some 2, ⟨0, default, encodeRep [110] (na + 1) (encodeRep [1110] (nb + 1) (ListBlank.cons 1 (ListBlank.cons 0 (encodePrepend [1110] R))))⟩⟩ ⟨some 2, ⟨0, default, encodeRep [110] (na + 3) (encodeRep [1110] (nb + 2) (ListBlank.cons 1 (ListBlank.cons 0 R)))⟩⟩
loopV_run
    (m na nb : ℕ) (R : tape) : ReachesIn target_tm (m * (20 * (na + 1 + (nb + 1)) + 30 * m + 6)) ⟨some 2, ⟨0, default, encodeRep [110] (na + 1) (encodeRep [1110] (nb + 1) (ListBlank.cons 1 (ListBlank.cons 0 (encodeRep [1110] m R))))⟩⟩ ⟨some 2, ⟨0, default, encodeRep [110] (na + 2 * m + 1) (encodeRep [1110] (nb + m + 1) (ListBlank.cons 1 (ListBlank.cons 0 R)))⟩⟩
step_loopIII_one
    (na nb : ℕ) (R : tape) : ReachesIn target_tm (30 * (na + 1) + 30 * (nb + 1) + 107) ⟨some 2, ⟨0, default, encodeRep [110] (na + 1) (encodeRep [1110] (nb + 1) (encodeRep [111010] 2 R))⟩⟩ ⟨some 2, ⟨0, default, encodeRep [110] (na + 4) (encodeRep [1110] (nb + 4) R)⟩⟩
loopIII_run
    (m na nb : ℕ) (R : tape) : ReachesIn target_tm (m * (30 * (na + 1 + (nb + 1) + 3 * m) + 17)) ⟨some 2, ⟨0, default, encodeRep [110] (na + 1) (encodeRep [1110] (nb + 1) (encodeRep [111010] (2 * m) R))⟩⟩ ⟨some 2, ⟨0, default, encodeRep [110] (na + 3 * m + 1) (encodeRep [1110] (nb + 3 * m + 1) R)⟩⟩
```

### Tapes they prove halting

Shapes taken from their statements "this tape halts": the machine halts from every tape that holds one, whatever else is on it (each was run here). Read left to right; the head is on the cell after `>`. The last column is the closest that the first 3·10^8 steps from blank tape came.

| shape | steps to the halt | closest approach | their statement |
|---|---|---|---|
| `C> 0 0 0` | 2 | 1 of 2 cells wrong, 11,607 times | `sound_c0_fallback_none`, `sound_c0_sweep_none` and others |

- **Complete:** every halt passes one of these shapes (backward search from the undefined transition), so the machine halts exactly when it reaches one.
- No tape obtained from: `sound_c0_blank_none`. Read them in their file.
- Against our open condition "Event maps with a counter run-out": same as our halts-iff. Lean already proves that the machine halts exactly when the orbit reaches its halting case. The shape is the tape at that moment, so it repeats one direction of that theorem and says nothing about whether the orbit gets there.

Method and limits: [`holdouts/HALT_SHAPES.md`](../HALT_SHAPES.md).

## Wiki and community tracker

- Tracker class: Chaotic Bell Class 2.
- Newer tracker: Others have worked on it or discussed it.
- Tracker: simulated to: 6.0e79 steps

## Used here

- DeepMind's map ran here for 4,194,303 macro steps (200 seconds, 25 December 2026), no halt. The largest number in its state then had 218,722 digits (`tools/outside/runs.json`).
- Deepest run in our ledger: 10^65,293,406 steps (native).
