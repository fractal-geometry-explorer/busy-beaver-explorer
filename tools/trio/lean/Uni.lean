import Layers

/-!
# The first two machines are the layered map from width 1

The right half of all three machines starts with the word `011`. Visits of the clock (`Clock.lean`) in `A` count in it
modulo 3 (`ia0`, `ia1`, `ia2`): every third one sends one visit in `E` on to the tape behind; each visit in `E` sends a
look on (`u_E`). So in width `k` the tape behind it is asked `E^(2^k)` and then `C^(3·2^k)` (`sched1`), each back in `B`
(`never_halts_sched`).

For `1RB0LD_1RC0RB_1RD1RF_1LE0LD_1RB1LA_---0RE` and `1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD` the tape behind that
word at width 1 is already a list of layers (`Layers.lean`): `(011)^2 (0011)^5` and `0011 0011`. So each of them never
halts if the layered map `runL`, started there, answers `sched1 (2^k)` in every width `k ≥ 1` (`machine1_of_layers`,
`machine2_of_layers`). Everything here is checked by the kernel; nothing is evaluated by compiled code.
-/

namespace Trio

open TM

theorem ia0 (X : Tape) : ∀ L, steps 3 ⟨L, app U X, .A⟩ = some (onL L (app (bits [0,0,1]) X) .B) := fun _ => rfl

theorem ia1 (X : Tape) : ∀ L, steps 3 ⟨L, app (bits [0,0,1]) X, .A⟩ = some (onL L (app (bits [1,1,1]) X) .D) :=
  fun _ => rfl

theorem ia2 {X Y : Tape} {j : Nat} (h : AnsB .E X Y j) :
    ∀ L, steps (5 + j + 3) ⟨L, app (bits [1,1,1]) X, .A⟩ = some (onL L (app U Y) .B) := by
  intro L
  have s1 : steps 5 ⟨L, app (bits [1,1,1]) X, .A⟩ = some ⟨app (bits [0,1,1]) L, X, .E⟩ := rfl
  have s2 : steps 3 (onL (app (bits [0,1,1]) L) Y .B) = some (onL L (app U Y) .B) := rfl
  exact steps_seq trans (steps_seq trans s1 (h _)) s2

theorem phaseA_U (n : Nat) : ∀ X Z, ZAns (List.replicate n .E) X Z → ∃ K, Visits .A (3 * n) K (app U X) (app U Z) := by
  induction n with
  | zero => intro X Z h; cases zans_nil h; exact ⟨0, .zero _⟩
  | succ n ih =>
    intro X Z h
    rw [(by omega : 3 * (n + 1) = 3 * n + 1 + 1 + 1)]
    obtain ⟨Y, j, h1, h2⟩ := zans_cons h
    obtain ⟨K, hK⟩ := ih _ _ h2
    exact ⟨_, .succ (.inl rfl) (ia0 X) (.succ (.inr rfl) (ia1 X) (.succ (.inl rfl) (ia2 h1) hK))⟩

theorem phaseE_U (n : Nat) : ∀ X Z, ZAns (List.replicate n .C) X Z → ∃ K, Visits .E n K (app U X) (app U Z) := by
  induction n with
  | zero => intro X Z h; cases zans_nil h; exact ⟨0, .zero _⟩
  | succ n ih =>
    intro X Z h
    obtain ⟨Y, j, h1, h2⟩ := zans_cons h
    obtain ⟨K, hK⟩ := ih _ _ h2
    exact ⟨_, .succ (.inl rfl) (u_E h1) hK⟩

/-- What the tape behind the first word is asked in a width with `N = 2^k`. -/
def sched1 (N : Nat) : List St := List.replicate N .E ++ List.replicate (3 * N) .C

theorem CE_sched1 (N : Nat) : CE (sched1 N) := by
  intro s hs
  simp only [sched1, List.mem_append, List.mem_replicate] at hs
  rcases hs with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact .inr rfl
  · exact .inl rfl

/-- From width `k` on, with `011` and then the tapes `R j`: the machine never halts if `R j` answers `sched1 (2^(k+j))`
and leaves `R (j+1)`. -/
theorem never_halts_sched (k : Nat) (R : Nat → Tape) (h : ∀ j, ZAns (sched1 (2 ^ (k + j))) (R j) (R (j + 1))) :
    ¬ Halts trans ⟨counter k 0, app U (R 0), .A⟩ := by
  have H : ∀ j, ∃ Z, ZAns (List.replicate (2 ^ (k + j)) .E) (R j) Z ∧
      ZAns (List.replicate (3 * 2 ^ (k + j)) .C) Z (R (j + 1)) := fun j => zans_append _ (h j)
  exact never_halts k (fun j => app U (R j)) (fun j => app U (Classical.choose (H j)))
    (fun j => phaseA_U _ _ _ (Classical.choose_spec (H j)).1)
    (fun j => phaseE_U _ _ _ (Classical.choose_spec (H j)).2)

theorem never_halts_layers (k : Nat) (Ls : Nat → List (Nat × List Dg))
    (h : ∀ j, ∃ f, runL f (sched1 (2 ^ (k + j))) (Ls j) = some (Ls (j + 1))) :
    ¬ Halts trans ⟨counter k 0, app U (lt (Ls 0)), .A⟩ :=
  never_halts_sched k (fun j => lt (Ls j)) (fun j => by
    obtain ⟨f, hf⟩ := h j
    exact zt_zans (runL_ok f hf) (CE_sched1 _))

theorem right1_eq : right1 = app U (lt [(2, List.replicate 5 .z0)]) := rfl

theorem right2_eq : right2 = app U (lt [(0, [.z0, .z0])]) := rfl

/-- **`1RB0LD_1RC0RB_1RD1RF_1LE0LD_1RB1LA_---0RE` never halts if the layered map**, started at width 1 from the single
layer `(011)^2 (0011)^5`, answers `E^(2^k) C^(3·2^k)` in every width `k ≥ 1`. -/
theorem machine1_of_layers (Ls : Nat → List (Nat × List Dg)) (h0 : Ls 0 = [(2, List.replicate 5 .z0)])
    (h : ∀ j, ∃ f, runL f (sched1 (2 ^ (1 + j))) (Ls j) = some (Ls (j + 1))) :
    ¬ Halts trans1 (blankCfg .A) := by
  rw [machine1, right1_eq, ← h0]
  exact never_halts_layers 1 Ls h

/-- **`1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD` never halts if the layered map**, started at width 1 from the single
layer `0011 0011`, answers `E^(2^k) C^(3·2^k)` in every width `k ≥ 1`. -/
theorem machine2_of_layers (Ls : Nat → List (Nat × List Dg)) (h0 : Ls 0 = [(0, [.z0, .z0])])
    (h : ∀ j, ∃ f, runL f (sched1 (2 ^ (1 + j))) (Ls j) = some (Ls (j + 1))) :
    ¬ Halts trans2 (blankCfg .A) := by
  rw [machine2, right2_eq, ← h0]
  exact never_halts_layers 1 Ls h

end Trio
