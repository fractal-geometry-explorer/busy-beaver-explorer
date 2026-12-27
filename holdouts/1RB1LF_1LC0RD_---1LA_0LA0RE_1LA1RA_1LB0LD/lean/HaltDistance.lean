import HaltTable

/-!
# How far a halt is from the empty tail

* `no_halt_35`: from the empty tail no starting length `n ≥ 7` halts in the next 35 rounds.  So every time the orbit is
  back at the empty tail (about 39% of the rounds) it has at least 35 safe rounds before it.
* `halts_36`: 36 rounds are enough: the starting lengths `93815654904456251 + 3^36 a` with empty tail all halt, in the
  36th round.  So the round map alone does not rule out a halt: it depends on the residues of `n` along the orbit.

`no_halt_35` is by a table of the 653 tails within 35 rounds (`HaltTable.lean`): for a tail at distance `d < 35`, each of
the three cases of `(n - 1) mod 3` gives a tail at distance at most `d + 1`.  Checked by the kernel.
-/

namespace H176107

open TM TM.Zone

/-- Entry `j` of the table. -/
def entry (j : Nat) : Option (Nat × List Bool × Nat × Nat × Nat) :=
  match haltTable[j / 24]? with
  | some row => row[j % 24]?
  | none => none

/-- From tail `T`, `n = 7 + c` leads to the tail of entry `j`, whose distance is at most `d`. -/
def okNext (d : Nat) (T : List Bool) (c j : Nat) : Bool :=
  match roundMapF 100000 (7 + c, T), entry j with
  | .next (_, T'), some (d', S, _) => decide (d' ≤ d) && T' == S
  | _, _ => false

def okEntry : Nat × List Bool × Nat × Nat × Nat → Bool
  | (d, T, a, b, c) => Nat.ble 35 d || (okNext (d + 1) T 0 a && okNext (d + 1) T 1 b && okNext (d + 1) T 2 c)

def okRow (i : Nat) : Bool := (haltTable[i]?.getD []).all okEntry

theorem row_0 : okRow 0 = true := by decide +kernel
theorem row_1 : okRow 1 = true := by decide +kernel
theorem row_2 : okRow 2 = true := by decide +kernel
theorem row_3 : okRow 3 = true := by decide +kernel
theorem row_4 : okRow 4 = true := by decide +kernel
theorem row_5 : okRow 5 = true := by decide +kernel
theorem row_6 : okRow 6 = true := by decide +kernel
theorem row_7 : okRow 7 = true := by decide +kernel
theorem row_8 : okRow 8 = true := by decide +kernel
theorem row_9 : okRow 9 = true := by decide +kernel
theorem row_10 : okRow 10 = true := by decide +kernel
theorem row_11 : okRow 11 = true := by decide +kernel
theorem row_12 : okRow 12 = true := by decide +kernel
theorem row_13 : okRow 13 = true := by decide +kernel
theorem row_14 : okRow 14 = true := by decide +kernel
theorem row_15 : okRow 15 = true := by decide +kernel
theorem row_16 : okRow 16 = true := by decide +kernel
theorem row_17 : okRow 17 = true := by decide +kernel
theorem row_18 : okRow 18 = true := by decide +kernel
theorem row_19 : okRow 19 = true := by decide +kernel
theorem row_20 : okRow 20 = true := by decide +kernel
theorem row_21 : okRow 21 = true := by decide +kernel
theorem row_22 : okRow 22 = true := by decide +kernel
theorem row_23 : okRow 23 = true := by decide +kernel
theorem row_24 : okRow 24 = true := by decide +kernel
theorem row_25 : okRow 25 = true := by decide +kernel
theorem row_26 : okRow 26 = true := by decide +kernel
theorem row_27 : okRow 27 = true := by decide +kernel

/-- The whole table is right (one theorem a row keeps the memory of the kernel check low). -/
theorem table_ok : haltTable.all (·.all okEntry) = true := by
  rw [List.all_eq_true]
  intro row hr
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hr
  have hlen : haltTable.length = 28 := by decide +kernel
  have hlt : i < 28 := by
    have := (List.getElem?_eq_some_iff.mp hi).1
    omega
  have h : okRow i = true := by
    match i, hlt with
    | 0, _ => exact row_0
    | 1, _ => exact row_1
    | 2, _ => exact row_2
    | 3, _ => exact row_3
    | 4, _ => exact row_4
    | 5, _ => exact row_5
    | 6, _ => exact row_6
    | 7, _ => exact row_7
    | 8, _ => exact row_8
    | 9, _ => exact row_9
    | 10, _ => exact row_10
    | 11, _ => exact row_11
    | 12, _ => exact row_12
    | 13, _ => exact row_13
    | 14, _ => exact row_14
    | 15, _ => exact row_15
    | 16, _ => exact row_16
    | 17, _ => exact row_17
    | 18, _ => exact row_18
    | 19, _ => exact row_19
    | 20, _ => exact row_20
    | 21, _ => exact row_21
    | 22, _ => exact row_22
    | 23, _ => exact row_23
    | 24, _ => exact row_24
    | 25, _ => exact row_25
    | 26, _ => exact row_26
    | 27, _ => exact row_27
    | i + 28, h => omega
  simpa only [okRow, hi, Option.getD_some] using h

theorem entry_ok {j : Nat} {e : Nat × List Bool × Nat × Nat × Nat} (h : entry j = some e) : okEntry e = true := by
  unfold entry at h
  split at h
  · next row hr =>
    exact List.all_eq_true.mp (List.all_eq_true.mp table_ok row (List.mem_of_getElem? hr)) e (List.mem_of_getElem? h)
  · cases h

/-- A round from a tail of the table at distance `d < 35` ends in a tail at distance at most `d + 1`. -/
theorem entry_next {j d n : Nat} {T : List Bool} {r : Nat × Nat × Nat} (h : entry j = some (d, T, r)) (hd : d < 35)
    (hn : 7 ≤ n) : ∃ n' T' j' d' r', roundMapF 100000 (n, T) = .next (n', T') ∧ entry j' = some (d', T', r') ∧
      d' ≤ d + 1 := by
  obtain ⟨a, b, c⟩ := r
  have key : ∀ c₀ j₀, okNext (d + 1) T c₀ j₀ = true → (n - 7) % 3 = c₀ → ∃ n' T' j' d' r',
      roundMapF 100000 (n, T) = .next (n', T') ∧ entry j' = some (d', T', r') ∧ d' ≤ d + 1 := by
    intro c₀ j₀ h₀ hc
    unfold okNext at h₀
    split at h₀
    · next N T' d' S r' hr hj =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h₀
      obtain ⟨hle, rfl⟩ := h₀
      have := roundMapF_shift (by omega) hr ((n - 7) / 3)
      rw [show 7 + c₀ + 3 * ((n - 7) / 3) = n by omega] at this
      exact ⟨_, _, j₀, d', r', this, hj, hle⟩
    · cases h₀
  have ho := entry_ok h
  simp only [okEntry, Bool.or_eq_true, Nat.ble_eq, Bool.and_eq_true] at ho
  rcases ho with ho | ⟨⟨h0, h1⟩, h2⟩
  · omega
  · have : (n - 7) % 3 = 0 ∨ (n - 7) % 3 = 1 ∨ (n - 7) % 3 = 2 := by omega
    rcases this with hc | hc | hc
    · exact key _ _ h0 hc
    · exact key _ _ h1 hc
    · exact key _ _ h2 hc

theorem entry_iter : ∀ (i j d n : Nat) (T : List Bool) (r : Nat × Nat × Nat), entry j = some (d, T, r) → d + i ≤ 35 →
    7 ≤ n → ∃ x, iterF 100000 (n, T) i = .next x := by
  intro i
  induction i with
  | zero => intro j d n T r _ _ _; exact ⟨_, rfl⟩
  | succ i ih =>
    intro j d n T r h hd hn
    obtain ⟨n', T', j', d', r', h₁, h₂, h₃⟩ := entry_next h (by omega) hn
    have hg := roundMapF_ge h₁
    obtain ⟨x, hx⟩ := ih j' d' n' T' r' h₂ (by omega) (by simp only at hg; omega)
    exact ⟨x, by rw [iterF_succ, h₁]; exact hx⟩

/-- **From the empty tail no starting length halts in the next 35 rounds.** -/
theorem no_halt_35 {n : Nat} (hn : 7 ≤ n) {i : Nat} (hi : i ≤ 35) : ∃ x, iterF 100000 (n, []) i = .next x :=
  entry_iter i 0 0 n [] _ (by rfl) (by omega) hn

/-- On the orbit from blank tape: if round `i` starts with the empty tail, rounds `i, ..., i + 34` do not halt. -/
theorem orbit_safe_35 {f i n : Nat} (h : orbitF f i = .next (n, [])) (hn : 7 ≤ n) {k : Nat} (hk : k ≤ 35) :
    ∃ x, orbitF (max f 100000) (i + k) = .next x := by
  obtain ⟨x, hx⟩ := no_halt_35 hn hk
  have h₁ := iterF_mono (11, []) i f _ h (by intro h; cases h) (max f 100000) (Nat.le_max_left _ _)
  have h₂ := iterF_mono (n, []) k 100000 _ hx (by intro h; cases h) (max f 100000) (Nat.le_max_right _ _)
  exact ⟨x, by unfold orbitF; rw [iterF_add _ _ i k _ h₁]; exact h₂⟩

/-- **Infinitely many starting lengths with empty tail do halt**, all in round 36. -/
theorem halts_36 (a : Nat) : Halts trans (R0 (93815654904456251 + 3 ^ 36 * a) []) := by
  have h : (match iterF 100000 (93815654904456251, []) 35 with
      | .next (n, T) => decide (roundMapF 100000 (n, T) = .halt) | _ => false) = true := by decide +kernel
  split at h
  · next n T hx => exact halts_shift (by omega) hx (of_decide_eq_true h) a
  · cases h

end H176107
