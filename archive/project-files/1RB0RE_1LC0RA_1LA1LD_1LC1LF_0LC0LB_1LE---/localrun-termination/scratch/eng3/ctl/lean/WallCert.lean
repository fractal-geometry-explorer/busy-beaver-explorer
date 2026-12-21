import WallData

/-!
# The certificate of `WallExit`, checked by the kernel

`cert_check` (closure under every step) and `cert_starts` (every start of `localEnd`) are evaluated by the kernel
(`decide +kernel`, no `native_decide`).  The result:

* `lrun_exL_C`: the local run of `localEnd` never leaves the window on the left in a state other than C, for every
  tail and every fuel;
* `localEnd_fail`: so `localEnd` fails only when `k < 3`, when the fuel runs out, or when the run leaves the window
  on the right.
-/

namespace H103424

open TM

namespace WallExit

/-- The closure check of one control triple. -/
def chk (c : Nat × St × Nat) : Bool := (certA.out c.1).all (fun e => okEdge certA certCtl c.2.1 c.2.2 e.1 e.2)

theorem all_chunks (n : Nat) (l : List (Nat × St × Nat)) (h1 : (l.take n).all chk = true)
    (h2 : (l.drop n).all chk = true) : l.all chk = true := by
  rw [← List.take_append_drop n l, List.all_append, h1, h2]; rfl

set_option maxRecDepth 100000 in
theorem chk0 : ((certCtl.drop 0).take 50).all chk = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem chk1 : ((certCtl.drop 50).take 50).all chk = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem chk2 : ((certCtl.drop 100).take 50).all chk = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem chk3 : ((certCtl.drop 150).take 50).all chk = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem chk4 : ((certCtl.drop 200).take 50).all chk = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem chk5 : ((certCtl.drop 250).take 50).all chk = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem chk6 : ((certCtl.drop 300).take 50).all chk = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem chk7 : ((certCtl.drop 350).take 50).all chk = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem chk8 : ((certCtl.drop 400).take 50).all chk = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem chk9 : ((certCtl.drop 450).take 50).all chk = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem chk10 : ((certCtl.drop 500).take 50).all chk = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem chk11 : ((certCtl.drop 550).take 50).all chk = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem chk12 : ((certCtl.drop 600).take 50).all chk = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem chk13 : ((certCtl.drop 650).take 50).all chk = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem chk14 : ((certCtl.drop 700).take 50).all chk = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem chk15 : ((certCtl.drop 750).take 50).all chk = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem chk16 : ((certCtl.drop 800).take 50).all chk = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem chk17 : ((certCtl.drop 850).take 50).all chk = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem chk18 : ((certCtl.drop 900).take 50).all chk = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem chk19 : ((certCtl.drop 950).take 50).all chk = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem chk20 : ((certCtl.drop 1000).take 50).all chk = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem chk21 : (certCtl.drop 1050).all chk = true := by decide +kernel

theorem cert_check : check certA certCtl = true :=
  (all_chunks 50 _ (by simpa using chk0) (by simpa [List.drop_drop] using (all_chunks 50 _ (by simpa using chk1) (by simpa [List.drop_drop] using (all_chunks 50 _ (by simpa using chk2) (by simpa [List.drop_drop] using (all_chunks 50 _ (by simpa using chk3) (by simpa [List.drop_drop] using (all_chunks 50 _ (by simpa using chk4) (by simpa [List.drop_drop] using (all_chunks 50 _ (by simpa using chk5) (by simpa [List.drop_drop] using (all_chunks 50 _ (by simpa using chk6) (by simpa [List.drop_drop] using (all_chunks 50 _ (by simpa using chk7) (by simpa [List.drop_drop] using (all_chunks 50 _ (by simpa using chk8) (by simpa [List.drop_drop] using (all_chunks 50 _ (by simpa using chk9) (by simpa [List.drop_drop] using (all_chunks 50 _ (by simpa using chk10) (by simpa [List.drop_drop] using (all_chunks 50 _ (by simpa using chk11) (by simpa [List.drop_drop] using (all_chunks 50 _ (by simpa using chk12) (by simpa [List.drop_drop] using (all_chunks 50 _ (by simpa using chk13) (by simpa [List.drop_drop] using (all_chunks 50 _ (by simpa using chk14) (by simpa [List.drop_drop] using (all_chunks 50 _ (by simpa using chk15) (by simpa [List.drop_drop] using (all_chunks 50 _ (by simpa using chk16) (by simpa [List.drop_drop] using (all_chunks 50 _ (by simpa using chk17) (by simpa [List.drop_drop] using (all_chunks 50 _ (by simpa using chk18) (by simpa [List.drop_drop] using (all_chunks 50 _ (by simpa using chk19) (by simpa [List.drop_drop] using (all_chunks 50 _ (by simpa using chk20) (by simpa [List.drop_drop] using (by simpa using chk21)))))))))))))))))))))))))))))))))))))))))))

/-- Every start: the 8 cells after the head are `1 0 b₁ … b₆` (the number `1 + 4 v`, `v < 64`), and the stack is the
head cell, the second 1 and the wall pairs. -/
def starts : Bool :=
  (List.range 64).all fun v => certCtl.any (fun c => c.2.1 == .B && c.2.2 == 1 + 4 * v &&
    accepts certA c.1 [true, true, false, true, false, true, false, true, false])

set_option maxRecDepth 100000 in
theorem cert_starts : starts = true := by decide +kernel

theorem getD_replicate_false (n i : Nat) : (List.replicate n false).getD i false = false := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i => rw [List.replicate_succ]; exact ih i

theorem encC_head (T : List Nat) (Z : List Bool) (hZ : ∀ i, Z.getD i false = false) :
    (encC T ++ Z).getD 0 false = false := by
  cases T with
  | nil => exact hZ 0
  | cons u R => simp [encC]

theorem inv_start (T : List Nat) :
    Inv certA certCtl W8 ((true :: true :: encC T) ++
      List.replicate (2 * (true :: true :: encC T).length + 64) false) .B := by
  generalize hZ : List.replicate (2 * (true :: true :: encC T).length + 64) false = Z
  have hz : ∀ i, Z.getD i false = false := by rw [← hZ]; exact getD_replicate_false _
  have h0 := encC_head T Z hz
  generalize hY : encC T ++ Z = Y at h0
  have hX : (true :: true :: encC T) ++ Z = true :: true :: Y := by rw [List.cons_append, List.cons_append, hY]
  rw [hX]
  have hn : nearC (true :: true :: Y) = 1 + 4 * (nearC (true :: true :: Y) / 4) := by
    simp only [nearC, List.getD_cons_succ, List.getD_cons_zero, h0, Bool.toNat_true, Bool.toNat_false]
    omega
  have hv : nearC (true :: true :: Y) / 4 < 64 := by
    simp only [nearC, List.getD_cons_succ, List.getD_cons_zero, Bool.toNat_true]
    have := toNat_le (Y.getD 0 false); have := toNat_le (Y.getD 1 false); have := toNat_le (Y.getD 2 false)
    have := toNat_le (Y.getD 3 false); have := toNat_le (Y.getD 4 false); have := toNat_le (Y.getD 5 false)
    have := toNat_le (Y.getD 6 false)
    omega
  have hs := cert_starts
  simp only [starts, List.all_eq_true, List.mem_range, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hs
  obtain ⟨⟨p, q, d⟩, hc, ⟨hq, hd⟩, ha⟩ := hs _ hv
  simp only at hq hd ha
  refine ⟨p, ?_, SL.of_accepts ha⟩
  rw [hn, ← hq, ← hd]; exact hc

/-- **The local run of `localEnd` never exits on the left in a state other than C.** -/
theorem lrun_exL_C (fuel : Nat) (T : List Nat) (n : Nat) (r : List Bool) (q : St)
    (h : MR.lrun trans fuel 0 W8 ((true :: true :: encC T) ++
      List.replicate (2 * (true :: true :: encC T).length + 64) false) .B = some (.exL n r q)) : q = .C :=
  exL_C cert_check fuel 0 _ _ _ (inv_start T) n r q h

/-- **`localEnd` fails only for `k < 3`, when the fuel runs out, or when the run leaves the window on the right.** -/
theorem localEnd_fail (k : Nat) (T : List Nat) (h : localEnd k T = .fail) :
    k < 3 ∨ MR.lrun trans FUEL 0 W8 ((true :: true :: encC T) ++
      List.replicate (2 * (true :: true :: encC T).length + 64) false) .B = none ∨
    ∃ n l q, MR.lrun trans FUEL 0 W8 ((true :: true :: encC T) ++
      List.replicate (2 * (true :: true :: encC T).length + 64) false) .B = some (.exR n l q) := by
  unfold localEnd at h
  by_cases hk : k < 3
  · exact Or.inl hk
  · simp only [hk, ↓reduceIte] at h
    right
    split at h
    · cases h
    · cases h
    · rename_i hne1 hne2
      cases e : MR.lrun trans FUEL 0 W8 ((true :: true :: encC T) ++
          List.replicate (2 * (true :: true :: encC T).length + 64) false) .B with
      | none => exact Or.inl rfl
      | some res =>
        cases res with
        | exR n l q => exact Or.inr ⟨n, l, q, rfl⟩
        | exL n r q =>
          have := lrun_exL_C FUEL T n r q e
          subst this
          exact absurd e (hne1 n r)
        | halt => exact absurd e hne2

end WallExit

end H103424
