import Drift

/-!
# The 5 next to the leftmost 3

The left end of the list is a single block 3.  In the run a block 5 stands next to it whenever a settled list is met by
the next h.  What is proved here about it:

* `row_keeps`: an h that is followed by enough moves s puts a new 5 between the 3 and the other blocks, so a row of
  h with wide distances always leaves a 5 there, whatever the usual blocks before it are.
* `five_keep`: when the list is just 5, 3, a group of up to five h with any distances, also 0, leaves the 5 in place.
  Six h can remove it (`six_lose`).
* `twelve_halt`: twelve h close together halt the machine although the 5 was there.
* `row_halt`: so can a row of 27 h with at least two s after each, on a longer list.

This is not a proof that the 5 always stays: the distances shrink on the way through many blocks.
-/

namespace H45336

theorem Wd.join {u v : List Op} {L M : List Nat} {o : Option (List Nat)} (h : Wd u L (some M)) (k : Wd v M o) :
    Wd (u ++ v) L o := by
  induction u generalizing L with
  | nil => cases h; exact k
  | cons c u ih =>
    obtain ⟨_, e⟩ | ⟨Y, h1, h2⟩ := h
    · cases e
    · exact .inr ⟨Y, h1, ih h2⟩

/-- Usual blocks, nearest first, and the leftmost block 3. -/
def usual : List Node → List Nat
  | [] => [3]
  | q :: N => q.blocks ++ usual N

theorem usual_ne (N : List Node) : usual N ≠ [] := by
  cases N with
  | nil => simp [usual]
  | cons q N => cases q <;> simp [usual, Node.blocks]

theorem ss_add (a b : Nat) : ss a ++ ss b = ss (a + b) := by simp [ss]

/-- Moves s do nothing to a single 3. -/
theorem three_ss (n : Nat) : Wd (ss n) [3] (some [3]) := by
  induction n with
  | zero => rfl
  | succ n ih => exact .inr ⟨_, s_three, ih⟩

theorem five_three_ss (n : Nat) : Wd (ss n) [5, 3] (some [5, 3]) := by
  have h := evW_sound (ticks_ok n .five) (by simp) (three_ss n)
  have five : ∀ m, Node.ticks m .five = .five := fun m => by
    induction m with
    | zero => rfl
    | succ m ih => exact ih
  rw [five] at h; exact h

/-- **One h with enough s after it puts a new 5 next to the 3.** -/
theorem one_keeps (N : List Node) (a b : Nat) (hb : 2 * N.length + 1 ≤ b) :
    ∃ M, M.length = N.length ∧ Wd (ss a ++ .h :: ss b) (usual N) (some (usual (M ++ [.five]))) := by
  induction N generalizing a b with
  | nil =>
    obtain ⟨c, rfl⟩ : ∃ c, b = 1 + c := ⟨b - 1, by simp at hb; omega⟩
    refine ⟨[], rfl, (three_ss a).join ?_⟩
    have := (runW_sound left_end.2).join (five_three_ss c)
    rw [show Op.h :: ss (1 + c) = [.h, .s] ++ ss c by rw [← ss_add]; rfl]
    exact this
  | cons q N ih =>
    simp only [List.length_cons] at hb
    obtain ⟨o, h1, h2⟩ := one_ok (q.ticks a) b (by omega)
    have hg : b ≤ (q.ticks a).gap b + 1 := by cases q.ticks a <;> simp only [Node.gap] <;> omega
    obtain ⟨c, hc⟩ : ∃ c, (q.ticks a).gap b = c + 1 := ⟨(q.ticks a).gap b - 1, by omega⟩
    have ho : o = ss c := by
      rw [hc, ← ss_add] at h2; exact List.append_cancel_right h2
    subst ho
    obtain ⟨M, hM, h3⟩ := ih (a + 1) c (by omega)
    refine ⟨(q.ticks a).next b :: M, by simp [hM], ?_⟩
    have h4 := evW_append (ticks_ok a q) h1
    rw [show ss a ++ .s :: .h :: ss c = ss (a + 1) ++ .h :: ss c by rw [← ss_add]; simp [ss]] at h4
    exact evW_sound h4 (usual_ne N) h3

/-- **A row of h with wide distances keeps the 5.**  Each h of the row adds one block, and the last one leaves a 5 next
to the leftmost 3.  Wide means more than twice the number of blocks that can be there. -/
theorem row_keeps (gs : List Nat) (g : Nat) (N : List Node)
    (h : ∀ x ∈ g :: gs, 2 * (N.length + gs.length) + 1 ≤ x) :
    ∃ M, M.length = N.length + gs.length ∧ Wd (lone (g :: gs)) (usual N) (some (usual (M ++ [.five]))) := by
  induction gs generalizing g N with
  | nil =>
    obtain ⟨M, hM, h1⟩ := one_keeps N 0 g (by simpa using h g (by simp))
    exact ⟨M, by simpa using hM, by simpa [lone, ss] using h1⟩
  | cons g' gs ih =>
    have hg := h g (by simp)
    simp only [List.length_cons] at h hg
    obtain ⟨M, hM, h1⟩ := one_keeps N 0 g (by omega)
    obtain ⟨M', hM', h2⟩ := ih g' (M ++ [.five]) fun x hx => by
      have := h x (List.mem_cons_of_mem _ hx)
      simp only [List.length_append, List.length_cons, List.length_nil, hM]; omega
    refine ⟨M', by simp only [List.length_append, List.length_cons, List.length_nil, hM] at hM' ⊢; omega, ?_⟩
    have := Wd.join h1 h2
    simpa [lone, ss] using this

/-! ## Groups with any distances at the list 5, 3 -/

/-- One move on a finite list; `[]` if it breaks. -/
def mv (a : Op) (L : List Nat) : List Nat :=
  match run 60 a L with
  | some (some M) => M
  | _ => []

theorem mv_ok {a : Op} {L : List Nat} (h : mv a L ≠ []) : Do a L (some (mv a L)) := by
  unfold mv at h ⊢
  split
  · rename_i M e; exact run_sound e
  · rename_i e; split at h
    · rename_i M e'; exact absurd e' (e M)
    · exact absurd rfl h

/-- `L` and what the next `n` moves s make of it, as far as it is new. -/
def orbit : Nat → List Nat → List (List Nat) → List (List Nat)
  | 0, _, A => A
  | n + 1, L, A => if A.contains L then A else orbit n (mv .s L) (L :: A)

/-- All lists that `n` moves h, with any number of s after each, can make of 5, 3. -/
def lists : Nat → List (List Nat)
  | 0 => [[5, 3]]
  | n + 1 => (lists n).foldl (fun A L => orbit 20 (mv .h L) A) []

/-- The lists `B` contain every result of h on `A` and are closed under s. -/
def closed (A B : List (List Nat)) : Bool :=
  A.all (fun L => B.contains (mv .h L)) && B.all (fun L => L != [] && B.contains (mv .s L))

/-- `n` moves s on a finite list. -/
def mvs : Nat → List Nat → List Nat
  | 0, L => L
  | n + 1, L => mvs n (mv .s L)

/-- A 5 next to the leftmost 3. -/
def ends (L : List Nat) : Bool := L.reverse.take 2 == [3, 5]

def allOk : Bool :=
  let A0 := lists 0; let A1 := lists 1; let A2 := lists 2; let A3 := lists 3; let A4 := lists 4; let A5 := lists 5
  A0.all (fun L => L != [] && A0.contains (mv .s L)) &&
  closed A0 A1 && closed A1 A2 && closed A2 A3 && closed A3 A4 && closed A4 A5 &&
  [A0, A1, A2, A3, A4, A5].all fun A => A.all fun L => ends (mvs 10 L)

theorem all_ok : allOk = true := by decide +kernel

theorem mvs_ok {A : List (List Nat)} (hA : ∀ L ∈ A, L ≠ [] ∧ mv .s L ∈ A) (n : Nat) {L : List Nat}
    (hL : L ∈ A) : mvs n L ∈ A ∧ Wd (ss n) L (some (mvs n L)) := by
  induction n generalizing L with
  | zero => exact ⟨hL, rfl⟩
  | succ n ih =>
    have h := (hA L hL).2
    exact ⟨(ih h).1, .inr ⟨_, mv_ok (hA _ h).1, (ih h).2⟩⟩

theorem mvs_add (m n : Nat) (L : List Nat) : mvs (m + n) L = mvs n (mvs m L) := by
  induction m generalizing L with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih => rw [Nat.succ_add]; exact ih _

/-- What `allOk` says, set by set. -/
theorem lists_ok (n : Nat) (hn : n ≤ 5) :
    (∀ L ∈ lists n, L ≠ [] ∧ mv .s L ∈ lists n) ∧ (∀ L ∈ lists n, ends (mvs 10 L) = true) ∧
      (n < 5 → ∀ L ∈ lists n, mv .h L ∈ lists (n + 1)) := by
  have h := all_ok
  simp only [allOk, closed, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, bne_iff_ne, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨s0, h0, s1⟩, h1, s2⟩, h2, s3⟩, h3, s4⟩, h4, s5⟩, e0, e1, e2, e3, e4, e5⟩ := h
  match n, hn with
  | 0, _ => exact ⟨s0, e0, fun _ => h0⟩
  | 1, _ => exact ⟨s1, e1, fun _ => h1⟩
  | 2, _ => exact ⟨s2, e2, fun _ => h2⟩
  | 3, _ => exact ⟨s3, e3, fun _ => h3⟩
  | 4, _ => exact ⟨s4, e4, fun _ => h4⟩
  | 5, _ => exact ⟨s5, e5, fun h => absurd h (by omega)⟩

theorem lone_lists (gs : List Nat) (n : Nat) (hn : n + gs.length ≤ 5) {L : List Nat} (hL : L ∈ lists n) :
    ∃ M ∈ lists (n + gs.length), Wd (lone gs) L (some M) := by
  induction gs generalizing n L with
  | nil => exact ⟨L, hL, rfl⟩
  | cons g gs ih =>
    simp only [List.length_cons] at hn ⊢
    have h1 := (lists_ok n (by omega)).2.2 (by omega) L hL
    have hs := (lists_ok (n + 1) (by omega)).1
    obtain ⟨h2, h3⟩ := mvs_ok hs g h1
    obtain ⟨M, hM, h4⟩ := ih (n + 1) (by omega) h2
    exact ⟨M, by rwa [show n + (gs.length + 1) = n + 1 + gs.length by omega],
      .inr ⟨_, mv_ok (hs _ h1).1, h3.join h4⟩⟩

theorem ends_eq {L : List Nat} (h : ends L = true) : ∃ M, L = M ++ [5, 3] := by
  have e : L.reverse.take 2 = [3, 5] := by simpa [ends] using h
  refine ⟨(L.reverse.drop 2).reverse, ?_⟩
  have := congrArg List.reverse (List.take_append_drop 2 L.reverse)
  rw [e] at this; simpa using this.symm

/-- **A group of up to five h leaves the 5 in place**, whatever the distances in the group are, once ten or more s have
followed. -/
theorem five_keep (gs : List Nat) (hg : gs.length ≤ 5) (m : Nat) (hm : 10 ≤ m) :
    ∃ M, Wd (lone gs ++ ss m) [5, 3] (some (M ++ [5, 3])) := by
  obtain ⟨L, hL, h1⟩ := lone_lists gs 0 (by omega) (L := [5, 3]) (by simp [lists])
  rw [Nat.zero_add] at hL
  have ok := lists_ok gs.length hg
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 10 := ⟨m - 10, by omega⟩
  obtain ⟨M, hM⟩ := ends_eq (ok.2.1 _ (mvs_ok ok.1 j hL).1)
  refine ⟨M, h1.join ?_⟩
  have := (mvs_ok ok.1 (j + 10) hL).2
  rwa [mvs_add, hM] at this

/-- Six h can remove the 5: a pair 2, 3 stands next to the leftmost 3 then. -/
theorem six_lose (n : Nat) : Wd (lone [0, 1, 0, 0, 0, 2 * n + 20]) [5, 3] (some [6, 6, 6, 2, 3, 3]) := by
  have a : runW 60 (lone [0, 1, 0, 0, 0, 20]) [5, 3] = some [6, 6, 6, 2, 3, 3] := by decide +kernel
  have b : runW 60 [.s, .s] [6, 6, 6, 2, 3, 3] = some [6, 6, 6, 2, 3, 3] := by decide +kernel
  have c : ∀ n, Wd (ss (2 * n)) [6, 6, 6, 2, 3, 3] (some [6, 6, 6, 2, 3, 3]) := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [show 2 * (n + 1) = 2 + 2 * n by omega, ← ss_add]; exact (runW_sound b).join ih
  have e : lone [0, 1, 0, 0, 0, 2 * n + 20] = lone [0, 1, 0, 0, 0, 20] ++ ss (2 * n) := by
    simp only [lone, List.append_nil, List.cons_append, List.append_assoc, ss_add, Nat.add_comm]
  rw [e]; exact (runW_sound a).join (c n)

/-- **The 5 does not protect against every group**: twelve h close together halt the machine on the list 5, 3. -/
theorem twelve_halt : Wd (lone [0, 1, 0, 0, 0, 1, 2, 0, 0, 0, 2, 4]) [5, 3] none := by
  have h : (match runW 200 (lone [0, 1, 0, 0, 0, 1, 2, 0, 0, 0, 2, 3]) [5, 3] with
      | none => false
      | some L => decide (run 200 .s L = some none)) = true := by decide +kernel
  split at h
  · cases h
  · rename_i L hL
    have b : Wd [.s] L none := .inl ⟨run_sound (of_decide_eq_true h), rfl⟩
    exact (runW_sound hL).join b

/-- Usual blocks with a 5 next to the leftmost 3. -/
def rowList : List Node :=
  [.five, .six, .pair, .five, .five, .pair, .five, .pair, .six, .five, .five, .six, .five, .pair,
   .pair, .six, .pair, .five, .five, .six, .five, .five, .pair, .six, .pair, .five]

/-- **Two s between the h are not enough either**: a row of 27 h, each followed by two or more s, halts the machine on a
list of 26 usual blocks with the 5. -/
theorem row_halt :
    Wd (lone [2, 3, 3, 3, 3, 3, 2, 3, 2, 3, 2, 2, 2, 2, 2, 2, 4, 3, 4, 4, 2, 3, 2, 2, 4, 3, 3])
      (usual rowList) none := by
  have h : (match runW 200
        (lone [2, 3, 3, 3, 3, 3, 2, 3, 2, 3, 2, 2, 2, 2, 2, 2, 4, 3, 4, 4, 2, 3, 2, 2, 4, 3, 2])
        (usual rowList) with
      | none => false
      | some L => decide (run 200 .s L = some none)) = true := by decide +kernel
  split at h
  · cases h
  · rename_i L hL
    have b : Wd [.s] L none := .inl ⟨run_sound (of_decide_eq_true h), rfl⟩
    exact (runW_sound hL).join b

end H45336
