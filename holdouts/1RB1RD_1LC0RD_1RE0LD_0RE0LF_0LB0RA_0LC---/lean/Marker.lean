import Reads

/-!
# Reads of the tail, and the marker-run doubling law

A *read* starts with D on the first cell of the tail and `0 1 0` on the three cells to its left, and ends with the head
on the first of those three cells, about to step left of them, in state B or F; that cell holds 0, the next one 0 and
the third `b` (`Read T T' q b`).  Digit tails end `B> 0 0 0` or `F> 0 0 0` (`DRead`), tails that start with the
marker `0101` end `B> 0 0 1` (`MRead`).

`doubling`: if `T` turns into `T'` in `2^k` reads, then one read of `(0101)^(k+1) T` turns it into
`(0101)^(k+1) T'`.  `carry_run` does the same for a carry over n+1 twos (001) that reaches the run.
`read_total` and `mread_total`: every tail made of the digits 000, 101, 001, 100 and markers, followed by blank tape,
is read to a tail of the same kind with the same number of markers; no read halts or runs forever.
-/

namespace H149024

open TM

/-- One read of the tail `T` turns it into `T'` and ends with `q` on a 0, a 0 and `b` (the three cells left of the tail). -/
def Read (T T' : Tape) (q : St) (b : Bool) : Prop :=
  ∀ L : Tape, ∃ n, steps n ⟨cons false (cons true (cons false L)), T, .D⟩ =
    some ⟨L, cons false (cons false (cons b T')), q⟩

/-- A read of a tail that starts with a digit. -/
def DRead (T T' : Tape) : Prop := Read T T' .B false ∨ Read T T' .F false

/-- A read of a tail that starts with a marker. -/
def MRead (T T' : Tape) : Prop := Read T T' .B true

/-- The marker 0101 in front of a tape. -/
abbrev mk (T : Tape) : Tape := cons false (cons true (cons false (cons true T)))

/-- A run of `k` markers. -/
def mks : Nat → Tape → Tape
  | 0, T => T
  | k + 1, T => mk (mks k T)

/-- n twos (001) in front of a tape. -/
abbrev twos (n : Nat) (T : Tape) : Tape := rep n [false, false, true] T

/-- n zeros (000) in front of a tape. -/
abbrev zeros (n : Nat) (T : Tape) : Tape := rep n [false, false, false] T

theorem marker_base {T T' : Tape} (h : DRead T T') : MRead (mk T) (mk T') := by
  intro L
  have h0 := mk_first L T
  rcases h with h | h
  · obtain ⟨n, h1⟩ := h (cons false (cons false (cons true (cons false L))))
    exact ⟨_, steps_seq trans h0 (steps_seq trans h1 (glue_base_B L T'))⟩
  · obtain ⟨n, h1⟩ := h (cons false (cons false (cons true (cons false L))))
    exact ⟨_, steps_seq trans h0 (steps_seq trans h1 (glue_base_F L T'))⟩

theorem marker_step {T T₁ T₂ : Tape} (h₁ : MRead T T₁) (h₂ : MRead T₁ T₂) : MRead (mk T) (mk T₂) := by
  intro L
  obtain ⟨n₁, e₁⟩ := h₁ (cons false (cons false (cons true (cons false L))))
  obtain ⟨n₂, e₂⟩ := h₂ (cons true (cons false (cons true (cons false L))))
  exact ⟨_, steps_seq trans (mk_first L T) (steps_seq trans e₁ (steps_seq trans (glue_again L T₁)
    (steps_seq trans e₂ (glue_last L T₂))))⟩

/-- A carry over n+1 twos into a marker followed by a digit tail: the twos become n zeros and a one. -/
theorem carry_digit (n : Nat) {T T' : Tape} (h : DRead T T') :
    Read (twos n (cons false (cons false (cons true (mk T)))))
      (zeros n (cons true (cons false (cons true (mk T'))))) .F false := by
  intro L
  have h0 := mk_in n L T
  rcases h with h | h
  · obtain ⟨m, h1⟩ := h (cons false (cons false (cons true (cons false (cons true (rep n [true, false, true] (cons true (cons false L))))))))
    exact ⟨_, steps_seq trans h0 (steps_seq trans h1 (glue_carry_B n L T'))⟩
  · obtain ⟨m, h1⟩ := h (cons false (cons false (cons true (cons false (cons true (rep n [true, false, true] (cons true (cons false L))))))))
    exact ⟨_, steps_seq trans h0 (steps_seq trans h1 (glue_carry_F n L T'))⟩

/-- A carry over n+1 twos into a marker followed by a tail that starts with a marker: two inner reads. -/
theorem carry_marker (n : Nat) {T T₁ T₂ : Tape} (h₁ : MRead T T₁) (h₂ : MRead T₁ T₂) :
    Read (twos n (cons false (cons false (cons true (mk T)))))
      (zeros n (cons true (cons false (cons true (mk T₂))))) .F false := by
  intro L
  obtain ⟨m₁, e₁⟩ := h₁ (cons false (cons false (cons true (cons false (cons true (rep n [true, false, true] (cons true (cons false L))))))))
  obtain ⟨m₂, e₂⟩ := h₂ (cons true (cons false (cons true (cons false (cons true (rep n [true, false, true] (cons true (cons false L))))))))
  exact ⟨_, steps_seq trans (mk_in n L T) (steps_seq trans e₁ (steps_seq trans (glue_carry_again n L T₁)
    (steps_seq trans e₂ (glue_carry_last n L T₂))))⟩

/-- `m` reads of digit tails in a row. -/
inductive DIter : Nat → Tape → Tape → Prop
  | zero (T : Tape) : DIter 0 T T
  | succ {m : Nat} {T T₁ T₂ : Tape} : DRead T T₁ → DIter m T₁ T₂ → DIter (m + 1) T T₂

theorem DIter.split : ∀ (a : Nat) {b : Nat} {T T' : Tape}, DIter (a + b) T T' → ∃ T₁, DIter a T T₁ ∧ DIter b T₁ T'
  | 0, b, T, T', h => ⟨T, .zero T, by simpa using h⟩
  | a + 1, b, T, T', h => by
    rw [show a + 1 + b = (a + b) + 1 by omega] at h
    cases h with
    | succ h₁ h₂ =>
      obtain ⟨T₂, hA, hB⟩ := DIter.split a h₂
      exact ⟨T₂, .succ h₁ hA, hB⟩

theorem DIter.join : ∀ {a b : Nat} {T T₁ T' : Tape}, DIter a T T₁ → DIter b T₁ T' → DIter (a + b) T T'
  | _, _, _, _, _, .zero _, h => by simpa using h
  | _, _, _, _, _, .succ h₁ h₂, h => by
    rw [show ∀ x y : Nat, x + 1 + y = (x + y) + 1 from fun _ _ => by omega]
    exact .succ h₁ (DIter.join h₂ h)

/-- The doubling law: one read of k+1 markers followed by `T` is 2^k reads of `T`. -/
theorem doubling : ∀ (k : Nat) {T T' : Tape}, DIter (2 ^ k) T T' → MRead (mks (k + 1) T) (mks (k + 1) T')
  | 0, T, T', h => by
    cases h with
    | succ h₁ h₂ => cases h₂; exact marker_base h₁
  | k + 1, T, T', h => by
    rw [show 2 ^ (k + 1) = 2 ^ k + 2 ^ k by rw [Nat.pow_succ]; omega] at h
    obtain ⟨T₁, hA, hB⟩ := DIter.split _ h
    exact marker_step (doubling k hA) (doubling k hB)

/-- A carry over n+1 twos into k+1 markers: the twos become n zeros and a one, and the tail behind the markers gets
2^k reads. -/
theorem carry_run (n : Nat) : ∀ (k : Nat) {T T' : Tape}, DIter (2 ^ k) T T' →
    Read (twos n (cons false (cons false (cons true (mks (k + 1) T)))))
      (zeros n (cons true (cons false (cons true (mks (k + 1) T'))))) .F false
  | 0, T, T', h => by
    cases h with
    | succ h₁ h₂ => cases h₂; exact carry_digit n h₁
  | k + 1, T, T', h => by
    rw [show 2 ^ (k + 1) = 2 ^ k + 2 ^ k by rw [Nat.pow_succ]; omega] at h
    obtain ⟨T₁, hA, hB⟩ := DIter.split _ h
    exact carry_marker n (doubling k hA) (doubling k hB)


/-! ## Every tail is read to a tail -/

/-- The symbols of a tail: the digits zero (000), one (101), two (001), hole (100), and the marker (0101). -/
inductive Sym where
  | z | o | t | h | m
  deriving DecidableEq

/-- The cells of a symbol. -/
def Sym.cells : Sym → List Bool
  | .z => [false, false, false]
  | .o => [true, false, true]
  | .t => [false, false, true]
  | .h => [true, false, false]
  | .m => [false, true, false, true]

/-- A tail followed by blank tape. -/
def tl : List Sym → Tape
  | [] => blank
  | s :: w => app s.cells (tl w)

/-- The number of markers. -/
def nmk : List Sym → Nat
  | [] => 0
  | s :: w => (if s = .m then 1 else 0) + nmk w

/-- The tail starts with a digit (or is empty, which reads as zeros). -/
def DLed : List Sym → Prop
  | [] => True
  | s :: _ => s ≠ .m

theorem tl_twos (n : Nat) (x : List Sym) : tl (List.replicate n .t ++ x) = twos n (tl x) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, List.cons_append, tl, ih]; rfl

theorem tl_zeros (n : Nat) (x : List Sym) : tl (List.replicate n .z ++ x) = zeros n (tl x) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, List.cons_append, tl, ih]; rfl

theorem tl_mks (k : Nat) (x : List Sym) : tl (List.replicate k .m ++ x) = mks k (tl x) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [List.replicate_succ, List.cons_append, tl, ih]; rfl

theorem nmk_append (x y : List Sym) : nmk (x ++ y) = nmk x + nmk y := by
  induction x with
  | nil => simp [nmk]
  | cons s x ih => simp only [List.cons_append, nmk, ih]; omega

theorem nmk_replicate (n : Nat) (s : Sym) : nmk (List.replicate n s) = if s = .m then n else 0 := by
  induction n with
  | zero => simp [nmk]
  | succ n ih => simp only [List.replicate_succ, nmk, ih]; split <;> omega

theorem blank_eq : blank = cons false (cons false (cons false blank)) := by
  simp only [cons_false_blank]

/-- A word splits into a run of the symbol `s` and a rest that does not start with `s`. -/
theorem split_run (s : Sym) : ∀ w : List Sym, ∃ n r, w = List.replicate n s ++ r ∧ ∀ r', r ≠ s :: r'
  | [] => ⟨0, [], rfl, fun _ h => nomatch h⟩
  | x :: w => by
    by_cases hx : x = s
    · obtain ⟨n, r, e, hr⟩ := split_run s w
      exact ⟨n + 1, r, by simp [e, hx, List.replicate_succ], hr⟩
    · exact ⟨0, x :: w, rfl, fun r' h => hx (List.cons.inj h).1⟩

theorem dled_zeros (n : Nat) (s : Sym) (x : List Sym) (hs : s ≠ .m) : DLed (List.replicate n .z ++ s :: x) := by
  cases n with
  | zero => exact hs
  | succ n => simp [List.replicate_succ, DLed]

/-- Reads in a row, from one read per tail. -/
theorem iter_total {c : Nat}
    (H : ∀ w, nmk w ≤ c → DLed w → ∃ w', DRead (tl w) (tl w') ∧ nmk w' = nmk w ∧ DLed w') :
    ∀ (k : Nat) w, nmk w ≤ c → DLed w → ∃ w', DIter k (tl w) (tl w') ∧ nmk w' = nmk w ∧ DLed w'
  | 0, w, _, hd => ⟨w, .zero _, rfl, hd⟩
  | k + 1, w, hc, hd => by
    obtain ⟨w₁, h₁, e₁, d₁⟩ := H w hc hd
    obtain ⟨w₂, h₂, e₂, d₂⟩ := iter_total H k w₁ (by omega) d₁
    exact ⟨w₂, .succ h₁ h₂, by omega, d₂⟩

/-- One read of a digit-led tail, given that the tails behind its markers can be read as often as needed. -/
theorem read_step (c : Nat)
    (It : ∀ (k : Nat) w, nmk w + 1 ≤ c → DLed w → ∃ w', DIter k (tl w) (tl w') ∧ nmk w' = nmk w ∧ DLed w') :
    ∀ w, nmk w ≤ c → DLed w → ∃ w', DRead (tl w) (tl w') ∧ nmk w' = nmk w ∧ DLed w'
  | [], _, _ => by
    refine ⟨[.o], Or.inr fun L => ⟨13, ?_⟩, rfl, by simp [DLed]⟩
    have h := read_zero L blank
    rw [← blank_eq] at h
    exact h
  | .z :: r, _, _ => ⟨.o :: r, Or.inr fun L => ⟨_, read_zero L (tl r)⟩, by simp [nmk], by simp [DLed]⟩
  | .o :: r, _, _ => ⟨.t :: r, Or.inl fun L => ⟨_, read_one L (tl r)⟩, by simp [nmk], by simp [DLed]⟩
  | .h :: r, _, _ => ⟨.z :: r, Or.inl fun L => ⟨_, read_hole L (tl r)⟩, by simp [nmk], by simp [DLed]⟩
  | .m :: r, _, hd => absurd rfl hd
  | .t :: r, hc, _ => by
    obtain ⟨n, r1, e, hr⟩ := split_run .t r
    have key : tl (.t :: r) = twos n (cons false (cons false (cons true (tl r1)))) := by
      rw [e]
      show app [false, false, true] (tl (List.replicate n .t ++ r1)) = _
      rw [tl_twos]
      exact (rep_app_comm n [false, false, true] (tl r1)).symm
    have hn : nmk (.t :: r) = nmk r1 := by
      simp only [nmk, e, nmk_append, nmk_replicate]; simp
    rw [key, hn]
    match r1, hr with
    | [], _ =>
      refine ⟨List.replicate n .z ++ [.z, .o], Or.inr fun L => ?_, ?_, dled_zeros _ _ _ (by decide)⟩
      · have h := read_carry_zero n L blank
        rw [← blank_eq] at h
        rw [tl_zeros]; exact ⟨_, h⟩
      · simp [nmk_append, nmk_replicate, nmk]
    | .z :: r2, _ =>
      refine ⟨List.replicate n .z ++ .z :: .o :: r2, Or.inr fun L => ?_, ?_, dled_zeros _ _ _ (by decide)⟩
      · rw [tl_zeros]; exact ⟨_, read_carry_zero n L (tl r2)⟩
      · simp [nmk_append, nmk_replicate, nmk]
    | .o :: r2, _ =>
      refine ⟨List.replicate n .z ++ .h :: .t :: r2, Or.inr fun L => ?_, ?_, dled_zeros _ _ _ (by decide)⟩
      · rw [tl_zeros]; exact ⟨_, read_carry_one n L (tl r2)⟩
      · simp [nmk_append, nmk_replicate, nmk]
    | .h :: r2, _ =>
      refine ⟨List.replicate n .z ++ .h :: .z :: r2, Or.inr fun L => ?_, ?_, dled_zeros _ _ _ (by decide)⟩
      · rw [tl_zeros]; exact ⟨_, read_carry_hole n L (tl r2)⟩
      · simp [nmk_append, nmk_replicate, nmk]
    | .t :: r2, hr => exact absurd rfl (hr r2)
    | .m :: r2, _ =>
      obtain ⟨k, r3, e2, hr3⟩ := split_run .m r2
      have hm : nmk (.m :: r2) = k + 1 + nmk r3 := by
        simp only [nmk, e2, nmk_append, nmk_replicate]; simp; omega
      have d3 : DLed r3 := by
        match r3, hr3 with
        | [], _ => trivial
        | s :: r', h => exact fun hs => h r' (by rw [hs])
      have hc' : nmk r3 + 1 ≤ c := by rw [hn, hm] at hc; omega
      obtain ⟨r4, h4, e4, _⟩ := It (2 ^ k) r3 hc' d3
      have key2 : tl (.m :: r2) = mks (k + 1) (tl r3) := by
        rw [e2]
        show app _ (tl (List.replicate k .m ++ r3)) = _
        rw [tl_mks]; rfl
      refine ⟨List.replicate n .z ++ .o :: .m :: (List.replicate k .m ++ r4), Or.inr fun L => ?_, ?_,
        dled_zeros _ _ _ (by decide)⟩
      · have h := carry_run n k h4 L
        rw [tl_zeros]
        show ∃ x, steps x _ = some ⟨L, _, _⟩
        rw [show tl (.o :: .m :: (List.replicate k .m ++ r4)) = cons true (cons false (cons true (mks (k + 1) (tl r4)))) by
          show app _ (app _ (tl (List.replicate k .m ++ r4))) = _
          rw [tl_mks]; rfl]
        rw [show cons false (cons false (cons true (tl (.m :: r2)))) = cons false (cons false (cons true (mks (k + 1) (tl r3)))) by
          rw [key2]]
        exact h
      · rw [hm]; simp [nmk_append, nmk_replicate, nmk, e4]; omega

/-- Every read of a tail that starts with a digit ends, in the form `B> 0 0 0` or `F> 0 0 0`, with a tail of the
same kind and the same number of markers. -/
theorem read_total : ∀ (c : Nat) (w : List Sym), nmk w ≤ c → DLed w →
    ∃ w', DRead (tl w) (tl w') ∧ nmk w' = nmk w ∧ DLed w' := by
  intro c
  induction c with
  | zero => exact read_step 0 (fun _ _ h _ => absurd h (by omega))
  | succ c ih => exact read_step (c + 1) (fun k w h d => iter_total ih k w (by omega) d)

/-- Every read of a tail that starts with k+1 markers ends in the form `B> 0 0 1`: the tail behind the markers gets
2^k reads. -/
theorem mread_total (k : Nat) (w : List Sym) (hd : DLed w) :
    ∃ w', MRead (tl (List.replicate (k + 1) .m ++ w)) (tl (List.replicate (k + 1) .m ++ w')) ∧ nmk w' = nmk w ∧ DLed w' := by
  obtain ⟨w', h, e, d⟩ := iter_total (fun w h d => read_total _ w h d) (2 ^ k) w (Nat.le_refl _) hd
  refine ⟨w', ?_, e, d⟩
  rw [tl_mks, tl_mks]
  exact doubling k h

end H149024
