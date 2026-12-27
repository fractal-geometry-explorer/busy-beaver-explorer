import Epochs

/-!
# Every counter epoch is halt-free until it ends

`Epochs.lean` gives two automata and a closed set of abstract configurations with exits, computed from the run after
`2 * 10^8` steps and checked by compiled evaluation (`native_decide`).  Here:

* `epoch_exit`: from any configuration of the set, a halt comes only after an exit;
* `round_start_mem`: every round start of the counter's shape is in the set (or an exit): state B on a 0, on the
  left a blank stretch of 20 or more 0s (or blank tape), on the right odd blocks of 1s separated by single 0s and
  then a last block of an even length of 4 or more;
* `epoch_needs_end`: so from such a round start, the machine can halt only after the head has come to the last
  block (at most two blocks of 1s right of the head cell) or to a blank stretch on its left (a left exit).

The first epoch starts at step `2 * 10^8` (`halts_needs_exit`); the inner counters that the counter engine
(`py/units.py`) finds after its first top-level overflow start from round starts of this shape too.
-/

namespace H130302.Epochs

open TM TM.DfaPair

theorem epoch_checked : epochCert = true := by native_decide

attribute [local irreducible] epochTable leftAuto rightAuto pairs exitLTab exitRTab

/-- The closedness part of the test, for any machine. -/
theorem runX_closed {Q : Type} {δ : Q → Bool → Option (Bool × Dir × Q)} {L R : Dfa} {qs : List Q} {idx : Q → Nat}
    {exit : Q → Bool → Nat → Nat → Bool} {q : Q} {n : Nat} {also : (Q → Bool → Nat → Nat → Bool) → Bool}
    {T : ByteArray} (H : runX δ L R qs idx exit q n also T = true) :
    closedX δ L R (fun k => L.predTable.getD k []) (fun k => R.predTable.getD k []) (memT T L R idx) exit qs = true := by
  unfold runX at H
  cases hc : TM.fsteps δ n (FCfg.blank q) with
  | none => rw [hc] at H; cases H
  | some c => rw [hc] at H; simp only [Bool.and_eq_true] at H; exact H.1.2

/-- The set of the table, closed up to its exits, and the round starts in it. -/
theorem closed_and_starts :
    closedX trans leftAuto rightAuto (fun k => leftAuto.predTable.getD k []) (fun k => rightAuto.predTable.getD k [])
      (memT epochTable leftAuto rightAuto num) exit [.A, .B, .C, .D, .E, .F] = true ∧
    starts (memT epochTable leftAuto rightAuto num) = true :=
  ⟨runX_closed epoch_checked, runX_also epoch_checked⟩

theorem left_ok : leftAuto.ok = true := (runX_ok epoch_checked).1
theorem right_ok : rightAuto.ok = true := (runX_ok epoch_checked).2

abbrev mem := memT epochTable leftAuto rightAuto num

/-- From a configuration of the set, a halt comes only after an exit. -/
theorem epoch_exit {c : Config} (hc : Inv leftAuto rightAuto mem c) (h : Halts trans c) :
    ∃ n c', steps n c = some c' ∧ Exit leftAuto rightAuto mem exit c' :=
  halts_exit (by intro s; cases s <;> simp) closed_and_starts.1 hc h

/-- If the machine halts from blank tape, its run passes through an exit after step `2 * 10^8`. -/
theorem halts_needs_exit (h : HaltsFromBlank) :
    ∃ m c, 200000000 ≤ m ∧ steps m init = some c ∧ Exit leftAuto rightAuto mem exit c :=
  runX_exit (by intro s; cases s <;> simp) epoch_checked h

/-! ## Blocks right of the head at a right exit -/

/-- The number of blocks of 1s in a half tape (nearest cell first). -/
def blocks : List Bool → Nat
  | [] => 0
  | true :: w => (if w.headD false then 0 else 1) + blocks w
  | false :: w => blocks w

theorem blocks_checked : blocksOk = true := by native_decide

theorem step_spec (q : Nat) (hq : q < rightAuto.n) (b : Bool) : stepOk q b = true := by
  have h := blocks_checked
  simp only [blocksOk, Bool.and_eq_true] at h
  have h2 := allBelow_spec h.2 q hq
  simp only [Bool.and_eq_true] at h2
  cases b
  · exact h2.1
  · exact h2.2

theorem first_zero : first 0 = 0 := by
  have h := blocks_checked
  simp only [blocksOk, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1

theorem nb_zero : nb 0 = 0 := by
  have h := blocks_checked
  simp only [blocksOk, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.2

theorem first_spec : ∀ w : List Bool, first (rightAuto.cls w) ≠ 2 → first (rightAuto.cls w) = (w.headD false).toNat
  | [], _ => by simp [Dfa.cls, first_zero]
  | b :: w, h => by
    have h1 := step_spec _ (cls_lt right_ok w) b
    simp only [stepOk, Bool.and_eq_true] at h1
    replace h1 := h1.1.1
    simp only [Dfa.cls] at h ⊢
    simp only [Bool.or_eq_true, beq_iff_eq] at h1
    rcases h1 with h1 | h1
    · exact absurd h1 h
    · simpa using h1

theorem blocks_le : ∀ w : List Bool, nb (rightAuto.cls w) < 255 → blocks w ≤ nb (rightAuto.cls w)
  | [], _ => by simp [blocks, Dfa.cls, nb_zero]
  | b :: w, h => by
    have h2 := step_spec _ (cls_lt right_ok w) b
    simp only [stepOk, Bool.and_eq_true] at h2
    replace h2 := h2.1.2
    simp only [Dfa.cls] at h ⊢
    simp only [h, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne,
      ne_eq] at h2
    obtain ⟨⟨h3, h4⟩, h5⟩ := h2
    have ih := blocks_le w h3
    have hf := first_spec w h4
    cases b <;> cases hw : w.headD false <;> simp_all [blocks] <;> omega

/-- A right exit has at most two blocks of 1s right of the head cell. -/
theorem right_exit_blocks {t : Tape} {qr : Nat} (hr : Is rightAuto t qr) (he : exitRTab.getD qr false = true) :
    ∃ w, t = app w blank ∧ blocks w ≤ 2 := by
  obtain ⟨w, hw, hq⟩ := hr
  refine ⟨w, hw, ?_⟩
  have h3 := step_spec qr (hq ▸ cls_lt right_ok w) false
  simp only [stepOk, Bool.and_eq_true] at h3
  replace h3 := h3.2
  simp only [he, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h3
  have := blocks_le w (by rw [hq]; omega)
  rw [hq] at this
  omega

/-! ## Round starts -/

/-- The cells of odd blocks `bs` separated by single 0s, then the last block of `e` cells (nearest cell first). -/
def blockCells : List Nat → Nat → List Bool
  | [], e => List.replicate e true
  | b :: bs, e => List.replicate b true ++ false :: blockCells bs e

theorem cls_append (A : Dfa) (u v : List Bool) : A.cls (u ++ v) = A.go (A.cls v) u := by
  induction u with
  | nil => rfl
  | cons b u ih => simp [Dfa.cls, Dfa.go, ih]

theorem shape_checked : (shapeAuto.next 0 true == 1 && shapeAuto.next 1 true == 2 && shapeAuto.next 2 true == 3 &&
    shapeAuto.next 3 true == 4 && shapeAuto.next 4 true == 5 && shapeAuto.next 5 true == 4 &&
    shapeAuto.next 4 false == 6 && shapeAuto.next 6 true == 7 && shapeAuto.next 7 true == 8 &&
    shapeAuto.next 8 true == 7 && shapeAuto.next 7 false == 6) = true := by native_decide

theorem shape_next : shapeAuto.next 0 true = 1 ∧ shapeAuto.next 1 true = 2 ∧ shapeAuto.next 2 true = 3 ∧
    shapeAuto.next 3 true = 4 ∧ shapeAuto.next 4 true = 5 ∧ shapeAuto.next 5 true = 4 ∧
    shapeAuto.next 4 false = 6 ∧ shapeAuto.next 6 true = 7 ∧ shapeAuto.next 7 true = 8 ∧
    shapeAuto.next 8 true = 7 ∧ shapeAuto.next 7 false = 6 := by
  have h := shape_checked
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩, h'⟩, i⟩, j⟩, k⟩ := h
  exact ⟨a, b, c, d, e, f, g, h', i, j, k⟩

/-- Ones after a valid part: an odd number leads to state 7. -/
theorem shape_ones (v : List Bool) (hv : shapeAuto.cls v = 6) :
    ∀ n, shapeAuto.cls (List.replicate n true ++ v) = if n = 0 then 6 else if n % 2 = 1 then 7 else 8
  | 0 => by simpa using hv
  | n + 1 => by
    rw [List.replicate_succ, List.cons_append, Dfa.cls, shape_ones v hv n]
    obtain ⟨-, -, -, -, -, -, -, h6, h7, h8, -⟩ := shape_next
    rcases n with _ | n
    · simpa using h6
    · by_cases h : (n + 1) % 2 = 1
      · simp [h, show (n + 1 + 1) % 2 = 0 by omega, h7]
      · simp [h, show (n + 1 + 1) % 2 = 1 by omega, h8]

/-- The last block, of e cells. -/
theorem shape_last : ∀ e, 4 ≤ e → shapeAuto.cls (List.replicate e true) = if e % 2 = 0 then 4 else 5
  | 4, _ => by
    obtain ⟨h0, h1, h2, h3, -⟩ := shape_next
    simp [List.replicate, Dfa.cls, h0, h1, h2, h3]
  | e + 5, _ => by
    rw [List.replicate_succ, Dfa.cls, shape_last (e + 4) (by omega)]
    obtain ⟨-, -, -, -, h4, h5, -⟩ := shape_next
    by_cases h : (e + 4) % 2 = 0
    · simp [h, show (e + 5) % 2 = 1 by omega, h4]
    · simp [h, show (e + 5) % 2 = 0 by omega, h5]

theorem shape_blocks (e : Nat) (he : e % 2 = 0 ∧ 4 ≤ e) :
    ∀ bs : List Nat, bs ≠ [] → (∀ b ∈ bs, b % 2 = 1) → shapeAuto.cls (blockCells bs e) = 7
  | [], h, _ => absurd rfl h
  | b :: bs, _, hb => by
    have hz : shapeAuto.cls (false :: blockCells bs e) = 6 := by
      cases bs with
      | nil =>
        simp only [blockCells, Dfa.cls]
        rw [shape_last e he.2, if_pos he.1]
        exact shape_next.2.2.2.2.2.2.1
      | cons b' bs' =>
        simp only [Dfa.cls]
        rw [shape_blocks e he (b' :: bs') (by simp) (fun x hx => hb x (List.mem_cons_of_mem _ hx))]
        exact shape_next.2.2.2.2.2.2.2.2.2.2
    have hb1 := hb b (List.mem_cons_self ..)
    simp only [blockCells]
    rw [shape_ones _ hz b]
    simp [show b ≠ 0 by omega, hb1]

/-- Every half tape lands in the pairs. -/
theorem pairs_cls (hP : pairsOk = true) : ∀ w, (rightAuto.cls w, shapeAuto.cls w) ∈ pairs
  | [] => by
    simp only [pairsOk, Bool.and_eq_true, List.contains_iff_mem] at hP
    exact hP.1
  | b :: w => by
    have ih := pairs_cls hP w
    simp only [pairsOk, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hP
    have := hP.2 _ ih
    cases b
    · exact this false (by simp)
    · exact this true (by simp)

theorem pairs_checked : pairsOk = true := by native_decide

theorem zeros_checked : zerosOk = true := by native_decide

theorem cls_zeros (u : List Bool) : ∀ z, leftAuto.cls (List.replicate z false ++ u) =
    Nat.repeat (fun x => leftAuto.next x false) z (leftAuto.cls u)
  | 0 => rfl
  | z + 1 => by
    rw [List.replicate_succ, List.cons_append, Dfa.cls, cls_zeros u z]
    rfl

theorem repeat_zero : ∀ z, Nat.repeat (fun x => leftAuto.next x false) z 0 = 0
  | 0 => rfl
  | z + 1 => by
    have h := zeros_checked
    simp only [zerosOk, Bool.and_eq_true, beq_iff_eq] at h
    show leftAuto.next (Nat.repeat (fun x => leftAuto.next x false) z 0) false = 0
    rw [repeat_zero z]
    exact h.1

/-- A blank stretch of 20 or more 0s brings the left automaton to its blank state, whatever lies beyond. -/
theorem stretch_cls (u : List Bool) (z : Nat) (hz : 20 ≤ z) : leftAuto.cls (List.replicate z false ++ u) = 0 := by
  have h := zeros_checked
  simp only [zerosOk, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨k, rfl⟩ : ∃ k, z = k + 20 := ⟨z - 20, by omega⟩
  have hrep : ∀ (f : Nat → Nat) (n m a : Nat), Nat.repeat f (n + m) a = Nat.repeat f n (Nat.repeat f m a) := by
    intro f n m a
    induction n with
    | zero => simp [Nat.repeat]
    | succ n ih => rw [show n + 1 + m = (n + m) + 1 by omega]; simp only [Nat.repeat, ih]
  rw [cls_zeros u (k + 20), hrep]
  have h20 := allBelow_spec h.2 _ (cls_lt left_ok u)
  simp only [beq_iff_eq] at h20
  rw [h20, repeat_zero]

/-- A round start of the counter's shape is in the set, or its right half tape is a right exit. -/
theorem round_start_mem (u : List Bool) (z : Nat) (hz : 20 ≤ z) (bs : List Nat) (hbs : bs ≠ [])
    (hb : ∀ b ∈ bs, b % 2 = 1) (e : Nat) (he : e % 2 = 0 ∧ 4 ≤ e) :
    Inv leftAuto rightAuto mem
        (⟨app (List.replicate z false ++ u) blank, cons false (app (blockCells bs e) blank), .B⟩ : Config) ∨
      exitRTab.getD (rightAuto.cls (blockCells bs e)) false = true := by
  have hs := closed_and_starts.2
  have hp := pairs_cls pairs_checked (blockCells bs e)
  rw [shape_blocks e he bs hbs hb] at hp
  simp only [starts, List.all_eq_true] at hs
  have h1 := hs _ hp
  simp only [bne_self_eq_false, Bool.false_or, Bool.or_eq_true] at h1
  rcases h1 with h1 | h1
  · exact .inl ⟨0, _, ⟨_, rfl, stretch_cls u z hz⟩, ⟨_, rfl, rfl⟩, h1⟩
  · exact .inr h1

/-- From a round start of the counter's shape, the machine can halt only after the head has come to the last
block (at most two blocks of 1s right of the head cell) or to a left exit (a blank stretch). -/
theorem epoch_needs_end (u : List Bool) (z : Nat) (hz : 20 ≤ z) (bs : List Nat) (hbs : bs ≠ [])
    (hb : ∀ b ∈ bs, b % 2 = 1) (e : Nat) (he : e % 2 = 0 ∧ 4 ≤ e)
    (h : Halts trans (⟨app (List.replicate z false ++ u) blank, cons false (app (blockCells bs e) blank), .B⟩ : Config)) :
    ∃ n c', steps n ⟨app (List.replicate z false ++ u) blank, cons false (app (blockCells bs e) blank), .B⟩ = some c' ∧
      ((∃ ql, Is leftAuto c'.l ql ∧ exitLTab.getD ql false = true) ∨ (∃ w, tail c'.r = app w blank ∧ blocks w ≤ 2)) := by
  have key : ∀ c' : Config, Exit leftAuto rightAuto mem exit c' →
      (∃ ql, Is leftAuto c'.l ql ∧ exitLTab.getD ql false = true) ∨ (∃ w, tail c'.r = app w blank ∧ blocks w ≤ 2) := by
    rintro c' ⟨ql, qr, hl, hr, _, hx⟩
    simp only [exit, Bool.or_eq_true] at hx
    rcases hx with hx | hx
    · exact .inl ⟨ql, hl, hx⟩
    · exact .inr (right_exit_blocks hr hx)
  rcases round_start_mem u z hz bs hbs hb e he with hi | hx
  · obtain ⟨n, c', h1, h2⟩ := epoch_exit hi h
    exact ⟨n, c', h1, key c' h2⟩
  · exact ⟨0, _, rfl, .inr (right_exit_blocks ⟨_, rfl, rfl⟩ hx)⟩

#print axioms epoch_needs_end
#print axioms halts_needs_exit

end H130302.Epochs
