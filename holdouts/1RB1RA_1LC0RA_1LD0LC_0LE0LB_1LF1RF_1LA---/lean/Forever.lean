import Cycle32Glue
import ReturnData

/-! For the mirror image (`Mirror.lean`): left and right are exchanged. -/

/-! # The 32-sweep cycle never stops, whatever the tape beyond, unless the ray is lost

`Cycle32Glue.lean` proves the cycle provided each of its 37 arrivals at the far tape is answered by the leftward ray or not
at all.  Here that is proved for every far tape: `ReturnData.lean` lists what can come back from a tape of which only the
first cells are known (table `T`, right for every tape by `sound`) and, for each arrival and each parity of the number of
pairs `10` before the far tape, how many pairs can have been used up by then, by the first cells of the tape behind them
(table `P`; the numbers are 14 plus the change so far).  The cycle adds 12 pairs and the arrivals use up as many at most in
the long run, so 17 pairs are enough for ever. -/

namespace H25733m

open TM

def st (b : Bool) : St := if b then .D else .C
def odd (n : Nat) : Bool := n % 2 == 1

/-- C and D take turns over n pairs. -/
def far : Nat → St → St
  | 0, q => q
  | n + 1, .C => far n .D
  | n + 1, _ => far n .C

/-- State of the ray, arrival by arrival, if no pair stands before the far tape; true is D. -/
def ent : Nat → Bool
  | 2 | 8 | 12 | 15 | 16 | 17 | 19 | 20 | 22 | 23 | 25 | 26 | 28 | 29 | 31 | 32 | 33 => true
  | _ => false

/-- Pairs the low part adds after arrival i. -/
def add (i : Nat) : Nat := if i == 36 then 12 else 0

theorem far_st (k : Nat) : ∀ b, far k (st b) = st (b ^^ odd k) := by
  induction k with
  | zero => intro b; cases b <;> rfl
  | succ k ih =>
    intro b
    have e : odd (k + 1) = !odd k := by
      unfold odd
      rcases Nat.mod_two_eq_zero_or_one k with h | h
      · rw [h, show (k + 1) % 2 = 1 by omega]; rfl
      · rw [h, show (k + 1) % 2 = 0 by omega]; rfl
    have h : far (k + 1) (st b) = far k (st !b) := by cases b <;> rfl
    rw [h, ih, e]
    cases b <;> cases odd k <;> rfl

/-- Going right over n pairs. -/
theorem cross_far (n : Nat) (b : Bool) (L X : Tape) :
    Reach ⟨L, rep n [true, false] X, st b⟩ ⟨rep n [true, false] L, X, far n (st b)⟩ := by
  induction n generalizing b L with
  | zero => exact .inl ⟨0, rfl⟩
  | succ n ih =>
    rw [← rep_app_comm n [true, false] L]
    cases b
    · exact Reach.trans (.inl ⟨2, rfl⟩) (ih true _)
    · exact Reach.trans (.inl ⟨2, rfl⟩) (ih false _)

/-- Going left over n pairs. -/
theorem wave (n : Nat) (L X : Tape) :
    Reach ⟨rep n [true, false] L, cons false (cons false X), .A⟩
      ⟨L, cons false (cons false (rep n [true, false] X)), .A⟩ := by
  induction n generalizing X with
  | zero => exact .inl ⟨0, rfl⟩
  | succ n ih =>
    rw [← rep_app_comm n [true, false] X]
    exact Reach.trans (.inl ⟨2, rfl⟩) (ih _)

/-! ## The game on the first cells -/

/-- Is there an entry with property f on the way along the cells w? -/
def Trie.hit (f : Nat → Bool) : Trie Nat → List Bool → Bool
  | .nil, _ => false
  | .node v a b, w => (match v with | some x => f x | none => false) ||
      match w with
      | [] => false
      | c :: w => if c then b.hit f w else a.hit f w

theorem Trie.hit_sound {f : Nat → Bool} : ∀ {t : Trie Nat} {w : List Bool}, t.hit f w = true →
    ∃ u x, t.get u = some x ∧ f x = true ∧ ∀ R, Pre w R → Pre u R
  | .nil, _, h => by simp [Trie.hit] at h
  | .node v a b, w, h => by
    unfold Trie.hit at h
    rw [Bool.or_eq_true] at h
    rcases h with h | h
    · cases v with
      | none => cases h
      | some x => exact ⟨[], x, rfl, h, fun R _ => ⟨R, rfl⟩⟩
    · cases w with
      | nil => cases h
      | cons c w =>
        cases c
        · obtain ⟨u, x, h1, h2, h3⟩ := Trie.hit_sound (t := a) (w := w) (by simpa using h)
          refine ⟨false :: u, x, by simpa [Trie.get] using h1, h2, fun R hR => ?_⟩
          obtain ⟨R0, rfl⟩ := hR
          obtain ⟨R1, h4⟩ := h3 (app w R0) ⟨R0, rfl⟩
          exact ⟨R1, by rw [app_cons, app_cons, h4]⟩
        · obtain ⟨u, x, h1, h2, h3⟩ := Trie.hit_sound (t := b) (w := w) (by simpa using h)
          refine ⟨true :: u, x, by simpa [Trie.get] using h1, h2, fun R hR => ?_⟩
          obtain ⟨R0, rfl⟩ := hR
          obtain ⟨R1, h4⟩ := h3 (app w R0) ⟨R0, rfl⟩
          exact ⟨R1, by rw [app_cons, app_cons, h4]⟩

/-- The tape v left behind, after m more pairs, is in the table for the next arrival, with a fitting number. -/
def land (i : Nat) (p : Bool) (d : Nat) : Nat → List Bool → Bool
  | m, v => (P ((i + 1) % 37) (p ^^ odd m)).hit (fun x => Nat.ble (x + 2) (d + m + add i)) v ||
      match v with
      | true :: false :: w => land i p d (m + 1) w
      | _ => false

def num (X : List Bool) : Nat := X.foldr (fun b n => 2 * n + b.toNat) 1

/-- Every return of arrival i from a tape beginning with X is the leftward ray, and fits. -/
def good (i : Nat) (p : Bool) (X : List Bool) (d : Nat) : Bool :=
  pre (bits 40 (num X)) X &&
  match chain T six [(st (ent i ^^ p), num X)] with
  | none => false
  | some r => r.all fun x => (x.1 == .A) &&
      match bits 40 x.2 with
      | false :: false :: v => land i p d 0 v
      | _ => false

def goodAll (i : Nat) : Bool := (P i false).all (good i false) [] && (P i true).all (good i true) []

theorem good00 : goodAll 0 = true := by decide +kernel
theorem good01 : goodAll 1 = true := by decide +kernel
theorem good02 : goodAll 2 = true := by decide +kernel
theorem good03 : goodAll 3 = true := by decide +kernel
theorem good04 : goodAll 4 = true := by decide +kernel
theorem good05 : goodAll 5 = true := by decide +kernel
theorem good06 : goodAll 6 = true := by decide +kernel
theorem good07 : goodAll 7 = true := by decide +kernel
theorem good08 : goodAll 8 = true := by decide +kernel
theorem good09 : goodAll 9 = true := by decide +kernel
theorem good10 : goodAll 10 = true := by decide +kernel
theorem good11 : goodAll 11 = true := by decide +kernel
theorem good12 : goodAll 12 = true := by decide +kernel
theorem good13 : goodAll 13 = true := by decide +kernel
theorem good14 : goodAll 14 = true := by decide +kernel
theorem good15 : goodAll 15 = true := by decide +kernel
theorem good16 : goodAll 16 = true := by decide +kernel
theorem good17 : goodAll 17 = true := by decide +kernel
theorem good18 : goodAll 18 = true := by decide +kernel
theorem good19 : goodAll 19 = true := by decide +kernel
theorem good20 : goodAll 20 = true := by decide +kernel
theorem good21 : goodAll 21 = true := by decide +kernel
theorem good22 : goodAll 22 = true := by decide +kernel
theorem good23 : goodAll 23 = true := by decide +kernel
theorem good24 : goodAll 24 = true := by decide +kernel
theorem good25 : goodAll 25 = true := by decide +kernel
theorem good26 : goodAll 26 = true := by decide +kernel
theorem good27 : goodAll 27 = true := by decide +kernel
theorem good28 : goodAll 28 = true := by decide +kernel
theorem good29 : goodAll 29 = true := by decide +kernel
theorem good30 : goodAll 30 = true := by decide +kernel
theorem good31 : goodAll 31 = true := by decide +kernel
theorem good32 : goodAll 32 = true := by decide +kernel
theorem good33 : goodAll 33 = true := by decide +kernel
theorem good34 : goodAll 34 = true := by decide +kernel
theorem good35 : goodAll 35 = true := by decide +kernel
theorem good36 : goodAll 36 = true := by decide +kernel
theorem goods (i : Nat) (h : i < 37) : goodAll i = true := by
  match i, h with
  | 0, _ => exact good00
  | 1, _ => exact good01
  | 2, _ => exact good02
  | 3, _ => exact good03
  | 4, _ => exact good04
  | 5, _ => exact good05
  | 6, _ => exact good06
  | 7, _ => exact good07
  | 8, _ => exact good08
  | 9, _ => exact good09
  | 10, _ => exact good10
  | 11, _ => exact good11
  | 12, _ => exact good12
  | 13, _ => exact good13
  | 14, _ => exact good14
  | 15, _ => exact good15
  | 16, _ => exact good16
  | 17, _ => exact good17
  | 18, _ => exact good18
  | 19, _ => exact good19
  | 20, _ => exact good20
  | 21, _ => exact good21
  | 22, _ => exact good22
  | 23, _ => exact good23
  | 24, _ => exact good24
  | 25, _ => exact good25
  | 26, _ => exact good26
  | 27, _ => exact good27
  | 28, _ => exact good28
  | 29, _ => exact good29
  | 30, _ => exact good30
  | 31, _ => exact good31
  | 32, _ => exact good32
  | 33, _ => exact good33
  | 34, _ => exact good34
  | 35, _ => exact good35
  | 36, _ => exact good36
  | n + 37, h => omega

/-- An entry of a table, if it has one. -/
def Trie.wit : Trie Nat → Option (List Bool × Nat)
  | .nil => none
  | .node (some x) _ _ => some ([], x)
  | .node none a b => match a.wit with
    | some (w, x) => some (false :: w, x)
    | none => b.wit.map fun q => (true :: q.1, q.2)

theorem Trie.wit_sound : ∀ {t : Trie Nat} {w x}, t.wit = some (w, x) → t.get w = some x
  | .nil, _, _, h => by simp [Trie.wit] at h
  | .node (some y) _ _, w, x, h => by simp only [Trie.wit, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  | .node none a b, w, x, h => by
    unfold Trie.wit at h
    split at h
    · rename_i w' x' h'
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simpa [Trie.get] using Trie.wit_sound h'
    · cases h' : b.wit with
      | none => rw [h'] at h; cases h
      | some q =>
        obtain ⟨w', x'⟩ := q
        rw [h'] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simpa [Trie.get] using Trie.wit_sound h'

theorem wits (i : Nat) (h : i < 37) : ((P i false).wit).isSome = true := by
  have : ∀ i : Fin 37, ((P i.1 false).wit).isSome = true := by decide +kernel
  exact this ⟨i, h⟩

/-! ## One arrival -/

/-- Before arrival i: n pairs, then the tape Y, and n is at least M plus the number the table has for Y. -/
def Inv (M i n : Nat) (Y : Tape) : Prop := ∃ X d, (P i (odd n)).get X = some d ∧ Pre X Y ∧ M + d ≤ n

theorem Inv.exists (M i : Nat) (h : i < 37) : ∃ n Y, Inv M i (n + 12) Y := by
  have h1 := wits i h
  cases hw : (P i false).wit with
  | none => rw [hw] at h1; cases h1
  | some q =>
    obtain ⟨X, d⟩ := q
    refine ⟨2 * (M + d), app X blank, X, d, ?_, ⟨blank, rfl⟩, by omega⟩
    rw [show odd (2 * (M + d) + 12) = false by unfold odd; rw [show (2 * (M + d) + 12) % 2 = 0 by omega]; rfl]
    exact Trie.wit_sound hw

theorem Ok_all (N : Nat) : Ok T N := sound (by
  intro s g
  cases s <;> cases g
  · exact cA0
  · exact cA1
  · exact cB0
  · exact cB1
  · exact cC0
  · exact cC1
  · exact cD0
  · exact cD1
  · exact cE0
  · exact cE1
  · exact cF0
  · exact cF1) N

theorem odd_add_even {a b : Nat} (h : b % 2 = 0) : odd (a + b) = odd a := by
  unfold odd; rw [show (a + b) % 2 = a % 2 by omega]

theorem land_sound {i : Nat} {p : Bool} {d : Nat} : ∀ {v : List Bool} {m : Nat}, land i p d m v = true →
    ∀ {R}, Pre v R → ∃ m' Y X x, R = rep m' [true, false] Y ∧
      (P ((i + 1) % 37) (p ^^ odd (m + m'))).get X = some x ∧ Pre X Y ∧ x + 2 ≤ d + (m + m') + add i := by
  intro v
  induction hn : v.length using Nat.strongRecOn generalizing v with
  | _ n ih =>
    intro m h R hR
    unfold land at h
    rw [Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨X, x, h1, h2, h3⟩ := Trie.hit_sound h
      exact ⟨0, R, X, x, rfl, h1, h3 R hR, Nat.le_of_ble_eq_true h2⟩
    · split at h
      · rename_i w
        obtain ⟨R0, rfl⟩ := hR
        obtain ⟨m', Y, X, x, h1, h2, h3, h4⟩ := ih w.length (by simp at hn; omega) rfl h ⟨R0, rfl⟩
        refine ⟨m' + 1, Y, X, x, ?_, ?_, h3, by omega⟩
        · simp only [app_cons, rep_succ, app_nil, h1]
        · rw [show m + (m' + 1) = m + 1 + m' by omega]; exact h2
      · cases h

/-- Whatever the tape Y behind at least three pairs: the ray comes back, or is lost; and the pairs used up are within the
table. -/
theorem arrive {M i n : Nat} {Y : Tape} (hi : i < 37) (hM : 3 ≤ M) (h : Inv M i n Y) :
    ∃ n' Y', Back (st (ent i)) (rep n [true, false] Y) (rep n' [true, false] Y') ∧
      Inv M ((i + 1) % 37) (n' + add i) Y' := by
  obtain ⟨X, d, hX, hY, hd⟩ := h
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  have hodd : odd (k + 3) = odd (k + 1) := odd_add_even (b := 2) rfl
  have hcr : ∀ L : Tape, Reach ⟨cons true (cons false L), rep (k + 3) [true, false] Y, st (ent i)⟩
      ⟨app six (rep k [true, false] (cons true (cons false L))), Y, st (ent i ^^ odd (k + 3))⟩ := by
    intro L
    have := cross_far (k + 3) (ent i) (cons true (cons false L)) Y
    rw [far_st] at this
    exact this
  rcases dich six (st (ent i ^^ odd (k + 3))) Y with ⟨m, s', R', hr⟩ | hs
  · -- it comes back
    have hg : good i (odd (k + 3)) X d = true := by
      have hg := goods i hi
      unfold goodAll at hg
      rw [Bool.and_eq_true] at hg
      cases ho : odd (k + 3)
      · rw [ho] at hX; simpa using Trie.all_sound hg.1 hX
      · rw [ho] at hX; simpa using Trie.all_sound hg.2 hX
    unfold good at hg
    rw [Bool.and_eq_true] at hg
    obtain ⟨hp, hg⟩ := hg
    split at hg
    · cases hg
    · rename_i r hc
      obtain ⟨p, hp', e, hw⟩ := chain_sound (Ok_all (m + 1)) hc (by omega)
        ⟨_, List.mem_cons_self .., rfl, pre_sound hp hY⟩ hr
      rw [List.all_eq_true] at hg
      have := hg p hp'
      rw [Bool.and_eq_true, beq_iff_eq, e] at this
      obtain ⟨rfl, h2⟩ := this
      split at h2
      · rename_i v hv
        rw [hv] at hw
        obtain ⟨R0, rfl⟩ := hw
        obtain ⟨m', Y', X', x, h3, h4, h5, h6⟩ := land_sound h2 ⟨R0, rfl⟩
        refine ⟨k + 1 + m', Y', ?_, X', x, ?_, h5, by omega⟩
        · intro L
          refine Reach.trans (hcr L) (Reach.trans (.inl ⟨m, hr.steps _⟩) ?_)
          rw [show rep k [true, false] (cons true (cons false L)) = rep (k + 1) [true, false] L from
            rep_app_comm k [true, false] L, rep_add (k + 1) m', ← h3]
          exact wave (k + 1) L (app v R0)
        · have : odd (k + 1 + m' + add i) = (odd (k + 3) ^^ odd (0 + m')) := by
            have h12 : add i % 2 = 0 := by unfold add; split <;> rfl
            rw [odd_add_even h12, hodd, Nat.zero_add]
            unfold odd
            rcases Nat.mod_two_eq_zero_or_one k with a | a <;> rcases Nat.mod_two_eq_zero_or_one m' with b | b <;>
              simp [Nat.add_mod, a, b]
          rw [this]; exact h4
      · cases h2
  · -- it is lost
    obtain ⟨n', Y', h⟩ := Inv.exists M ((i + 1) % 37) (Nat.mod_lt _ (by decide))
    obtain ⟨n'', e⟩ : ∃ n'', n' + 12 = n'' + add i := by
      unfold add; split
      · exact ⟨n', rfl⟩
      · exact ⟨n' + 12, rfl⟩
    refine ⟨n'', Y', fun L => ?_, e ▸ h⟩
    refine Reach.trans (hcr L) (.inr ⟨0, _, Y, _, rfl, ?_, hs⟩)
    cases (ent i ^^ odd (k + 3)) <;> simp [st]

/-! ## The cycle, for ever -/

/-- One cycle, whatever the tape: n pairs, then Y. -/
theorem cycle {M : Nat} (hM : 3 ≤ M) (a b n : Nat) (Y : Tape) (h : Inv M 0 n Y) :
    ∃ n' Y', Go (S00 a b (rep n [true, false] Y)) (S00 (a + 8) (b + 2) (rep n' [true, false] Y')) ∧ Inv M 0 n' Y' := by
  obtain ⟨n1, Y1, h0, i1⟩ := arrive (i := 0) (by decide) hM h
  obtain ⟨n2, Y2, h1, i2⟩ := arrive (i := 1) (by decide) hM i1
  obtain ⟨n3, Y3, h2, i3⟩ := arrive (i := 2) (by decide) hM i2
  obtain ⟨n4, Y4, h3, i4⟩ := arrive (i := 3) (by decide) hM i3
  obtain ⟨n5, Y5, h4, i5⟩ := arrive (i := 4) (by decide) hM i4
  obtain ⟨n6, Y6, h5, i6⟩ := arrive (i := 5) (by decide) hM i5
  obtain ⟨n7, Y7, h6, i7⟩ := arrive (i := 6) (by decide) hM i6
  obtain ⟨n8, Y8, h7, i8⟩ := arrive (i := 7) (by decide) hM i7
  obtain ⟨n9, Y9, h8, i9⟩ := arrive (i := 8) (by decide) hM i8
  obtain ⟨n10, Y10, h9, i10⟩ := arrive (i := 9) (by decide) hM i9
  obtain ⟨n11, Y11, h10, i11⟩ := arrive (i := 10) (by decide) hM i10
  obtain ⟨n12, Y12, h11, i12⟩ := arrive (i := 11) (by decide) hM i11
  obtain ⟨n13, Y13, h12, i13⟩ := arrive (i := 12) (by decide) hM i12
  obtain ⟨n14, Y14, h13, i14⟩ := arrive (i := 13) (by decide) hM i13
  obtain ⟨n15, Y15, h14, i15⟩ := arrive (i := 14) (by decide) hM i14
  obtain ⟨n16, Y16, h15, i16⟩ := arrive (i := 15) (by decide) hM i15
  obtain ⟨n17, Y17, h16, i17⟩ := arrive (i := 16) (by decide) hM i16
  obtain ⟨n18, Y18, h17, i18⟩ := arrive (i := 17) (by decide) hM i17
  obtain ⟨n19, Y19, h18, i19⟩ := arrive (i := 18) (by decide) hM i18
  obtain ⟨n20, Y20, h19, i20⟩ := arrive (i := 19) (by decide) hM i19
  obtain ⟨n21, Y21, h20, i21⟩ := arrive (i := 20) (by decide) hM i20
  obtain ⟨n22, Y22, h21, i22⟩ := arrive (i := 21) (by decide) hM i21
  obtain ⟨n23, Y23, h22, i23⟩ := arrive (i := 22) (by decide) hM i22
  obtain ⟨n24, Y24, h23, i24⟩ := arrive (i := 23) (by decide) hM i23
  obtain ⟨n25, Y25, h24, i25⟩ := arrive (i := 24) (by decide) hM i24
  obtain ⟨n26, Y26, h25, i26⟩ := arrive (i := 25) (by decide) hM i25
  obtain ⟨n27, Y27, h26, i27⟩ := arrive (i := 26) (by decide) hM i26
  obtain ⟨n28, Y28, h27, i28⟩ := arrive (i := 27) (by decide) hM i27
  obtain ⟨n29, Y29, h28, i29⟩ := arrive (i := 28) (by decide) hM i28
  obtain ⟨n30, Y30, h29, i30⟩ := arrive (i := 29) (by decide) hM i29
  obtain ⟨n31, Y31, h30, i31⟩ := arrive (i := 30) (by decide) hM i30
  obtain ⟨n32, Y32, h31, i32⟩ := arrive (i := 31) (by decide) hM i31
  obtain ⟨n33, Y33, h32, i33⟩ := arrive (i := 32) (by decide) hM i32
  obtain ⟨n34, Y34, h33, i34⟩ := arrive (i := 33) (by decide) hM i33
  obtain ⟨n35, Y35, h34, i35⟩ := arrive (i := 34) (by decide) hM i34
  obtain ⟨n36, Y36, h35, i36⟩ := arrive (i := 35) (by decide) hM i35
  obtain ⟨n37, Y37, h36, i37⟩ := arrive (i := 36) (by decide) hM i36
  refine ⟨n37 + 12, Y37, ?_, i37⟩
  rw [show n37 + 12 = 12 + n37 by omega, rep_add 12 n37]
  exact cycle32 a b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36

theorem inv_start (n : Nat) (Y : Tape) (h : 17 ≤ n) : Inv 3 0 n Y := by
  have h0 : ∀ p, (P 0 p).get [] = some 14 := by intro p; cases p <;> rfl
  exact ⟨[], 14, h0 _, ⟨Y, rfl⟩, by omega⟩

/-- **The low part never stops.**  Take any a, b, at least 17 pairs and any tape Y behind them.  Then the machine started
from S00 comes back to S00 again and again for ever, with the two long stretches 32 and 8 cells longer each time (and with
some other tape behind at least 3 pairs), or at some arrival at the far tape the ray never comes back: the machine halts
there or runs there for ever. -/
theorem forever (a b n : Nat) (Y : Tape) (h : 17 ≤ n) :
    Lost (S00 a b (rep n [true, false] Y)) ∨
    ∀ m, ∃ t n' Y', m ≤ t ∧ 3 ≤ n' ∧ steps t (S00 a b (rep n [true, false] Y)) =
      some (S00 (a + 8 * m) (b + 2 * m) (rep n' [true, false] Y')) := by
  by_cases hl : Lost (S00 a b (rep n [true, false] Y))
  · exact .inl hl
  · refine .inr fun m => ?_
    have : ∃ t n' Y', m ≤ t ∧ Inv 3 0 n' Y' ∧ steps t (S00 a b (rep n [true, false] Y)) =
      some (S00 (a + 8 * m) (b + 2 * m) (rep n' [true, false] Y')) := by
      induction m with
      | zero => exact ⟨0, n, Y, Nat.le_refl _, inv_start n Y h, rfl⟩
      | succ m ih =>
        obtain ⟨t, n', Y', h1, h2, h3⟩ := ih
        obtain ⟨n2, Y2, h4, h5⟩ := cycle (Nat.le_refl 3) (a + 8 * m) (b + 2 * m) n' Y' h2
        rcases h4 with ⟨t2, hp, h4⟩ | h4
        · refine ⟨t + t2, n2, Y2, by omega, h5, ?_⟩
          rw [show a + 8 * (m + 1) = a + 8 * m + 8 by omega, show b + 2 * (m + 1) = b + 2 * m + 2 by omega]
          exact steps_seq trans h3 h4
        · exact absurd (h4.back h3) hl
    obtain ⟨t, n', Y', h1, ⟨X, d, _, _, h2⟩, h3⟩ := this
    exact ⟨t, n', Y', h1, by omega, h3⟩

/-- So if the machine halts from there, the ray has first been lost beyond the third long stretch. -/
theorem lost_of_halts (a b n : Nat) (Y : Tape) (h : 17 ≤ n)
    (hh : Halts trans (S00 a b (rep n [true, false] Y))) : Lost (S00 a b (rep n [true, false] Y)) := by
  refine (forever a b n Y h).resolve_right fun hf => not_halts_of_forall trans (fun m => ?_) hh
  obtain ⟨t, n', Y', h1, _, h3⟩ := hf m
  obtain ⟨j, rfl⟩ : ∃ j, t = m + j := ⟨t - m, by omega⟩
  exact steps_le trans h3

end H25733m
