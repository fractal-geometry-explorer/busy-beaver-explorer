import AnyGap

/-!
# The block behind a new stock: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Hand-written; the lists in `behinds` are read off exact runs, and Lean checks them (`behinds_ok`).

A block that is turned into a stock leaves one of the twelve strings of `ends` (EndOfStock.lean) between the stock and the next block.  Only packets that cross the whole
stock get there (`Far`).  `behind_all`: four of the twelve strings hand on every such packet and stay as they are, for ever.  With the other eight the fifth, seventh or twelfth packet
turns the next block into a stock as well, whatever its length.  This leaves one of the twelve strings again, so the rule covers every stock behind a stock.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 100000

/-! ## Packets that have crossed a stock -/

/-- Packets across a stock into a string: the words that each of them takes from the tape behind it. -/
def runX : List (List Nat × Nat) → List Bool → Option (List Bool)
  | [], S => some S
  | (as, b) :: p, S => (runG .C b as S cA .A).bind fun e => (splitPre tl e).bind (runX p)

def RespX : List (List Nat × Nat) → Tape → Tape → Prop
  | [], Y, Y' => Y = Y'
  | (as, b) :: p, Y, Y' => ∃ Y1, Resp as b Y Y1 ∧ RespX p Y1 Y'

theorem runX_sound {Z : Tape} : ∀ (p : List (List Nat × Nat)) {S S' : List Bool}, runX p S = some S' → ∀ {Y Y' : Tape}, RespX p Y Y' → Far (app S' Y') Z →
    Fars (p.length + 1) (app S Y) Z
  | [], S, S', h, Y, Y', hy, hz => by
    simp only [runX, Option.some.injEq] at h; subst h
    cases (show Y = Y' from hy); exact ⟨Z, hz, rfl⟩
  | (as, b) :: p, S, S', h, Y, Y', ⟨Y1, h1, hy⟩, hz => by
    obtain ⟨e, h2, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨S1, h3, h⟩ := Option.bind_eq_some_iff.mp h
    rw [splitPre_sound _ _ _ h3] at h2
    exact ⟨_, far_any h2 h1, runX_sound p h hy hz⟩

/-- `acts`: the packets before the last one.  The last one takes the words `as` and starts to convert the block; F is what stands right of the front, and on its way back the head uses j new
words and leaves the string C. -/
structure Cross where
  (acts : List (List Nat × Nat)) (as : List Nat) (F : List Bool) (j : Nat) (C : List Bool)

def isC (o : Option (LR St)) (l : List Bool) : Bool := match o with
  | some (.exR _ l' .C) => l' == l
  | _ => false

def Cross.ok (X : Cross) (S : List Bool) : Bool := match runX X.acts S with
  | some S' => runF X.as S' cA .A == some X.F && isC (lrun trans 20000 0 (Wn X.j) X.F .D) (tl ++ X.C)
  | none => false

/-- **A block behind a stock becomes a stock too.**  Y is the tape behind the string S; it answers the packets and m + j steps of the conversion. -/
theorem behind_stock {X : Cross} {S : List Bool} (h : X.ok S = true) {m : Nat} {Y Y1 Y2 Y3 Y4 : Tape} {lit e : List Bool} {as : List Nat} {b : Nat}
    (h0 : RespX X.acts Y Y1) (h1 : Resp X.as 0 Y1 Y2) (h2 : ConvT (m + X.j) Y2 (app lit Y3)) (h3 : runS b as lit Z12 .D = some e) (h4 : Resp as b Y3 Y4) :
    Fars (X.acts.length + 1) (app S Y) (app X.C (rep m wL (app e Y4))) := by
  unfold Cross.ok at h
  split at h
  · rename_i S' k1
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨k2, k3⟩ := h
    refine runX_sound _ k1 h0 fun n R => ?_
    obtain ⟨n0, s0⟩ := far_ws n (app S' Y1) R
    obtain ⟨n1, s1⟩ := runF_sound _ _ _ _ _ k2 h1 (rep n cwA R)
    obtain ⟨n2, s2⟩ := h2.run (app X.F (rep n cwA R))
    obtain ⟨n3, s3⟩ := runS_sound b as lit Z12 .D e h3 h4 (rep (m + X.j) cw (app X.F (rep n cwA R)))
    obtain ⟨n4, s4⟩ := cross_cw (m + X.j) (app e Y4) (app X.F (rep n cwA R))
    unfold isC at k3; split at k3
    · rename_i n' l' hr
      have hr2 := eq_of_beq k3; subst hr2
      have s5 := lrun_sound trans 20000 0 _ _ _ _ hr (rep m wL (app e Y4)) (rep n cwA R)
      rw [app_Wn, ← rep_add, Nat.add_comm X.j m, ← app_app] at s5
      obtain ⟨n6, s6⟩ := far_cs n (app tl (app X.C (rep m wL (app e Y4)))) R
      exact ⟨_, steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans s0 s1) s2) s3) s4) s5) s6⟩
    · cases k3
  · cases h

/-! ## The twelve strings -/

/-- For each of the twelve strings: `none` if packets always pass, or how the next block is converted. -/
def behinds : List (Option Cross) :=
  [none,
   some ⟨[([0], 2), ([], 0), ([1], 2), ([], 0)], [1], [true, true, true, true, true, true, true, true, true, true, true,
    true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true,
    true, true, false, false, false, true, true, true, true, true, true, true, true, true, true, true, false, false, false,
    false], 0, [true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true,
    false, true, false, true, false, true, true, true, false, true, false, true, true, true, false, true, false, true, false,
    true, false, true, false, true, false, true]⟩,
   none,
   some ⟨[([], 0), ([], 0), ([1], 3), ([], 0), ([], 0), ([], 0)], [1], [true, true, true, true, true, true, true, true, true,
    true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, false,
    false, false, true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, false, false,
    false, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, true, true,
    true, true, true, true, true, true, true, true, true, false, false, false, false], 0, [true, true, true, true, true,
    true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true,
    true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true,
    true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, false, true, false,
    true, false, true, false, true, false, true, false, true]⟩,
   some ⟨[([], 1), ([], 0), ([], 0), ([], 0), ([1], 2), ([], 0)], [1], [true, true, true, true, true, false, false, false,
    false, false, true, true, true, true, true, true, true, false, false, false, true, true, true, true, true, false, true,
    true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, true, true, true, true,
    true, true, true, true, true, true, true, false, false, false, false, false, true, true, true, true, true, true, true],
    1, [true, true, false, true, false, true, false, true, true, true, true, true, true, true, false, true, true, true, true,
    true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, false, true, false, true,
    true, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true, false, true, false,
    true, true, true, true, true, true, true, false, true]⟩,
   none,
   some ⟨[([1], 2), ([], 0), ([], 0), ([], 1), ([], 0), ([], 0), ([], 0), ([1], 2), ([], 0), ([], 0), ([], 0)], [1], [true,
    true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true,
    true, true, true, true, false, false, false, false, false, false, false, true, true, true, true, true, true, true, true,
    true, true, true, true, true, false, false, false, true, true, true, true, true, true, true, true, true, true, true,
    true, true, false, false, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true,
    true, true, true, true, true, false, false, false, true, true, true, true, true, true, true, true, true, true, true,
    false, false, false, false, false, true, true, true, true, true, true, true], 0, [true, true, false, true, false, true,
    false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false,
    true, false, true, false, true, false, true, true, true, false, true, false, true, true, true, true, true, true, true,
    true, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, false,
    true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true,
    true, true, true, true, false, true, true, true, false, true, false, true, false, true, false, true, false, true, false,
    true]⟩,
   none,
   some ⟨[([0], 2), ([], 0), ([1], 2), ([], 0)], [1], [true, true, true, true, true, true, true, true, true, true, true,
    true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true,
    true, true, false, false, false, true, true, true, true, true, true, true, true, true, true, true, false, false, false,
    false, false, true, true, true, true, true, true, true], 0, [true, true, false, true, false, true, false, true, true,
    true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true,
    false, true, false, true, true, true, false, true, false, true, true, true, false, true, false, true, false, true, false,
    true, false, true, false, true]⟩,
   some ⟨[([1], 2), ([], 0), ([], 0), ([], 1), ([], 0), ([], 0), ([], 0), ([1], 2), ([], 0), ([], 0), ([], 0)], [1], [true,
    true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true,
    true, true, true, true, false, false, false, false, false, false, false, true, true, true, true, true, true, true, true,
    true, true, true, true, true, false, false, false, true, true, true, true, true, true, true, true, true, true, true,
    true, true, false, false, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true,
    true, true, true, true, true, false, false, false, true, true, true, true, true, true, true, true, true, true, true,
    false, false, false, false, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true,
    true], 0, [true, true, false, true, false, true, false, true, true, true, false, true, false, true, false, true, true,
    true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true,
    false, true, false, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, false,
    true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true,
    false, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true,
    true, false, true, true, true, false, true, false, true, false, true, false, true, false, true, false, true]⟩,
   some ⟨[([], 0), ([], 0), ([1], 3), ([], 0), ([], 0), ([], 0)], [1], [true, true, true, true, true, true, true, true, true,
    true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, false,
    false, false, true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, false, false,
    false, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, true, true,
    true, true, true, true, true, true, true, true, true, false, false, false, false, false, true, true, true, true, true,
    true, true], 0, [true, true, false, true, false, true, false, true, true, true, true, true, true, true, false, true,
    true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true,
    true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true,
    true, true, true, false, true, false, true, false, true, false, true, true, true, false, true, false, true, false, true,
    false, true, false, true, false, true]⟩,
   some ⟨[([], 1), ([], 0), ([], 0), ([], 0), ([1], 2), ([], 0)], [1], [true, true, true, true, true, false, false, false,
    false, false, true, true, true, true, true, true, true, false, false, false, true, true, true, true, true, false, true,
    true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, true, true, true, true,
    true, true, true, true, true, true, true, false, false, false, false, false, true, true, true, true, true, true, true,
    false, true, true, true, true, true, true, true], 1, [true, true, false, true, false, true, false, true, true, true,
    false, true, false, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true,
    true, true, true, false, true, false, true, false, true, false, true, true, true, false, true, false, true, true, true,
    true, true, true, true, true, true, false, true, true, true, false, true, false, true, false, true, false, true, true,
    true, true, true, true, true, false, true]⟩]

/-- A string that hands every packet on and stays as it is. -/
def passX (e : List Bool) : Bool := runG .C 0 [1] e cA .A == some (tl ++ e)

theorem behinds_ok : (ends.zip behinds).all (fun x => match x.2 with
    | none => passX x.1.2.2.2.2
    | some X => X.ok x.1.2.2.2.2) = true ∧ behinds.length = ends.length := by decide +kernel

/-- The packets needed, in the order of `ends` (0, 1 or 2 words left of the block, digit 0 to 3 behind it). -/
theorem behinds_table : behinds.map (Option.map fun X => X.acts.length + 1) =
    [none, some 5, none, some 7, some 7, none, some 12, none, some 5, some 12, some 7, some 7] := by decide +kernel

/-- **Behind every new stock.**  e is the string that a conversion leaves.  Either every packet that crosses the stock passes e and leaves it as it was, whatever stands behind it, or after
at most twelve such packets the block behind e has been converted as well (`behind_stock`). -/
theorem behind_all {n1 d b : Nat} {as : List Nat} {e : List Bool} (h : (n1, d, as, b, e) ∈ ends) :
    (∀ {k : Nat} {T : Tape}, Ans k T → FAns k (app e T)) ∨ ∃ X : Cross, some X ∈ behinds ∧ X.ok e = true ∧ X.acts.length < 12 := by
  obtain ⟨i, hi, e1⟩ := List.getElem_of_mem h
  have hj : i < behinds.length := by rw [behinds_ok.2]; exact hi
  have hz : ((n1, d, as, b, e), behinds[i]) ∈ ends.zip behinds := by
    rw [← e1, ← List.getElem_zip (h := by rw [List.length_zip]; omega)]; exact List.getElem_mem _
  have k := List.all_eq_true.mp behinds_ok.1 _ hz
  cases hb : behinds[i] with
  | none =>
    left
    rw [hb] at k
    exact fun h => FAns.pass (eq_of_beq k) h
  | some X =>
    right
    rw [hb] at k
    have mem : some X ∈ behinds := hb ▸ List.getElem_mem _
    refine ⟨X, mem, k, ?_⟩
    have t : behinds.all (fun o => match o with | none => true | some X => decide (X.acts.length < 12)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp t _ mem)

/-! ## Over a counter -/

def respXN : List (List Nat × Nat) → List It → Option (List It)
  | [], l => some l
  | (as, b) :: p, l => (respN as b l).bind (respXN p)

theorem respXN_sound : ∀ (p : List (List Nat × Nat)) {l o : List It}, respXN p l = some o → ∀ L, RespX p (encN l L) (encN o L)
  | [], l, o, h, L => by simp only [respXN, Option.some.injEq] at h; subst h; rfl
  | (as, b) :: p, l, o, h, L => by
    obtain ⟨m, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨_, respN_sound h1 L, respXN_sound p h2 L⟩

/-- The rule computed over a counter: the string left of the new stock and the counter after it. -/
def endX (X : Cross) (m : Nat) (as : List Nat) (b : Nat) (l : List It) : Option (List Bool × List It) :=
  (respXN X.acts l).bind fun l1 => (respN X.as 0 l1).bind fun l2 => (convN (m + X.j) l2).bind fun l3 =>
    (runS b as (litOf l3).1 Z12 .D).bind fun e => (respN as b (litOf l3).2).map fun l4 => (e, l4)

theorem behind_counter {X : Cross} {S : List Bool} (h : X.ok S = true) {m : Nat} {as : List Nat} {b : Nat} {l l' : List It} {e : List Bool}
    (he : endX X m as b l = some (e, l')) (L : Tape) : Fars (X.acts.length + 1) (app S (encN l L)) (app X.C (rep m wL (app e (encN l' L)))) := by
  obtain ⟨l1, h1, he⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨l2, h2, he⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨l3, h3, he⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨e1, h4, he⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨l4, h5, he⟩ := Option.map_eq_some_iff.mp he
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  have c := convN_sound h3 L
  rw [litOf_sound l3 L] at c
  exact behind_stock h (respXN_sound _ h1 L) (respN_sound h2 L) c h4 (respN_sound h5 L)

def takesX : List (List Nat × Nat) → Nat
  | [] => 0
  | (as, b) :: p => as.sum + b + takesX p
def sendsX : List (List Nat × Nat) → Nat
  | [] => 0
  | (as, _) :: p => as.length + sendsX p

theorem two_x : ∀ (p : List (List Nat × Nat)) {t : Nat} {l l' : List It}, respXN p l = some l' → two l = some t →
    ∃ t', two l' = some t' ∧ t' + 2 * takesX p = t + 3 * sendsX p
  | [], t, l, l', h, ht => by simp only [respXN, Option.some.injEq] at h; subst h; exact ⟨t, ht, rfl⟩
  | (as, b) :: p, t, l, l', h, ht => by
    obtain ⟨l1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t1, p1, q1⟩ := two_resp as h1 ht
    obtain ⟨t2, p2, q2⟩ := two_x p h2 p1
    exact ⟨t2, p2, by simp only [takesX, sendsX]; omega⟩

/-- **The number of words** of a stock behind a stock: again two thirds of the words of the block, up to a few. -/
theorem behind_words {X : Cross} {m : Nat} {as : List Nat} {b d N : Nat} {r l' : List It} {e : List Bool} (hd : d < 4)
    (h : endX X m as b (It.lev d N :: r) = some (e, l')) :
    ∃ t, 3 * (m + X.j) + t + 2 * (takesX X.acts + X.as.sum) = 2 * N + d % 2 + 3 * (sendsX X.acts + X.as.length) := by
  obtain ⟨l1, h1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨l2, h2, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨l3, h3, -⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t1, p1, q1⟩ := two_x _ h1 (t := 2 * N + d % 2) (by simp [two, hd])
  obtain ⟨t2, p2, q2⟩ := two_resp _ h2 p1
  obtain ⟨t3, p3, q3⟩ := two_conv _ h3 p2
  exact ⟨t3, by omega⟩

end H60438

#print axioms H60438.behind_all
#print axioms H60438.behind_counter
#print axioms H60438.behind_words
