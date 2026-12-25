import OneStop

/-!
# The gate: two blocks 4 in a row with a gap 1 beside them

`OneStop.lean` shows that any stop of the trip game needs state C with an empty open block at the gaps 1 2 1.  That event does
happen from ordinary starting lists, but only with a block 6 behind the head.  Here the invariant is sharpened: over a block 6 the
game is at an ordinary position again after eight rules, and every other way to a stop needs one earlier event, `Trip.Gate`:
the head, on its way back, comes onto a block 4 with the gaps 1 2 1 next to it.  Those gaps are what the head leaves when it has just
crossed another block 4 with a gap 1 next to it (`gate_before`).

`Trip.Tidy` lists the ordinary positions (`f`, `c`, `r`), the four positions around a gap 3, which never gets buried
(`r3`, `f3`, `f23`, `c3`), and the six positions after the event over a 6 (`x1` to `x6`).
`tidy_next`: one rule leads from a tidy position to a tidy one, unless the gate is there.
`four_of_no_gate`: if the gate never comes, none of the four holdouts halts.  Whether it ever comes is not decided here.
-/

namespace H156554

open TM

/-- The gaps begin with 1 2 1. -/
def Twin : List Nat → Prop
  | 1 :: 2 :: 1 :: _ => True
  | _ => False

/-- The gaps begin neither with a 3 or 4 nor with 1 2 1. -/
def Calm (G : List Nat) : Prop := Soft G ∧ ¬ Twin G

/-- What may follow a gap `g`. -/
def Then : Nat → List Nat → Prop
  | 1, 2 :: G => Calm G
  | 1, _ => False
  | 4, G => Calm G
  | _, _ => True

/-- Gaps 1, 2 and 4 only, each followed as it should be. -/
def Clean : List Nat → Prop
  | [] => True
  | g :: G => (g = 1 ∨ g = 2 ∨ g = 4) ∧ Then g G ∧ Clean G

/-- The nearest block is a 6. -/
def Six (L : List Nat) : Prop := L.head? = some 6

/-- **The gate**: on the way back, onto a block 4 with the gaps 1 2 1 next to it. -/
def Trip.Gate : Trip → Prop
  | .R _ 3 G => Twin G
  | _ => False

/-- The sharper invariant. -/
inductive Trip.Tidy : Trip → Prop
  | f {L G} (hne : L ≠ []) (hL : Blocks L) (hG : Clean G) (h4 : L.head? = some 4 → ¬ One G) : Tidy (.F L G)
  | c {L o G} (hL : Blocks L) (hG : Clean G) (h1 : o ≠ 1) (hE : L = [] → 4 ≤ o ∨ G = [])
      (h4 : ∀ G', G = 4 :: G' → o = 0 ∨ o = 3) (h2 : o = 2 → ∀ G', G = 2 :: G' → One G' → Six L)
      (h0 : o = 0 → ∀ G', G = 1 :: 2 :: G' → One G' → Six L) : Tidy (.C L o G)
  | r {L b G} (hL : Blocks L) (hG : Clean G) (hb : L ≠ [] → 1 ≤ b) (hE : L = [] → 3 ≤ b ∨ G = [])
      (h3 : b = 3 → Soft G) : Tidy (.R L b G)
  | r3 {L b G} (hne : L ≠ []) (hL : Blocks L) (hG : Clean G) (hb : b = 2 ∨ b = 5) : Tidy (.R L b (3 :: G))
  | f3 {L G} (hne : L ≠ []) (hL : Blocks L) (hG : Clean G) : Tidy (.F L (3 :: G))
  | f23 {L G} (hne : L ≠ []) (hL : Blocks L) (hG : Clean G) : Tidy (.F L (2 :: 3 :: G))
  | c3 {L G} (hL : Blocks L) (hG : Clean G) : Tidy (.C L 3 (3 :: G))
  | x1 {L Z} (hL : Blocks L) (hZ : Clean Z) (hs : Calm Z) : Tidy (.F (4 :: 6 :: L) (1 :: 2 :: Z))
  | x2 {L Z} (hL : Blocks L) (hZ : Clean Z) (hs : Calm Z) : Tidy (.R (6 :: L) 3 (4 :: Z))
  | x3 {L Z} (hL : Blocks L) (hZ : Clean Z) (hs : Calm Z) : Tidy (.R L 5 (1 :: 2 :: 4 :: Z))
  | x4 {L Z} (hne : L ≠ []) (hL : Blocks L) (hZ : Clean Z) (hs : Calm Z) : Tidy (.F L (2 :: 1 :: 2 :: 4 :: Z))
  | x5 {L Z} (hL : Blocks L) (hZ : Clean Z) (hs : Calm Z) : Tidy (.C L 3 (1 :: 2 :: 4 :: Z))
  | x6 {L Z} (hL : Blocks L) (hZ : Clean Z) (hs : Calm Z) : Tidy (.C L 5 (2 :: 4 :: Z))

theorem clean_twos (k : Nat) {G : List Nat} (h : Clean G) : Clean (twos k G) := by
  induction k with
  | zero => exact h
  | succ k ih => exact ⟨.inr (.inl rfl), trivial, ih⟩

theorem clean_one {b : Nat} {G : List Nat} (h0 : b % 3 = 0) (hb : 1 ≤ b) (h3 : b = 3 → Calm G) (h : Clean G) :
    Clean (1 :: twos (b / 3) G) := by
  refine ⟨.inl rfl, ?_, clean_twos _ h⟩
  match hk : b / 3 with
  | 0 => omega
  | 1 => exact h3 (by omega)
  | k + 2 => exact ⟨Nat.le_refl 2, id⟩

/-- What follows a gap 1. -/
theorem clean_after_one {G : List Nat} (h : Clean (1 :: G)) : ∃ Z, G = 2 :: Z ∧ Calm Z ∧ Clean Z := by
  match G, h.2.1, h.2.2 with
  | 2 :: Z, hs, hZ => exact ⟨Z, rfl, hs, hZ.2.2⟩
  | [], hs, _ => exact absurd hs id
  | 0 :: _, hs, _ => exact absurd hs id
  | 1 :: _, hs, _ => exact absurd hs id
  | (g + 3) :: _, hs, _ => exact absurd hs id

/-- **One rule keeps a position tidy, unless the gate is there.** -/
theorem tidy_next {t : Trip} (h : t.Tidy) : t.Gate ∨ ∃ t', next t = some t' ∧ t'.Tidy := by
  cases h with
  | @f L G hne hL hG h4 =>
    match L, hne, hL, h4 with
    | [], hne, _, _ => exact absurd rfl hne
    | 0 :: _, _, hL, _ => have := blocks_two hL; omega
    | (b + 1) :: L, _, hL, h4 =>
      have hb2 := blocks_two hL
      match G, hG, h4 with
      | [], _, _ => exact .inr ⟨_, rfl, .r hL trivial (by simp) (by simp) (by simp)⟩
      | g :: G, hG, h4 =>
        rcases hG.1 with rfl | rfl | rfl
        · obtain ⟨Z, rfl, hs, hZ⟩ := clean_after_one hG
          refine .inr ⟨.R L b (4 :: Z), rfl, .r (blocks_tail hL) ⟨.inr (.inr rfl), hs, hZ⟩ (fun _ => by omega)
            (fun e => .inl (by have := blocks_last hL e; omega)) ?_⟩
          rintro rfl; exact absurd trivial (h4 rfl)
        · exact .inr ⟨_, rfl, .c hL hG.2.2 (by omega) (by simp) (fun _ _ => .inr rfl) (by omega) (by omega)⟩
        · have hg : ¬ Twin G := hG.2.1.2
          · refine .inr ⟨_, rfl, .c (blocks_big (by omega) hL) hG.2.2 (by omega) (by simp) (fun _ _ => .inl rfl) (by omega) ?_⟩
            intro _ G' e h1
            subst e
            match G', h1 with
            | 1 :: _, _ => exact absurd trivial hg
  | @c L o G hL hG h1 hE h4 h2 h0 =>
    right
    match G, hG, hE, h4, h2, h0 with
    | [], _, _, _, _, _ => exact ⟨_, rfl, .r hL trivial (fun _ => by omega) (by simp) (by simp [Soft])⟩
    | g :: G, hG, hE, h4, h2, h0 =>
      have hE' : L = [] → 4 ≤ o := fun e => by
        rcases hE e with h | h
        · exact h
        · cases h
      rcases hG.1 with rfl | rfl | rfl
      · obtain ⟨Z, rfl, hs, hZ⟩ := clean_after_one hG
        refine ⟨_, rfl, .c hL hG.2.2 (by omega) (fun e => .inl (by have := hE' e; omega)) (by simp) ?_ (by omega)⟩
        intro ho G' e h
        cases e
        exact h0 (by omega) _ rfl h
      · have hb : Blocks ((o + 2) :: L) := by
          by_cases e : L = []
          · exact blocks_big (by have := hE' e; omega) hL
          · exact blocks_cons e (by omega) hL
        by_cases hx : o = 2 ∧ One G
        · obtain ⟨rfl, hx⟩ := hx
          have h6 := h2 rfl G rfl hx
          match L, G, h6, hx, hG, hL with
          | 6 :: L, 1 :: G, _, _, hG, hL =>
            obtain ⟨Z, rfl, hs, hZ⟩ := clean_after_one hG.2.2
            exact ⟨_, rfl, .x1 (blocks_tail hL) hZ hs⟩
        · refine ⟨_, rfl, .f (by simp) hb hG.2.2 fun e h => hx ⟨by simpa using e, h⟩⟩
      · have ho := h4 G rfl
        have hne : L ≠ [] := fun e => by have := hE' e; omega
        match G, hG with
        | [], _ => exact ⟨_, rfl, .r hL trivial (fun _ => by omega) (by simp) (by simp [Soft])⟩
        | g :: G, hG =>
          have hs : g ≤ 2 := hG.2.1.1
          rcases hG.2.2.1 with rfl | rfl | rfl
          · exact ⟨.R L (o + 2) (2 :: G), rfl, .r hL ⟨.inr (.inl rfl), trivial, hG.2.2.2.2⟩ (fun _ => by omega)
              (fun e => absurd e hne) (by omega)⟩
          · exact ⟨.R L (o + 2) (3 :: G), rfl, .r3 hne hL hG.2.2.2.2 (by omega)⟩
          · omega
  | @r L b G hL hG hb hE h3 =>
    by_cases hg : (Trip.R L b G).Gate
    · exact .inl hg
    have h3 : b = 3 → Calm G := by
      rintro rfl; exact ⟨h3 rfl, hg⟩
    right
    match L, hL, hb, hE with
    | [], _, _, hE =>
      have hd : G = [] ∨ 1 ≤ b / 3 := by
        rcases hE rfl with h | h
        · right; omega
        · exact .inl h
      by_cases h0 : b % 3 = 0
      · refine ⟨.C [] 4 (twos (b / 3) G), by simp [next, h0], .c trivial (clean_twos _ hG) (by omega) (by simp) ?_ (by omega)
          (by omega)⟩
        intro G' e
        rcases hd with rfl | hd
        · match b / 3, e with
          | 0, e => cases e
          | k + 1, e => cases e
        · match b / 3, hd, e with
          | k + 1, _, e => cases e
      · refine ⟨.F [4] (twos (b / 3) G), by simp [next, h0], .f (by simp) (Nat.le_refl 4) (clean_twos _ hG) fun _ => ?_⟩
        rcases hd with rfl | hd
        · match b / 3 with
          | 0 => exact id
          | k + 1 => exact id
        · exact one_twos hd _
    | 0 :: _, hL, _, _ => have := blocks_two hL; omega
    | (p + 1) :: L, hL, hb, _ =>
      have hb := hb (by simp)
      have hp := blocks_two hL
      have last : L = [] → 3 ≤ p := fun e => by have := blocks_last hL e; omega
      by_cases h0 : b % 3 = 0
      · exact ⟨.R L p (1 :: twos (b / 3) G), by simp [next, h0], .r (blocks_tail hL) (clean_one h0 hb h3 hG)
          (fun _ => by omega) (fun e => .inl (last e)) (fun _ => show (1 : Nat) ≤ 2 by omega)⟩
      · by_cases h1 : b % 3 = 1
        · exact ⟨.R L p (twos (b / 3 + 1) G), by simp [next, h1], .r (blocks_tail hL) (clean_twos _ hG) (fun _ => by omega)
            (fun e => .inl (last e)) (fun _ => Nat.le_refl 2)⟩
        · refine ⟨.F ((p + 1 + 4) :: L) (twos (b / 3) G), by simp [next, h0, h1], .f (by simp)
            (blocks_big (by omega) (blocks_tail hL)) (clean_twos _ hG) fun e => ?_⟩
          simp at e
  | @r3 L b G hne hL hG hb =>
    right
    match L, hne, hL with
    | [], hne, _ => exact absurd rfl hne
    | p :: L, _, hL =>
      have hp := blocks_two hL
      have hB : Blocks ((p + 4) :: L) := blocks_big (by omega) (blocks_tail hL)
      have hp0 : p ≠ 0 := by omega
      obtain ⟨p, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
      rcases hb with rfl | rfl
      · exact ⟨_, rfl, .f3 (by simp) hB hG⟩
      · exact ⟨_, rfl, .f23 (by simp) hB hG⟩
  | @f3 L G hne hL hG =>
    right
    match L, hne with
    | [], hne => exact absurd rfl hne
    | b :: L, _ => exact ⟨_, rfl, .f (by simp) (blocks_cons (by simp) (by omega) hL) hG (by simp)⟩
  | @f23 L G hne hL hG => exact .inr ⟨_, rfl, .c3 hL hG⟩
  | @c3 L G hL hG =>
    exact .inr ⟨_, rfl, .c (blocks_big (by omega) hL) hG (by omega) (by simp) (fun _ _ => .inl rfl) (by omega)
      (fun _ _ _ _ => rfl)⟩
  | @x1 L Z hL hZ hs => exact .inr ⟨_, rfl, .x2 hL hZ hs⟩
  | @x2 L Z hL hZ hs => exact .inr ⟨_, rfl, .x3 hL hZ hs⟩
  | @x3 L Z hL hZ hs =>
    right
    match L, hL with
    | [], _ => exact ⟨_, rfl, .x4 (by simp) (Nat.le_refl 4) hZ hs⟩
    | 0 :: _, hL => have := blocks_two hL; omega
    | (p + 1) :: L, hL => exact ⟨_, rfl, .x4 (by simp) (blocks_big (by omega) (blocks_tail hL)) hZ hs⟩
  | @x4 L Z hne hL hZ hs => exact .inr ⟨_, rfl, .x5 hL hZ hs⟩
  | @x5 L Z hL hZ hs => exact .inr ⟨_, rfl, .x6 hL hZ hs⟩
  | @x6 L Z hL hZ hs =>
    exact .inr ⟨_, rfl, .f (by simp) (blocks_big (by omega) hL) ⟨.inr (.inr rfl), hs, hZ⟩ (by simp)⟩

/-- The gaps 1 2 1 next to the head on its way back are what a block 4 with a gap 1 next to it leaves. -/
theorem gate_before (b : Nat) (G : List Nat) (hb : b % 3 = 0) (h1 : 1 ≤ b) (ht : Twin (1 :: twos (b / 3) G)) :
    b = 3 ∧ One G := by
  match hk : b / 3, ht with
  | 0, _ => omega
  | 1, ht =>
    refine ⟨by omega, ?_⟩
    match G, ht with
    | 1 :: _, _ => trivial
  | k + 2, ht => exact absurd ht id

/-- **If the gate never comes, the machine never halts.** -/
theorem not_halts_of_no_gate {t : Trip} (ht : t.Tidy) (h : ∀ n t', nexts n t = some t' → ¬ t'.Gate) :
    ¬ TM.Halts trans t.cfg := by
  have key : ∀ n (t : Trip), t.Tidy → (∀ n t', nexts n t = some t' → ¬ t'.Gate) → ∃ t', nexts n t = some t' := by
    intro n
    induction n with
    | zero => intro t _ _; exact ⟨t, rfl⟩
    | succ n ih =>
      intro t ht h
      rcases tidy_next ht with hb | ⟨u, hu, gu⟩
      · exact absurd hb (h 0 t rfl)
      · obtain ⟨t', h'⟩ := ih u gu fun m t' hm => h (m + 1) t' (by simp [nexts, hu, hm])
        exact ⟨t', by simp [nexts, hu, h']⟩
  exact not_halts fun n => key n t ht h

theorem starts_tidy : startA.Tidy ∧ startB.Tidy ∧ startC.Tidy ∧ startE.Tidy :=
  ⟨.r trivial trivial (by simp) (by simp) (by simp), .c trivial trivial (by simp) (by simp) (by simp) (by simp) (by simp),
   .c trivial trivial (by simp) (by simp) (by simp) (by simp) (by simp), .r trivial trivial (by simp) (by simp) (by simp)⟩

/-- **All four machines.**  If the gate never comes from the four starting positions, none of the four holdouts halts. -/
theorem four_of_no_gate
    (hA : ∀ n t, nexts n startA = some t → ¬ t.Gate) (hB : ∀ n t, nexts n startB = some t → ¬ t.Gate)
    (hC : ∀ n t, nexts n startC = some t → ¬ t.Gate) (hE : ∀ n t, nexts n startE = some t → ¬ t.Gate) :
    ¬ TM.Halts trans (TM.blankCfg .A) ∧ ¬ TM.Halts trans (TM.blankCfg .B) ∧
    ¬ TM.Halts trans (TM.blankCfg .C) ∧ ¬ TM.Halts trans (TM.blankCfg .E) :=
  have ⟨a, b, c, e⟩ := starts_tidy
  ⟨not_halts_of_reaches from_A (not_halts_of_no_gate a hA), not_halts_of_reaches from_B (not_halts_of_no_gate b hB),
   not_halts_of_reaches from_C (not_halts_of_no_gate c hC), not_halts_of_reaches from_E (not_halts_of_no_gate e hE)⟩

end H156554

#print axioms H156554.four_of_no_gate
