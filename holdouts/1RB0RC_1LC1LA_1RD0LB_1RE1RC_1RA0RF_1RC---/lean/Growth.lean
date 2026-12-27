import Gate

/-!
# A stop needs the block above a bare 4 to grow twice

An earlier event than the gate of `Gate.lean`, and a simpler invariant.  A block 4 is *bare* when it stands on a block other than a 6
(and is not the farthest block).  Such a block is made only by a gap 4, and the block above it is then a 2.

* `Trip.Safe` is an invariant: after a gap 1 there are two gaps 2, after a gap 4 there is one, and a bare block 4 carries a 2 or a 6.
* `Trip.Second`: the head comes back onto a wall (3, 6, 9, ...) that stands on a block 6 on a bare block 4.  The 6 was a 2 that has
  grown once; here it would become a 10.
* `safe_next`: from a safe position one rule leads to a safe position, unless the second growth is there.
  `four_of_no_second`: if it never comes from the four starting positions, none of the four holdouts halts.
* `Fair G`: the gaps `G` are made of the words 2 2, 4 2 and 1 2 2.  Over a fair list the head goes out and simply comes back, with a
  fair list again (`fair_back`).  So a first growth with fair gaps ahead leads nowhere: the head comes back onto the 6, the 4 becomes
  an 8, and the bare block is gone (`fair_growth`).
-/

namespace H156554

open TM

/-- Words 2 2, 4 2 and 1 2 2 only. -/
def Fair : List Nat → Prop
  | [] => True
  | 2 :: 2 :: G => Fair G
  | 4 :: 2 :: G => Fair G
  | 1 :: 2 :: 2 :: G => Fair G
  | _ => False

/-- After a gap 1 two gaps 2, after a gap 4 one, and no other gaps than 1, 2, 4. -/
def Spaced : List Nat → Prop
  | [] => True
  | 2 :: G => Spaced G
  | 4 :: 2 :: G => Spaced G
  | 1 :: 2 :: 2 :: G => Spaced G
  | _ => False

/-- The nearest block is a bare 4. -/
def Bare : List Nat → Prop
  | 4 :: x :: _ => x ≠ 6
  | _ => False

/-- Blocks of 2 or more, the farthest 4 or more, and a bare 4 carries a 2 or a 6. -/
def Caps : List Nat → Prop
  | [] => True
  | [b] => 4 ≤ b
  | b :: L => 2 ≤ b ∧ (Bare L → b = 2 ∨ b = 6) ∧ Caps L

/-- **The second growth**: a wall on a block 6 on a bare block 4. -/
def Trip.Second : Trip → Prop
  | .R (6 :: L) b _ => Bare L ∧ b % 3 = 2
  | _ => False

theorem nexts_add (a b : Nat) : ∀ {t u : Trip}, nexts a t = some u → nexts (a + b) t = nexts b u := by
  induction a with
  | zero => intro t u h; cases h; simp
  | succ a ih =>
    intro t u h
    cases hs : next t with
    | none => simp [nexts, hs] at h
    | some v =>
      simp only [nexts, hs, Option.bind_some] at h
      rw [show a + 1 + b = a + b + 1 by omega]
      simp only [nexts, hs, Option.bind_some]
      exact ih h

/-- **Over a fair list the head goes out and comes back**, and the list stays fair. -/
theorem fair_back : ∀ (G L : List Nat), L ≠ [] → Fair G →
    ∃ n b L' G', L = (b + 1) :: L' ∧ nexts n (.F L G) = some (.R L' b G') ∧ Fair G' ∨ (∃ L', L = 0 :: L')
  | G, [], h, _ => absurd rfl h
  | G, 0 :: L, _, _ => ⟨0, 0, [], [], .inr ⟨L, rfl⟩⟩
  | [], (b + 1) :: L, _, _ => ⟨2, b, L, [2, 2], .inl ⟨rfl, rfl, trivial⟩⟩
  | 2 :: 2 :: G, (b + 1) :: L, _, h => by
    obtain ⟨n, c, L', G', ⟨e, hn, hG⟩ | ⟨_, e⟩⟩ := fair_back G (5 :: (b + 1) :: L) (by simp) h
    · cases e
      refine ⟨2 + (n + 1), b, L, 2 :: 2 :: G', .inl ⟨rfl, ?_, hG⟩⟩
      rw [nexts_add 2 (n + 1) (u := .F (5 :: (b + 1) :: L) G) rfl, nexts_add n 1 hn]; rfl
    · cases e
  | 4 :: 2 :: G, (b + 1) :: L, _, h => by
    obtain ⟨n, c, L', G', ⟨e, hn, hG⟩ | ⟨_, e⟩⟩ := fair_back G (2 :: 4 :: (b + 1) :: L) (by simp) h
    · cases e
      refine ⟨2 + (n + 2), b, L, 1 :: 2 :: 2 :: G', .inl ⟨rfl, ?_, hG⟩⟩
      rw [nexts_add 2 (n + 2) (u := .F (2 :: 4 :: (b + 1) :: L) G) rfl, nexts_add n 2 hn]; rfl
    · cases e
  | 1 :: 2 :: 2 :: G, (b + 1) :: L, _, h => ⟨1, b, L, 4 :: 2 :: G, .inl ⟨rfl, rfl, h⟩⟩

/-- **A first growth with fair gaps ahead leads nowhere**: the bare 4 becomes an 8. -/
theorem fair_growth (x b : Nat) (L G : List Nat) (hb : b % 3 = 2) (hF : Fair (twos (b / 3) G)) :
    ∃ n G', nexts n (.R (2 :: 4 :: x :: L) b G) = some (.F (8 :: x :: L) (2 :: G')) ∧ Fair G' := by
  obtain ⟨n, c, L', G', ⟨e, h, hG⟩ | ⟨_, e⟩⟩ := fair_back _ (6 :: 4 :: x :: L) (by simp) hF
  · cases e
    refine ⟨1 + (n + 1), G', ?_, hG⟩
    rw [nexts_add 1 (n + 1) (u := .F (6 :: 4 :: x :: L) (twos (b / 3) G)) (by simp [nexts, next, hb]), nexts_add n 1 h]
    rfl
  · cases e

theorem good_twos (k : Nat) {G : List Nat} (h : Spaced G) : Spaced (twos k G) := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih

theorem caps_cons {b : Nat} {L : List Nat} (hne : L ≠ []) (hb : 2 ≤ b) (h : Bare L → b = 2 ∨ b = 6) (hL : Caps L) :
    Caps (b :: L) := by
  cases L with
  | nil => exact absurd rfl hne
  | cons a L => exact ⟨hb, h, hL⟩

theorem caps_tail {b : Nat} {L : List Nat} (h : Caps (b :: L)) : Caps L := by
  cases L with
  | nil => trivial
  | cons a L => exact h.2.2

theorem caps_two {b : Nat} {L : List Nat} (h : Caps (b :: L)) : 2 ≤ b := by
  cases L with
  | nil => exact Nat.le_trans (by decide) h
  | cons a L => exact h.1

theorem caps_bare {b : Nat} {L : List Nat} (h : Caps (b :: L)) : Bare L → b = 2 ∨ b = 6 := by
  cases L with
  | nil => exact fun h => h.elim
  | cons a L => exact h.2.1

theorem caps_last {b : Nat} (h : Caps [b]) : 4 ≤ b := h

/-- A wall lets the block under it grow by 4. -/
theorem caps_grow {b : Nat} {L : List Nat} (h : Caps (b :: L)) (hb : b = 6 → ¬ Bare L) : Caps ((b + 4) :: L) := by
  cases L with
  | nil => exact Nat.le_add_left 4 b
  | cons a L =>
    refine ⟨by omega, fun x => .inr ?_, h.2.2⟩
    rcases h.2.1 x with e | e
    · omega
    · exact absurd x (hb e)

theorem not_bare {b : Nat} (L : List Nat) (h : b ≠ 4) : ¬ Bare (b :: L) := by
  intro x
  match b, L, x with
  | 4, _ :: _, _ => exact h rfl

/-- The safe positions. -/
inductive Trip.Safe : Trip → Prop
  | f {L G} (hne : L ≠ []) (hL : Caps L) (hB : ¬ Bare L) (hG : Spaced G) : Safe (.F L G)
  | f3 {L G} (hne : L ≠ []) (hL : Caps L) (hB : ¬ Bare L) (hG : Spaced G) : Safe (.F L (3 :: G))
  | f23 {L G} (hne : L ≠ []) (hL : Caps L) (hB : ¬ Bare L) (hG : Spaced G) : Safe (.F L (2 :: 3 :: G))
  | f212 {L G} (hne : L ≠ []) (hL : Caps L) (hB : ¬ Bare L) (hG : Spaced G) : Safe (.F L (2 :: 1 :: 2 :: G))
  | c3 {L G} (hne : L ≠ []) (hL : Caps L) (hB : ¬ Bare L) (hG : Spaced G) : Safe (.C L 3 G)
  | c33 {L G} (hne : L ≠ []) (hL : Caps L) (hB : ¬ Bare L) (hG : Spaced G) : Safe (.C L 3 (3 :: G))
  | c312 {L G} (hne : L ≠ []) (hL : Caps L) (hB : ¬ Bare L) (hG : Spaced G) : Safe (.C L 3 (1 :: 2 :: G))
  | c5 {L G} (hne : L ≠ []) (hL : Caps L) (hB : ¬ Bare L) (hG : Spaced G) : Safe (.C L 5 (2 :: G))
  | c0 {L G} (hne : L ≠ []) (hL : Caps L) (hG : Spaced G) : Safe (.C L 0 (2 :: G))
  | c06 {L G} (hL : Caps (6 :: L)) (hG : Spaced G) : Safe (.C (6 :: L) 0 G)
  | c2 {L G} (hL : Caps (6 :: L)) (hG : Spaced G) : Safe (.C (6 :: L) 2 (2 :: G))
  | e {o} : Safe (.C [] o [])
  | e4 {G} (hG : Spaced G) : Safe (.C [] 4 (2 :: G))
  | r0 {b G} (hG : Spaced G) (hb : 3 ≤ b ∨ G = []) : Safe (.R [] b G)
  | r {L b G} (hne : L ≠ []) (hL : Caps ((b + 1) :: L)) (hG : Spaced G) (h3 : b = 3 → Six L ∨ ∃ G', G = 2 :: G') : Safe (.R L b G)
  | r3 {L b G} (hne : L ≠ []) (hL : Caps L) (hB : ¬ Bare L) (hG : Spaced G) (hb : b = 2 ∨ b = 5) : Safe (.R L b (3 :: G))
  | r12 {L G} (hL : Caps (6 :: L)) (hG : Spaced G) : Safe (.R L 5 (1 :: 2 :: G))

/-- One rule leads to a safe position. -/
def Trip.Goes (t : Trip) : Prop := ∃ t', next t = some t' ∧ t'.Safe

theorem goes_one {t t' : Trip} (h : next t = some t') (hs : t'.Safe) : t.Goes := ⟨t', h, hs⟩

/-- A wall on the block `p`: that block grows by 4 and the head goes out. -/
theorem wall_goes {p b : Nat} {L G : List Nat} (hL : Caps (p :: L)) (hb : b % 3 = 2) (hf : ¬ (Trip.R (p :: L) b G).Second)
    (hs : Caps ((p + 4) :: L) → (Trip.F ((p + 4) :: L) (twos (b / 3) G)).Safe) : (Trip.R (p :: L) b G).Goes :=
  goes_one (by simp [next, hb]) (hs (caps_grow hL (by rintro rfl hB; exact hf ⟨hB, hb⟩)))

/-- **A safe position leads to a safe position, unless the second growth is there.** -/
theorem safe_next {t : Trip} (h : t.Safe) : t.Second ∨ t.Goes := by
  by_cases hf : t.Second
  · exact .inl hf
  right
  cases h with
  | @f L G hne hL hB hG =>
    match L, hne, hL, hB with
    | [], hne, _, _ => exact absurd rfl hne
    | 0 :: _, _, hL, _ => have := caps_two hL; omega
    | (b + 1) :: L, _, hL, hB =>
      match G, hG with
      | [], _ => exact goes_one rfl (.r (by simp) (caps_cons (by simp) (by decide) (fun h => absurd h hB) hL) trivial (by simp))
      | 2 :: G, hG => exact goes_one rfl (.c3 (by simp) hL hB hG)
      | 4 :: 2 :: G, hG => exact goes_one rfl (.c0 (by simp) (caps_cons (by simp) (by decide) (fun h => absurd h hB) hL) hG)
      | 1 :: 2 :: 2 :: G, hG =>
        have hn : next (.F ((b + 1) :: L) (1 :: 2 :: 2 :: G)) = some (.R L b (4 :: 2 :: G)) := rfl
        match L, hL, hB, hn with
        | [], hL, _, hn => exact goes_one hn (.r0 hG (.inl (by have := caps_last hL; omega)))
        | x :: L, hL, hB, hn =>
          refine goes_one hn (.r (by simp) hL hG fun e => .inl ?_)
          subst e
          exact congrArg some (Classical.byContradiction fun h => hB h)
  | @f3 L G hne hL hB hG =>
    match L, hne with
    | b :: L, _ => exact goes_one rfl (.f (by simp) (caps_cons (by simp) (by decide) (fun h => absurd h hB) hL) (not_bare _ (by decide)) hG)
  | f23 hne hL hB hG => exact goes_one rfl (.c33 hne hL hB hG)
  | f212 hne hL hB hG => exact goes_one rfl (.c312 hne hL hB hG)
  | @c3 L G hne hL hB hG =>
    match G, hG with
    | [], _ => exact goes_one rfl (.r hne (caps_cons hne (by decide) (fun h => absurd h hB) hL) trivial (by simp))
    | 2 :: G, hG => exact goes_one rfl (.f (by simp) (caps_cons hne (by decide) (fun h => absurd h hB) hL) (not_bare _ (by decide)) hG)
    | 4 :: 2 :: G, hG => exact goes_one rfl (.r3 hne hL hB hG (.inr rfl))
    | 1 :: 2 :: 2 :: G, hG => exact goes_one rfl (.c5 hne hL hB (G := 2 :: G) hG)
  | c33 hne hL hB hG => exact goes_one rfl (.c06 (caps_cons hne (by decide) (fun h => absurd h hB) hL) hG)
  | c312 hne hL hB hG => exact goes_one rfl (.c5 hne hL hB hG)
  | c5 hne hL hB hG => exact goes_one rfl (.f (by simp) (caps_cons hne (by decide) (fun h => absurd h hB) hL) (not_bare _ (by decide)) hG)
  | c0 hne hL hG => exact goes_one rfl (.f (by simp) (caps_cons hne (by decide) (fun _ => .inl rfl) hL) (not_bare _ (by decide)) hG)
  | @c06 L G hL hG =>
    have h6 := not_bare L (b := 6) (by decide)
    match G, hG with
    | [], _ => exact goes_one rfl (.r (by simp) (caps_cons (by simp) (by decide) (fun h => absurd h h6) hL) trivial fun _ => .inl rfl)
    | 2 :: G, hG => exact goes_one rfl (.f (by simp) (caps_cons (by simp) (by decide) (fun h => absurd h h6) hL) (not_bare _ (by decide)) hG)
    | 4 :: 2 :: G, hG => exact goes_one rfl (.r3 (by simp) hL h6 hG (.inl rfl))
    | 1 :: 2 :: 2 :: G, hG => exact goes_one rfl (.c2 (G := 2 :: G) hL hG)
  | @c2 L G hL hG =>
    exact goes_one rfl (.f (by simp) (caps_cons (by simp) (by decide) (fun h => absurd h (not_bare L (by decide))) hL) (fun h => h rfl) hG)
  | e => exact goes_one rfl (.r0 trivial (.inr rfl))
  | e4 hG => exact goes_one rfl (.f (by simp) (show 4 ≤ 6 by decide) (not_bare _ (by decide)) hG)
  | @r0 b G hG hb =>
    by_cases h0 : b % 3 = 0
    · have hn : next (.R [] b G) = some (.C [] 4 (twos (b / 3) G)) := by simp [next, h0]
      match hk : b / 3 with
      | 0 =>
        rw [hk] at hn
        rcases hb with hb | rfl
        · omega
        · exact goes_one hn .e
      | k + 1 => rw [hk] at hn; exact goes_one hn (.e4 (good_twos k hG))
    · exact goes_one (t' := .F [4] (twos (b / 3) G)) (by simp [next, h0]) (.f (by simp) (Nat.le_refl 4) id (good_twos _ hG))
  | @r L b G hne hL hG h3 =>
    match L, hne, hL, h3 with
    | [], hne, _, _ => exact absurd rfl hne
    | 0 :: _, _, hL, _ => have := caps_two (caps_tail hL); omega
    | (p + 1) :: L, _, hL, h3 =>
      have hb := caps_two hL
      have hp := caps_tail hL
      -- what the head leaves in front of the block `p + 1`
      have back : ∀ G', Spaced G' → (∃ Z, G' = 2 :: Z) ∨ b % 3 = 0 → (Trip.R L p G').Safe := by
        intro G' hG' h
        match L, hp, hL with
        | [], hp, _ => exact .r0 hG' (.inl (by have := caps_last hp; omega))
        | x :: L, hp, hL =>
          refine .r (by simp) hp hG' fun e => ?_
          subst e
          rcases h with h | h
          · exact .inr h
          · exact .inl (congrArg some (Classical.byContradiction fun hx => (by have := caps_bare hL hx; omega)))
      by_cases h0 : b % 3 = 0
      · have hn : next (.R ((p + 1) :: L) b G) = some (.R L p (1 :: twos (b / 3) G)) := by simp [next, h0]
        match hk : b / 3 with
        | 0 => omega
        | 1 =>
          rw [hk] at hn
          rcases h3 (by omega) with h6 | ⟨Z, rfl⟩
          · have : p = 5 := by simpa [Six] using h6
            subst this
            exact goes_one hn (.r12 hp hG)
          · exact goes_one hn (back (1 :: 2 :: 2 :: Z) hG (.inr h0))
        | k + 2 => rw [hk] at hn; exact goes_one hn (back (1 :: 2 :: 2 :: twos k G) (good_twos k hG) (.inr h0))
      · by_cases h1 : b % 3 = 1
        · exact goes_one (t' := .R L p (twos (b / 3 + 1) G)) (by simp [next, h1]) (back _ (good_twos _ hG) (.inl ⟨_, rfl⟩))
        · exact wall_goes hp (by omega) hf fun hC => .f (by simp) hC (not_bare _ (by omega)) (good_twos _ hG)
  | @r3 L b G hne hL hB hG hb =>
    match L, hne, hL with
    | [], hne, _ => exact absurd rfl hne
    | p :: L, _, hL =>
      have hp := caps_two hL
      rcases hb with rfl | rfl
      · exact wall_goes hL rfl hf fun hC => .f3 (by simp) hC (not_bare _ (by omega)) hG
      · exact wall_goes hL rfl hf fun hC => .f23 (by simp) hC (not_bare _ (by omega)) hG
  | @r12 L G hL hG =>
    match L, hL with
    | [], _ => exact goes_one rfl (.f212 (by simp) (Nat.le_refl 4) id hG)
    | p :: L, hL =>
      have hL := caps_tail hL
      have hp := caps_two hL
      exact wall_goes hL rfl hf fun hC => .f212 (by simp) hC (not_bare _ (by omega)) hG

/-- **If the second growth never comes, the machine never halts.** -/
theorem not_halts_of_no_second {t : Trip} (ht : t.Safe) (h : ∀ n t', nexts n t = some t' → ¬ t'.Second) :
    ¬ TM.Halts trans t.cfg := by
  have key : ∀ n (t : Trip), t.Safe → (∀ n t', nexts n t = some t' → ¬ t'.Second) → ∃ t', nexts n t = some t' := by
    intro n
    induction n with
    | zero => intro t _ _; exact ⟨t, rfl⟩
    | succ n ih =>
      intro t ht h
      rcases safe_next ht with hb | ⟨u, hu, gu⟩
      · exact absurd hb (h 0 t rfl)
      · obtain ⟨t', h'⟩ := ih u gu fun m t' hm => h (m + 1) t' (by simp [nexts, hu, hm])
        exact ⟨t', by simp [nexts, hu, h']⟩
  exact not_halts fun n => key n t ht h

/-- **All four machines.**  If the second growth never comes from the four starting positions, none of the four holdouts halts. -/
theorem four_of_no_second
    (hA : ∀ n t, nexts n startA = some t → ¬ t.Second) (hB : ∀ n t, nexts n startB = some t → ¬ t.Second)
    (hC : ∀ n t, nexts n startC = some t → ¬ t.Second) (hE : ∀ n t, nexts n startE = some t → ¬ t.Second) :
    ¬ TM.Halts trans (TM.blankCfg .A) ∧ ¬ TM.Halts trans (TM.blankCfg .B) ∧
    ¬ TM.Halts trans (TM.blankCfg .C) ∧ ¬ TM.Halts trans (TM.blankCfg .E) :=
  ⟨not_halts_of_reaches from_A (not_halts_of_no_second (.r0 trivial (.inr rfl)) hA),
   not_halts_of_reaches from_B (not_halts_of_no_second .e hB),
   not_halts_of_reaches from_C (not_halts_of_no_second .e hC),
   not_halts_of_reaches from_E (not_halts_of_no_second (.r0 trivial (.inr rfl)) hE)⟩

end H156554

#print axioms H156554.four_of_no_second
