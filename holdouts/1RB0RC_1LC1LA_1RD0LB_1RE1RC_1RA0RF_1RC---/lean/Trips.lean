import Reader

/-!
# The whole machine as fourteen trip rules, state C included

`Law.lean` has a rule for every turn and every gap, with the return trip cut into pieces of three cells.  Here a
configuration at a boundary between blocks is one of three things, on a tape that is blank beyond the two lists:

* `F L G`: the head goes out in state F over the gaps `G`, with the closed blocks `L` behind it;
* `C L o G`: the same in state C, with an open block of `o` cells next to the head;
* `R L b G`: the head comes back onto a block of `b + 1` cells, with the blocks `L` behind that one.

`next` is one trip rule.  On the way back only the block length modulo 3 matters:
a block `3k + 2` is crossed and leaves `k + 1` gaps 2; a block `3k + 1` leaves `k` gaps 2 and then a gap 1; a block
`3k` is a wall: it leaves `k - 1` gaps 2, the block behind it grows by 4, and the head goes out again in F.

`next_sound`: every trip rule is a run of the machine of one step or more.  On the lists that occur, `next` gives
`none` only at three patterns (`good_next`): F at the gaps 1 3 or 1 4, and C at the gaps 4 4, where a gap of 5 or 6
would be made.  So if none of the three ever comes up, the machine never halts (`not_halts_of_no_bad`).  The game says nothing by itself about whether `none` is reached.
-/

namespace H156554

open TM

/-- `k` gaps 2 in front of the gaps `G`. -/
def twos : Nat → List Nat → List Nat
  | 0, G => G
  | k + 1, G => 2 :: twos k G

theorem twos_snoc (k : Nat) (G : List Nat) : twos k (2 :: G) = twos (k + 1) G := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [twos] at ih ⊢; rw [ih]

/-- A configuration of the trip game. -/
inductive Trip where
  | F (L G : List Nat)
  | C (L : List Nat) (o : Nat) (G : List Nat)
  | R (L : List Nat) (b : Nat) (G : List Nat)
  deriving DecidableEq, Repr

/-- The head going out in state `q`, blank tape beyond the lists. -/
def out (q : St) (L : List Nat) (o : Nat) : List Nat → Config
  | [] => rce q L o blank
  | g :: G => rc q L o g G blank blank

/-- The machine configuration that a trip configuration stands for. -/
def Trip.cfg : Trip → Config
  | .F L G => out .F L 0 G
  | .C L o G => out .C L o G
  | .R L b G => bc L b 1 G blank blank

/-- One trip rule. -/
def next : Trip → Option Trip
  | .F L [] => some (.R L 4 [])
  | .F ((b + 1) :: L) [1] => some (.R L b [])
  | .F ((b + 1) :: L) (1 :: g :: G) => if g ≤ 2 then some (.R L b ((g + 2) :: G)) else none
  | .F L (2 :: G) => some (.C L 3 G)
  | .F L (3 :: G) => some (.F (3 :: L) G)
  | .F L (4 :: G) => some (.C (4 :: L) 0 G)
  | .C L o [] => some (.R L (o + 3) [])
  | .C L o (1 :: G) => some (.C L (o + 2) G)
  | .C L o (2 :: G) => some (.F ((o + 2) :: L) G)
  | .C L o (3 :: G) => some (.C ((o + 3) :: L) 0 G)
  | .C L o [4] => some (.R L (o + 2) [])
  | .C L o (4 :: g :: G) => if g ≤ 3 then some (.R L (o + 2) ((g + 1) :: G)) else none
  | .R L b G =>
    if b % 3 = 0 then
      match L with
      | [] => some (.C [] 4 (twos (b / 3) G))
      | 0 :: _ => none
      | (p + 1) :: L => some (.R L p (1 :: twos (b / 3) G))
    else if b % 3 = 1 then
      match L with
      | [] => some (.F [4] (twos (b / 3) G))
      | 0 :: _ => none
      | (p + 1) :: L => some (.R L p (twos (b / 3 + 1) G))
    else
      match L with
      | [] => some (.F [4] (twos (b / 3) G))
      | p :: L => some (.F ((p + 4) :: L) (twos (b / 3) G))
  | _ => none

/-- `c` reaches `d` in one step or more. -/
def Runs (c d : Config) : Prop := ∃ n, steps (n + 1) c = some d

theorem Runs.then {a b c : Config} : Runs a b → Reaches b c → Runs a c := by
  rintro ⟨n, h⟩ ⟨m, k⟩
  exact ⟨n + m, by rw [show n + m + 1 = n + 1 + m by omega]; exact TM.steps_seq H156554.trans h k⟩

theorem Reaches.runs {a b c : Config} : Reaches a b → Runs b c → Runs a c := by
  rintro ⟨n, h⟩ ⟨m, k⟩
  exact ⟨n + m, (TM.steps_seq H156554.trans h k : steps (n + (m + 1)) a = some c)⟩

/-- The way back over `3k` cells of a block: `k` gaps 2. -/
theorem triples (L : List Nat) (r : Nat) (X Y : Tape) (k : Nat) (G : List Nat) :
    Reaches (bc L (3 * k + r) 1 G X Y) (bc L r 1 (twos k G) X Y) := by
  induction k generalizing G with
  | zero => exact ⟨0, by simp [twos]⟩
  | succ k ih =>
    refine .trans ⟨5, ?_⟩ (twos_snoc k G ▸ ih (2 :: G))
    · rw [show 3 * (k + 1) + r = 3 * k + r + 3 by omega]; exact b_triple L _ 1 G X Y

/-- State D behind a block, on a gap 1: the block closes and state F goes on. -/
theorem d_out (L : List Nat) (o : Nat) (G : List Nat) :
    Runs (rc .D L o 1 G blank blank) (out .F ((o + 1) :: L) 0 G) := by
  cases G with
  | nil => exact ⟨1, d_gap1_last L o blank⟩
  | cons g G => exact ⟨1, d_gap1 L o g G blank blank⟩

/-- State C on a gap 1. -/
theorem c_out1 (L : List Nat) (o : Nat) (G : List Nat) :
    Runs (rc .C L o 1 G blank blank) (out .C L (o + 2) G) := by
  cases G with
  | nil => exact ⟨1, c_gap1_last L o blank⟩
  | cons g G => exact ⟨1, c_gap1 L o g G blank blank⟩

/-- State C on a gap 2. -/
theorem c_out2 (L : List Nat) (o : Nat) (G : List Nat) :
    Runs (rc .C L o 2 G blank blank) (out .F ((o + 2) :: L) 0 G) := by
  cases G with
  | nil => exact ⟨2, c_gap2_last L o blank⟩
  | cons g G => exact ⟨2, c_gap2 L o g G blank blank⟩

/-- State C on a gap 3. -/
theorem c_out3 (L : List Nat) (o : Nat) (G : List Nat) :
    Runs (rc .C L o 3 G blank blank) (out .C ((o + 3) :: L) 0 G) := by
  cases G with
  | nil => exact ⟨3, c_gap3_last L o blank⟩
  | cons g G => exact ⟨3, c_gap3 L o g G blank blank⟩

/-- The first cell of a gap in state F, then on in state C. -/
theorem f_then {L : List Nat} {g : Nat} {G : List Nat} {d : Config}
    (h : Runs (rc .C L 1 g G blank blank) d) : Runs (rc .F L 0 (g + 1) G blank blank) d :=
  Reaches.runs ⟨1, f_step L 0 g G blank blank⟩ h

/-- State C at the end of the tape: a block of `o + 4` closes and the head comes back onto it. -/
theorem c_end_run (L : List Nat) (o : Nat) : Runs (rce .C L o blank) (bc L (o + 3) 1 [] blank blank) :=
  Runs.then ⟨3, c_end L o blank⟩ ⟨_, b_zero_inf L (o + 3) blank⟩

/-- **State C on a gap 4 turns**: it leaves a block of `o + 3`, and the next gap grows by 1. -/
theorem c_turn (L : List Nat) (o g : Nat) (G : List Nat) :
    Runs (rc .C L o 4 (g :: G) blank blank) (bc L (o + 2) 1 ((g + 1) :: G) blank blank) :=
  Runs.then ⟨3, c_turn4 L o g G blank blank⟩ ⟨_, b_triple L (o + 2) g G blank blank⟩

theorem c_turn_last (L : List Nat) (o : Nat) :
    Runs (rc .C L o 4 [] blank blank) (bc L (o + 2) 1 [] blank blank) :=
  Runs.then ⟨3, c_turn4_last L o blank⟩ ⟨_, b_triple_inf L (o + 2) blank⟩

/-- **Every trip rule is a run of the machine.** -/
theorem next_sound {t t' : Trip} (h : next t = some t') : Runs t.cfg t'.cfg := by
  unfold next at h
  split at h
  · cases h; exact Reaches.runs ⟨1, f_end _ 0 blank⟩ (c_end_run _ 1)
  · cases h
    exact f_then (Runs.then ⟨0, c_turn0_last _ 1 blank⟩ ⟨_, b_one_inf _ _ blank⟩)
  · split at h
    · cases h
      exact f_then (Runs.then ⟨0, c_turn0 _ 1 _ _ blank blank⟩ ⟨_, b_one _ _ _ _ blank blank⟩)
    · cases h
  · cases h; exact f_then (c_out1 _ 1 _)
  · cases h; exact f_then (c_out2 _ 1 _)
  · cases h; exact f_then (c_out3 _ 1 _)
  · cases h; exact c_end_run _ _
  · cases h; exact c_out1 _ _ _
  · cases h; exact c_out2 _ _ _
  · cases h; exact c_out3 _ _ _
  · cases h; exact c_turn_last _ _
  · split at h
    · cases h; exact c_turn _ _ _ _
    · cases h
  · rename_i L b G
    have hb := triples L (b % 3) blank blank (b / 3) G
    rw [Nat.div_add_mod] at hb
    split at h
    · rename_i r
      rw [r] at hb
      split at h
      · cases h
        exact Reaches.runs (.trans hb ⟨_, b_turn0_end' 1 _ blank⟩) (c_out1 _ 2 _)
      · cases h
      · cases h
        exact Reaches.runs hb ⟨1, b_zero _ _ 1 _ blank blank⟩
    · split at h
      · rename_i r
        rw [r] at hb
        split at h
        · cases h
          exact Reaches.runs (.trans hb ⟨_, b_turn1_end' 1 _ blank⟩) (d_out _ 3 _)
        · cases h
        · cases h
          exact Reaches.runs hb ⟨6, b_one _ _ 1 _ blank blank⟩
      · have r : b % 3 = 2 := by omega
        rw [r] at hb
        split at h
        · cases h
          exact Reaches.runs (.trans hb ⟨_, b_turn2_end 1 _ blank⟩) (d_out _ 3 _)
        · cases h
          exact Reaches.runs (.trans hb ⟨_, b_turn2 _ _ 1 _ blank blank⟩) (d_out _ _ _)
  · cases h

/-- `n` trip rules. -/
def nexts : Nat → Trip → Option Trip
  | 0, t => some t
  | n + 1, t => (next t).bind (nexts n)

/-- `n` trip rules are at least `n` machine steps. -/
theorem nexts_sound (n : Nat) : ∀ {t t' : Trip}, nexts n t = some t' →
    ∃ m, n ≤ m ∧ steps m t.cfg = some t'.cfg := by
  induction n with
  | zero => intro t t' h; cases h; exact ⟨0, Nat.le_refl 0, rfl⟩
  | succ n ih =>
    intro t t' h
    cases hs : next t with
    | none => simp [nexts, hs] at h
    | some u =>
      simp only [nexts, hs, Option.bind_some] at h
      obtain ⟨a, ha⟩ := next_sound hs
      obtain ⟨m, hm, hr⟩ := ih h
      exact ⟨a + 1 + m, by omega, TM.steps_seq trans ha hr⟩

/-- A run that lasts `m` steps lasts every smaller number of steps. -/
theorem steps_prefix (n k : Nat) : ∀ {c d : Config}, steps (n + k) c = some d → ∃ e, steps n c = some e := by
  induction n with
  | zero => intro c d _; exact ⟨c, rfl⟩
  | succ n ih =>
    intro c d h
    cases hs : step c with
    | none =>
      have h0 : steps (0 + ((n + k) + 1)) c = none := TM.steps_halt trans (a := 0) (c' := c) rfl hs (n + k)
      rw [show n + 1 + k = 0 + ((n + k) + 1) by omega, h0] at h
      cases h
    | some c' =>
      rw [show n + 1 + k = (n + k) + 1 by omega] at h
      have h' : steps (n + k) c' = some d := (TM.steps_succ_of_step trans (n + k) hs).symm.trans h
      obtain ⟨e, he⟩ := ih h'
      exact ⟨e, (TM.steps_succ_of_step trans n hs).trans he⟩

/-- A run in two parts. -/
theorem steps_split (n k : Nat) : ∀ {c d : Config}, steps n c = some d → steps (n + k) c = steps k d := by
  induction n with
  | zero => intro c d h; cases h; rw [Nat.zero_add]
  | succ n ih =>
    intro c d h
    cases hs : step c with
    | none =>
      have h0 : steps (0 + (n + 1)) c = none := TM.steps_halt trans (a := 0) (c' := c) rfl hs n
      rw [show n + 1 = 0 + (n + 1) by omega, h0] at h
      cases h
    | some c' =>
      rw [show n + 1 + k = (n + k) + 1 by omega]
      exact (TM.steps_succ_of_step trans (n + k) hs).trans
        (ih ((TM.steps_succ_of_step trans n hs).symm.trans h))

/-- **If the trip game never stops, the machine never halts.** -/
theorem not_halts {t : Trip} (h : ∀ n, ∃ t', nexts n t = some t') : ¬ TM.Halts trans t.cfg := by
  refine TM.not_halts_of_forall trans fun n => ?_
  obtain ⟨t', ht⟩ := h n
  obtain ⟨m, hm, hr⟩ := nexts_sound n ht
  obtain ⟨k, rfl⟩ : ∃ k, m = n + k := ⟨m - n, by omega⟩
  exact steps_prefix n k hr

/-! ## What can stop the game -/

/-- Blocks of 1 or more, gaps from 1 to 4, and in mode F at least one block behind the head. -/
def Trip.Good : Trip → Prop
  | .F L G => L ≠ [] ∧ (∀ b ∈ L, 1 ≤ b) ∧ ∀ g ∈ G, 1 ≤ g ∧ g ≤ 4
  | .C L _ G => (∀ b ∈ L, 1 ≤ b) ∧ ∀ g ∈ G, 1 ≤ g ∧ g ≤ 4
  | .R L _ G => (∀ b ∈ L, 1 ≤ b) ∧ ∀ g ∈ G, 1 ≤ g ∧ g ≤ 4

/-- The three bad patterns: F at the gaps 1 3 or 1 4, and C at the gaps 4 4. -/
def Trip.Bad : Trip → Prop
  | .F _ (1 :: 3 :: _) => True
  | .F _ (1 :: 4 :: _) => True
  | .C _ _ (4 :: 4 :: _) => True
  | _ => False

theorem twos_good (k : Nat) {G : List Nat} (h : ∀ g ∈ G, 1 ≤ g ∧ g ≤ 4) : ∀ g ∈ twos k G, 1 ≤ g ∧ g ≤ 4 := by
  induction k with
  | zero => exact h
  | succ k ih =>
    intro g hg
    rcases List.mem_cons.1 hg with rfl | hg
    · omega
    · exact ih g hg

/-- **Only the three bad patterns stop the game**, and otherwise the lists stay good. -/
theorem good_next {t : Trip} (h : t.Good) : t.Bad ∨ ∃ t', next t = some t' ∧ t'.Good := by
  cases t with
  | F L G =>
    obtain ⟨hne, hL, hG⟩ := h
    match L, G, hne, hL, hG with
    | (0 :: L), _, _, hL, _ => have := hL 0 (by simp); omega
    | ((b + 1) :: L), [], _, hL, hG => exact .inr ⟨_, rfl, hL, hG⟩
    | ((b + 1) :: L), 0 :: _, _, _, hG => have := hG 0 (by simp); omega
    | ((b + 1) :: L), [1], _, hL, _ => exact .inr ⟨_, rfl, fun x hx => hL x (by simp [hx]), by simp⟩
    | ((b + 1) :: L), 1 :: g :: G, _, hL, hG =>
      have g4 := hG g (by simp)
      by_cases hg : g ≤ 2
      · refine .inr ⟨.R L b ((g + 2) :: G), by simp [next, hg], fun x hx => hL x (by simp [hx]), ?_⟩
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · omega
        · exact hG x (by simp [hx])
      · obtain rfl | rfl : g = 3 ∨ g = 4 := by omega
        · exact .inl trivial
        · exact .inl trivial
    | ((b + 1) :: L), 2 :: G, _, hL, hG => exact .inr ⟨_, rfl, hL, fun x hx => hG x (by simp [hx])⟩
    | ((b + 1) :: L), 3 :: G, _, hL, hG =>
      refine .inr ⟨_, rfl, by simp, ?_, fun x hx => hG x (by simp [hx])⟩
      intro x hx; rcases List.mem_cons.1 hx with rfl | hx
      · omega
      · exact hL x hx
    | ((b + 1) :: L), 4 :: G, _, hL, hG =>
      refine .inr ⟨_, rfl, ?_, fun x hx => hG x (by simp [hx])⟩
      intro x hx; rcases List.mem_cons.1 hx with rfl | hx
      · omega
      · exact hL x hx
    | ((b + 1) :: L), (g + 5) :: G, _, _, hG => have := hG (g + 5) (by simp); omega
  | C L o G =>
    obtain ⟨hL, hG⟩ := h
    have cons {k : Nat} (hk : 1 ≤ k) : ∀ b ∈ k :: L, 1 ≤ b := by
      intro x hx; rcases List.mem_cons.1 hx with rfl | hx
      · exact hk
      · exact hL x hx
    match G, hG with
    | [], hG => exact .inr ⟨_, rfl, hL, hG⟩
    | 0 :: _, hG => have := hG 0 (by simp); omega
    | 1 :: G, hG => exact .inr ⟨_, rfl, hL, fun x hx => hG x (by simp [hx])⟩
    | 2 :: G, hG => exact .inr ⟨_, rfl, by simp, cons (by omega), fun x hx => hG x (by simp [hx])⟩
    | 3 :: G, hG => exact .inr ⟨_, rfl, cons (by omega), fun x hx => hG x (by simp [hx])⟩
    | [4], _ => exact .inr ⟨_, rfl, hL, by simp⟩
    | 4 :: g :: G, hG =>
      have g4 := hG g (by simp)
      by_cases hg : g ≤ 3
      · refine .inr ⟨.R L (o + 2) ((g + 1) :: G), by simp [next, hg], hL, ?_⟩
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · omega
        · exact hG x (by simp [hx])
      · obtain rfl : g = 4 := by omega
        exact .inl trivial
    | (g + 5) :: G, hG => have := hG (g + 5) (by simp); omega
  | R L b G =>
    obtain ⟨hL, hG⟩ := h
    have t (k : Nat) := twos_good k hG
    have one : ∀ g ∈ 1 :: twos (b / 3) G, 1 ≤ g ∧ g ≤ 4 := by
      intro x hx; rcases List.mem_cons.1 hx with rfl | hx
      · omega
      · exact t _ x hx
    right
    match L, hL with
    | [], hL =>
      by_cases h0 : b % 3 = 0
      · exact ⟨.C [] 4 (twos (b / 3) G), by simp [next, h0], hL, t _⟩
      · exact ⟨.F [4] (twos (b / 3) G), by simp [next, h0], by simp, by simp, t _⟩
    | 0 :: _, hL => have := hL 0 (by simp); omega
    | (p + 1) :: L, hL =>
      have hL' : ∀ x ∈ L, 1 ≤ x := fun x hx => hL x (by simp [hx])
      by_cases h0 : b % 3 = 0
      · exact ⟨.R L p (1 :: twos (b / 3) G), by simp [next, h0], hL', one⟩
      · by_cases h1 : b % 3 = 1
        · exact ⟨.R L p (twos (b / 3 + 1) G), by simp [next, h1], hL', t _⟩
        · refine ⟨.F ((p + 1 + 4) :: L) (twos (b / 3) G), by simp [next, h0, h1], by simp, ?_, t _⟩
          intro x hx; rcases List.mem_cons.1 hx with rfl | hx
          · omega
          · exact hL' x hx

/-- So if no bad pattern ever comes up, the game never stops and the machine never halts. -/
theorem not_halts_of_no_bad {t : Trip} (ht : t.Good) (h : ∀ n t', nexts n t = some t' → ¬ t'.Bad) :
    ¬ TM.Halts trans t.cfg := by
  have key : ∀ n (t : Trip), t.Good → (∀ n t', nexts n t = some t' → ¬ t'.Bad) → ∃ t', nexts n t = some t' := by
    intro n
    induction n with
    | zero => intro t _ _; exact ⟨t, rfl⟩
    | succ n ih =>
      intro t ht h
      rcases good_next ht with hb | ⟨u, hu, gu⟩
      · exact absurd hb (h 0 t rfl)
      · obtain ⟨t', h'⟩ := ih u gu fun m t' hm => h (m + 1) t' (by simp [nexts, hu, hm])
        exact ⟨t', by simp [nexts, hu, h']⟩
  exact not_halts fun n => key n t ht h

/-! ## The four starts

The four holdouts with this table start it on blank tape in the states A, B, C and E.  Each start is, after at most
4 steps, a trip configuration on an almost empty tape. -/

/-- The trip configuration that the run from blank tape in state `q` passes. -/
def startA : Trip := .R [] 0 []
def startB : Trip := .C [] 2 []
def startC : Trip := .C [] 0 []
def startE : Trip := .R [] 1 []

theorem from_A : Reaches (TM.blankCfg .A) startA.cfg := .trans ⟨_, start⟩ ⟨_, b_zero_inf [] 0 blank⟩

theorem blank_B : (TM.blankCfg .B : Config) = bce [] 0 blank := by
  show (⟨blank, blank, .B⟩ : Config) = ⟨blank, cons false blank, .B⟩
  rw [cons_false_blank]

theorem from_B : Reaches (TM.blankCfg .B) startB.cfg := blank_B ▸ ⟨_, b_turn0_end_inf'⟩

theorem from_C : Reaches (TM.blankCfg .C) startC.cfg := ⟨0, rfl⟩

theorem from_E : Reaches (TM.blankCfg .E) startE.cfg := by
  have h : steps 2 (TM.blankCfg .E) = some (bce [2] 0 blank) := by
    show some (⟨ones 2 blank, blank, .B⟩ : Config) = some ⟨ones 2 blank, cons false blank, .B⟩
    rw [cons_false_blank]
  exact .trans ⟨_, h⟩ ⟨_, b_zero_inf [] 1 blank⟩

/-- The four starts are good. -/
theorem starts_good : startA.Good ∧ startB.Good ∧ startC.Good ∧ startE.Good := by
  simp [startA, startB, startC, startE, Trip.Good]

/-- Non-halting carries back along a run. -/
theorem not_halts_of_reaches {c d : Config} (h : Reaches c d) (hd : ¬ TM.Halts trans d) : ¬ TM.Halts trans c := by
  obtain ⟨n, hn⟩ := h
  rintro ⟨m, e, hm, he⟩
  apply hd
  by_cases hle : n ≤ m
  · obtain ⟨k, rfl⟩ : ∃ k, m = n + k := ⟨m - n, by omega⟩
    exact ⟨k, e, (steps_split n k hn).symm.trans hm, he⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = m + (k + 1) := ⟨n - m - 1, by omega⟩
    have h0 : steps (m + (k + 1)) c = none := TM.steps_halt trans hm he k
    rw [h0] at hn; cases hn

/-- **The question for all four machines, in the trip game.**  If the game never stops from the four starts, the table
never halts from blank tape in any of the states A, B, C and E, so none of the four holdouts halts. -/
theorem four (hA : ∀ n, ∃ t, nexts n startA = some t) (hB : ∀ n, ∃ t, nexts n startB = some t)
    (hC : ∀ n, ∃ t, nexts n startC = some t) (hE : ∀ n, ∃ t, nexts n startE = some t) :
    ¬ TM.Halts trans (TM.blankCfg .A) ∧ ¬ TM.Halts trans (TM.blankCfg .B) ∧
    ¬ TM.Halts trans (TM.blankCfg .C) ∧ ¬ TM.Halts trans (TM.blankCfg .E) :=
  ⟨not_halts_of_reaches from_A (not_halts hA), not_halts_of_reaches from_B (not_halts hB),
   not_halts_of_reaches from_C (not_halts hC), not_halts_of_reaches from_E (not_halts hE)⟩

/-! ## Reading words in state C -/

/-- The gaps of `S^j P` words, given by their numbers `j` of S (gap 1). -/
def putC : List Nat → List Nat → List Nat
  | [], v => v
  | j :: u, v => List.replicate j 1 ++ 2 :: 2 :: putC u v

/-- The blocks they turn into in state C: `S^j P` becomes a block `5 + 2j`. -/
def imageC : List Nat → List Nat → List Nat
  | [], L => L
  | j :: u, L => imageC u ((5 + 2 * j) :: L)

/-- A run of gaps 1 in state C: the open block grows by 2 for each. -/
theorem c_ones (j : Nat) : ∀ (L : List Nat) (o : Nat) (G : List Nat),
    Reaches (out .C L o (List.replicate j 1 ++ G)) (out .C L (o + 2 * j) G) := by
  induction j with
  | zero => intro L o G; exact ⟨0, rfl⟩
  | succ j ih =>
    intro L o G
    obtain ⟨n, hn⟩ := c_out1 L o (List.replicate j 1 ++ G)
    rw [show o + 2 * (j + 1) = o + 2 + 2 * j by omega]
    exact .trans ⟨_, hn⟩ (ih L (o + 2) G)

/-- **The reader for state C.**  With an open block of 3, state C passes every word `S^j P` and turns it into one
block `5 + 2j`, for a list of any length; it is again behind an open block of 3 afterwards. -/
theorem c_read (u : List Nat) : ∀ (L v : List Nat),
    Reaches (out .C L 3 (putC u v)) (out .C (imageC u L) 3 v) := by
  induction u with
  | nil => intro L v; exact ⟨0, rfl⟩
  | cons j u ih =>
    intro L v
    obtain ⟨n, hn⟩ := c_out2 L (3 + 2 * j) (2 :: putC u v)
    obtain ⟨m, hm⟩ := f_then (c_out1 ((3 + 2 * j + 2) :: L) 1 (putC u v))
    refine .trans (c_ones j L 3 _) (.trans ⟨_, hn⟩ (.trans ⟨_, hm⟩ ?_))
    rw [show 3 + 2 * j + 2 = 5 + 2 * j by omega]
    exact ih _ v

/-- State C at a word Q (gaps 4 2): the head turns, the block `p` behind the open one grows by 4, and the head is back
in state C behind a new block of 6. -/
theorem c_read_Q (L : List Nat) (p : Nat) (v : List Nat) :
    nexts 4 (.C (p :: L) 3 (4 :: 2 :: v)) = some (.C (6 :: (p + 4) :: L) 0 v) := by
  cases v <;> rfl

end H156554
