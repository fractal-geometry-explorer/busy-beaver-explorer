import TM.FrontRun

/-!
# The two-word sweepers: where the program of `TM.FrontRun` can stop

`TM.FrontRun` proves that a machine whose program never stops never halts.  This file says what a stop needs.

* The program always comes to an end: a round either stops or leaves a clean word (`G.any`).  So **a machine that halts has
  a round, reached by complete rounds, in which the program stops** (`halts_stops`).
* **In a word of digits only, a stop needs one of a short list of digit strings** (`Stops.shape`): some 0s, then at most one
  middle piece that depends on the table, then only 2s, and then the digit 0 or 1 where the program stops.  If `n` visits
  arrive in front of the word, the string before that last digit has more than `log₃ n` digits.
* So **a word of `d` digits that ends in 2 stops the program only if fewer than `3 ^ (d - 2)` visits arrive** (`Stops.few`).

The middle piece is nothing, or a digit 1 and a string `x` with `X x`, where `X` is one of `XA`, ..., `XG` below. -/

namespace TM.Front

open TM.Push

variable {one : One}

/-- The program, started in this state, stops. -/
inductive Stops (one : One) : St → Prop
  | now {s : St} : step one s = .stop → Stops one s
  | go {s s' : St} {p : List Tok} : step one s = .go p s' → Stops one s' → Stops one s

/-- The program, started in this state, comes to its end and leaves this word. -/
inductive Ends (one : One) : St → List Tok → Prop
  | done {s : St} {l : List Tok} : step one s = .done l → Ends one s l
  | go {s s' : St} {p y : List Tok} : step one s = .go p s' → Ends one s' y → Ends one s (p ++ y)

theorem Stops.next {s s' : St} {p : List Tok} (h : Stops one s) (e : step one s = .go p s') : Stops one s' := by
  cases h with
  | now h => rw [e] at h; cases h
  | go h h' => rw [e] at h; cases h; exact h'

theorem Stops.not_done {s : St} {l : List Tok} (h : Stops one s) (e : step one s = .done l) : False := by
  cases h with
  | now h => rw [e] at h; cases h
  | go h h' => rw [e] at h; cases h

theorem Ends.not_stops {s : St} {l : List Tok} (h : Ends one s l) : ¬ Stops one s := by
  induction h with
  | done e => exact fun h => h.not_done e
  | go e _ ih => exact fun h => ih (h.next e)

/-- What the program leaves is what the visits leave. -/
theorem Ends.visits {V : Nat → Tape → Tape → Prop} (B : CBase V) (H : one.Ok V) {s : St} {l : List Tok}
    (h : Ends one s l) : ∃ c, VS V s.n c s.tape (word l) := by
  induction h with
  | done e => exact ⟨_, step_done e⟩
  | go e _ ih => exact ⟨_, step_go B H e ih.choose_spec⟩

/-! ## The program comes to an end -/

variable (one) in
/-- The program stops or comes to its end. -/
def Any (s : St) : Prop := Stops one s ∨ ∃ l, Ends one s l

theorem Any.go {s s' : St} {p : List Tok} (e : step one s = .go p s') (h : Any one s') : Any one s :=
  h.imp (.go e) fun ⟨_, h⟩ => ⟨_, .go e h⟩

theorem ends_W (l : List Tok) (n : Nat) : ∃ y, Ends one ⟨.W, n, l⟩ y := by
  induction l generalizing n with
  | nil =>
    induction n using Nat.strongRecOn with
    | ind n ih =>
      cases n with
      | zero => exact ⟨_, .done rfl⟩
      | succ n =>
        by_cases h : n = 0
        · subst h; exact ⟨_, .go rfl (.done rfl)⟩
        · exact ⟨_, .go rfl (ih ((n + 2) / 3) (by omega)).choose_spec⟩
  | cons t l ih =>
    cases n with
    | zero => exact ⟨_, .done rfl⟩
    | succ n => cases t <;> exact ⟨_, .go rfl (ih _).choose_spec⟩

theorem not_stops_W {l : List Tok} {n : Nat} : ¬ Stops one ⟨.W, n, l⟩ := (ends_W l n).choose_spec.not_stops

theorem any_W (l : List Tok) (n : Nat) : Any one ⟨.W, n, l⟩ := .inr (ends_W l n)

variable (one) in
/-- The program comes to an end in this word, whatever cells are in front and however many visits there are. -/
def PA (l : List Tok) : Prop := (∀ n, Any one ⟨.Z, n, l⟩) ∧ (∀ n, Any one ⟨.O, n, l⟩) ∧ ∀ n, Any one ⟨.F, n, l⟩

theorem PA.of {l : List Tok} (z : Any one ⟨.Z, 0, l⟩) (o : ∀ n, Any one ⟨.O, n, l⟩) (f : ∀ n, Any one ⟨.F, n, l⟩) :
    PA one l :=
  ⟨fun n => by cases n with
    | zero => exact z
    | succ n => exact .go rfl (o n), o, f⟩

theorem PA.nil : PA one [] :=
  .of (.inr ⟨_, .done rfl⟩) (fun n => .go (p := []) (s' := ⟨.W, n, [.d2]⟩) (by cases n <;> rfl) (any_W _ _))
    fun n => .go (p := []) (s' := ⟨.W, n, [.d2]⟩) (by cases n <;> rfl) (any_W _ _)

theorem PA.cons {l : List Tok} {t : Tok} (h : PA one l) (h1 : t = .d1 → ∀ n, Any one (one n l).2) : PA one (t :: l) := by
  cases t with
  | d0 =>
    refine PA.of (.inl (.now rfl)) (fun n => ?_) fun n => ?_
    · exact .go (p := [.sep]) (s' := ⟨.W, 2 * n, l⟩) (by cases n <;> rfl) (any_W _ _)
    · exact .go (p := [digit ((n + 2) % 3)]) (s' := ⟨.F, (n + 2) / 3, l⟩) (by cases n <;> rfl) (h.2.2 _)
  | d1 =>
    refine PA.of (.inl (.now rfl)) (fun n => ?_) fun n => ?_
    · cases n with
      | zero => exact .inl (.now rfl)
      | succ n => exact .go (p := [.sep]) (s' := ⟨.W, 2 * n, l⟩) rfl (any_W _ _)
    · cases n with
      | zero => exact .inl (.now rfl)
      | succ n => exact .go (p := (one n l).1) (s' := (one n l).2) rfl (h1 rfl n)
  | d2 =>
    refine PA.of (.go (p := [.d0]) (s' := ⟨.Z, 0, l⟩) rfl (h.1 0)) (fun n => ?_) fun n => ?_
    · exact .go (p := [digit ((n + 1) % 3)]) (s' := ⟨.Z, (n + 1) / 3, l⟩) (by cases n <;> rfl) (h.1 _)
    · exact .go (p := [.sep]) (s' := ⟨.Z, 2 * n, l⟩) (by cases n <;> rfl) (h.1 _)
  | sep =>
    refine PA.of (.go (p := [.d0]) (s' := ⟨.F, 0, l⟩) rfl (h.2.2 0)) (fun n => ?_) fun n => ?_
    · exact .go (p := [digit ((n + 1) % 3)]) (s' := ⟨.F, (n + 1) / 3, l⟩) (by cases n <;> rfl) (h.2.2 _)
    · exact .go (p := [.sep]) (s' := ⟨.F, 2 * n, l⟩) (by cases n <;> rfl) (h.2.2 _)

variable (one) in
/-- `PA` for a word and what lies behind each of its tokens, also after one more visit, and behind a separator after any
number of visits. -/
def GA : List Tok → Prop
  | [] => PA one [] ∧ PA one (add 1 [])
  | t :: l => (PA one (t :: l) ∧ PA one (add 1 (t :: l))) ∧ GA l ∧ (t = .sep → ∀ n, PA one (add n l))

theorem GA.p {l : List Tok} (h : GA one l) : PA one l ∧ PA one (add 1 l) := by
  cases l with
  | nil => exact h
  | cons t l => exact h.1

/-- What the table does with the front at a digit 1 leads to an end. -/
def One.Any (one : One) : Prop := ∀ l, GA one l → ∀ n, Front.Any one (one n l).2

theorem GA.num (H : one.Any) (n : Nat) : GA one (num n) := by
  have key : ∀ n, (∀ m, m < n → GA one (Front.num m)) → PA one (Front.num n) → PA one (Front.num (n + 1)) := by
    intro n ih hn
    rw [num_succ (by omega)]
    by_cases h : n ≤ 1
    · have e : n = 0 ∨ n = 1 := by omega
      rcases e with rfl | rfl
      · exact PA.cons hn fun h => absurd h (by decide)
      · exact PA.cons hn fun h => absurd h (by decide)
    · exact PA.cons (ih _ (by omega)).p.1 fun _ => H _ (ih _ (by omega))
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hn : PA one (Front.num n) := by
      cases n with
      | zero => rw [num_zero]; exact PA.nil
      | succ n => exact key n (fun m h => ih m (by omega)) (ih n (by omega)).p.1
    have hs := key n ih hn
    have e : add 1 (Front.num n) = Front.num (n + 1) := by rw [add_num]; congr 1; omega
    by_cases h : n = 0
    · subst h
      rw [num_zero] at hn ⊢
      exact ⟨hn, hs⟩
    · rw [num_succ h] at hn e ⊢
      refine ⟨⟨hn, e ▸ hs⟩, ih _ (by omega), fun h => ?_⟩
      have : (n + 1) % 3 = 0 ∨ (n + 1) % 3 = 1 ∨ (n + 1) % 3 = 2 := by omega
      rcases this with e | e | e <;> rw [e] at h <;> cases h

theorem GA.add (H : one.Any) (l : List Tok) (n : Nat) : GA one (add n l) := by
  induction l generalizing n with
  | nil => exact GA.num H n
  | cons t l ih =>
    have hp : ∀ t m, PA one (t :: Front.add m l) := fun t m => PA.cons (ih m).p.1 fun _ => H _ (ih m)
    have hq : ∀ n, PA one (Front.add n (t :: l)) := fun n => by cases t <;> exact hp _ _
    have hs : ∀ n, PA one (Front.add 1 (Front.add n (t :: l))) := fun n => by rw [add_add]; exact hq _
    have hh := hs n
    have hk := hq n
    cases t with
    | sep => exact ⟨⟨hk, hh⟩, ih _, fun _ k => by rw [add_add]; exact (ih _).p.1⟩
    | d0 | d1 | d2 =>
      refine ⟨⟨hk, hh⟩, ih _, fun h => ?_⟩
      revert h
      unfold digit
      split <;> intro h <;> cases h

/-- **A round of the program stops or leaves a clean word.** -/
theorem any_round (H : one.Any) (l : List Tok) (n : Nat) : Any one ⟨.F, n, l⟩ := by
  have := (GA.add H l 0).p.1.2.2 n; rwa [add_zero] at this

theorem oneA_any : oneA.Any := fun l g n => by
  have := g.p.2.2.2 (1 + n / 3); rwa [← ad_eq] at this

theorem oneB_any : oneB.Any := fun _ g n => g.p.1.2.1 (2 * n + 1)

theorem oneC_any (s : Nat) (e : List Tok) : (oneC s e).Any := by
  intro l g n
  rcases l with _ | ⟨_ | _ | _ | _, l⟩
  · exact any_W _ _
  · exact any_W _ _
  · exact any_W _ _
  · exact g.2.1.p.1.1 _
  · exact g.2.1.p.1.2.2 _

theorem oneD_any (s : Nat) (e : List Tok) : (oneD s e).Any := by
  intro l g n
  rcases l with _ | ⟨_ | _ | _ | _, l⟩
  · exact any_W _ _
  · exact any_W _ _
  · exact any_W _ _
  · exact g.2.1.p.1.2.1 _
  · exact g.2.1.p.1.2.2 _

theorem oneE_any : oneE.Any := by
  intro l g n
  rcases l with _ | ⟨_ | _ | _ | _, l⟩
  · exact any_W _ _
  · cases n with
    | zero => exact .inl (.now rfl)
    | succ n => exact .go (p := [.sep]) (s' := ⟨.W, 2 * (2 * n + 1), l⟩) rfl (any_W _ _)
  · exact g.2.1.p.1.1 _
  · exact any_W _ _
  · have := (g.2.2 rfl 2).2.2 ((2 * n + 1) / 3); rwa [← ad_eq] at this

theorem oneF_any : oneF.Any := by
  intro l g n
  show Any oneF (through (2 * n + 1) l).2
  generalize 2 * n + 1 = m
  induction l generalizing m with
  | nil => exact any_W _ _
  | cons t l ih =>
    cases t with
    | d0 => exact any_W _ _
    | d1 => exact ih g.2.1 _
    | d2 => exact g.2.1.p.1.1 _
    | sep => exact g.2.1.p.1.2.2 _

theorem oneG_any : oneG.Any := by
  intro l g n
  show Any oneG (through' (2 * n + 1) l).2
  generalize 2 * n + 1 = m
  induction l generalizing m with
  | nil => exact any_W _ _
  | cons t l ih =>
    cases t with
    | d0 => exact ih g.2.1 _
    | d1 => exact g.2.1.p.1.1 _
    | d2 => exact any_W _ _
    | sep => have := (g.2.2 rfl 2).2.2 (m / 3 + 1); rwa [← ad_eq] at this

/-! ## The digit strings -/

/-- Only 2s, `b` of them, and then a digit 0 or 1. -/
def Twos (b : Nat) (l : List Tok) : Prop := ∃ t q, (t = .d0 ∨ t = .d1) ∧ l = List.replicate b .d2 ++ t :: q

theorem Twos.zero {t : Tok} (h : t = .d0 ∨ t = .d1) (l : List Tok) : Twos 0 (t :: l) := ⟨t, l, h, rfl⟩

theorem Twos.succ {b : Nat} {l : List Tok} (h : Twos b l) : Twos (b + 1) (.d2 :: l) := by
  obtain ⟨t, q, h, rfl⟩ := h; exact ⟨t, q, h, rfl⟩

/-- Behind an extra 0 or 1, a stop needs a run of 2s that uses up the visits. -/
theorem twos {l : List Tok} (hl : .sep ∉ l) (n : Nat) :
    (Stops one ⟨.O, n, l⟩ → ∃ b, Twos b l ∧ n + 2 ≤ 2 * 3 ^ b) ∧
    (Stops one ⟨.Z, n, l⟩ → ∃ b, Twos b l ∧ n + 1 ≤ 2 * 3 ^ b) := by
  -- the second half follows from the first half and the case of no visits
  have red : ∀ {l : List Tok}, (∀ n, Stops one ⟨.O, n, l⟩ → ∃ b, Twos b l ∧ n + 2 ≤ 2 * 3 ^ b) →
      (Stops one ⟨.Z, 0, l⟩ → ∃ b, Twos b l) → ∀ n, Stops one ⟨.Z, n, l⟩ → ∃ b, Twos b l ∧ n + 1 ≤ 2 * 3 ^ b := by
    intro l ho hz n h
    cases n with
    | zero =>
      obtain ⟨b, h⟩ := hz h
      have := Nat.pow_pos (n := b) (show 0 < 3 by decide)
      exact ⟨b, h, by omega⟩
    | succ n =>
      obtain ⟨b, h, e⟩ := ho n (h.next rfl)
      exact ⟨b, h, by omega⟩
  induction l generalizing n with
  | nil =>
    have ho : ∀ n, Stops one ⟨.O, n, []⟩ → ∃ b, Twos b [] ∧ n + 2 ≤ 2 * 3 ^ b := fun n h =>
      absurd (h.next (p := []) (s' := ⟨.W, n, [.d2]⟩) (by cases n <;> rfl)) not_stops_W
    exact ⟨ho n, red ho (fun h => (h.not_done rfl).elim) n⟩
  | cons t l ih =>
    have ih := fun n => ih (fun h => hl (.tail _ h)) n
    cases t with
    | sep => exact absurd (.head _) hl
    | d0 =>
      have ho : ∀ n, Stops one ⟨.O, n, .d0 :: l⟩ → ∃ b, Twos b (.d0 :: l) ∧ n + 2 ≤ 2 * 3 ^ b := fun n h =>
        absurd (h.next (p := [.sep]) (s' := ⟨.W, 2 * n, l⟩) (by cases n <;> rfl)) not_stops_W
      exact ⟨ho n, red ho (fun _ => ⟨0, .zero (.inl rfl) l⟩) n⟩
    | d1 =>
      have ho : ∀ n, Stops one ⟨.O, n, .d1 :: l⟩ → ∃ b, Twos b (.d1 :: l) ∧ n + 2 ≤ 2 * 3 ^ b := fun n h => by
        cases n with
        | zero => exact ⟨0, .zero (.inr rfl) l, by decide⟩
        | succ n => exact absurd (h.next (p := [.sep]) (s' := ⟨.W, 2 * n, l⟩) rfl) not_stops_W
      exact ⟨ho n, red ho (fun _ => ⟨0, .zero (.inr rfl) l⟩) n⟩
    | d2 =>
      have ho : ∀ n, Stops one ⟨.O, n, .d2 :: l⟩ → ∃ b, Twos b (.d2 :: l) ∧ n + 2 ≤ 2 * 3 ^ b := fun n h => by
        obtain ⟨b, h, e⟩ := (ih ((n + 1) / 3)).2 (h.next (p := [digit ((n + 1) % 3)]) (by cases n <;> rfl))
        exact ⟨b + 1, h.succ, by omega⟩
      refine ⟨ho n, red ho (fun h => ?_) n⟩
      obtain ⟨b, h, _⟩ := (ih 0).2 (h.next (p := [.d0]) rfl)
      exact ⟨b + 1, h.succ⟩

/-- The table stops behind a digit 1 only at a string `x` with `X x`, then 2s and a digit 0 or 1. -/
def One.Shape (one : One) (X : List Tok → Prop) : Prop := ∀ n u, .sep ∉ u → Stops one (one n u).2 →
  ∃ x b v, X x ∧ Twos b v ∧ u = x ++ v ∧ n + 1 < 3 ^ (1 + x.length + b)

/-- A digit 0 or 1 in a word that ends in 2 is not its last digit. -/
theorem short {l p q : List Tok} {t : Tok} (ht : t = .d0 ∨ t = .d1) (e : l ++ [.d2] = p ++ t :: q) : p.length + 1 ≤ l.length := by
  rcases List.eq_nil_or_concat q with rfl | ⟨q, x, rfl⟩
  · have := (List.append_inj' e rfl).2
    rcases ht with rfl | rfl <;> cases this
  · have := congrArg List.length e
    simp at this
    omega

/-- **Where a stop can be, in a word of digits**: 0s, a middle piece, 2s and a digit 0 or 1; and the visits that arrive at the
word are fewer than `3 ^ k`, where `k` is the number of digits before the last one of these. -/
theorem Stops.shape {X : List Tok → Prop} (H : one.Shape X) {l : List Tok} (hl : .sep ∉ l) {n : Nat}
    (h : Stops one ⟨.F, n, l⟩) : ∃ i m b v, (m = [] ∨ ∃ x, X x ∧ m = .d1 :: x) ∧ Twos b v ∧
      l = List.replicate i .d0 ++ (m ++ v) ∧ n < 3 ^ (i + m.length + b) := by
  induction l generalizing n with
  | nil => exact absurd (h.next (p := []) (s' := ⟨.W, n, [.d2]⟩) (by cases n <;> rfl)) not_stops_W
  | cons t l ih =>
    have hl' : .sep ∉ l := fun h => hl (.tail _ h)
    cases t with
    | sep => exact absurd (.head _) hl
    | d0 =>
      obtain ⟨i, m, b, v, hm, hv, rfl, e⟩ := ih hl' (h.next (p := [digit ((n + 2) % 3)]) (s' := ⟨.F, (n + 2) / 3, l⟩)
        (by cases n <;> rfl))
      refine ⟨i + 1, m, b, v, hm, hv, rfl, ?_⟩
      rw [show i + 1 + m.length + b = i + m.length + b + 1 by omega, Nat.pow_succ]
      omega
    | d1 =>
      cases n with
      | zero => exact ⟨0, [], 0, _, .inl rfl, .zero (.inr rfl) l, rfl, by decide⟩
      | succ n =>
        obtain ⟨x, b, v, hx, hv, rfl, e⟩ := H n l hl' (h.next rfl)
        exact ⟨0, .d1 :: x, b, v, .inr ⟨x, hx, rfl⟩, hv, rfl,
          by rwa [show 0 + (Tok.d1 :: x).length + b = 1 + x.length + b by simp only [List.length_cons]; omega]⟩
    | d2 =>
      obtain ⟨b, hv, e⟩ := (twos hl' (2 * n)).2 (h.next (p := [.sep]) (by cases n <;> rfl))
      refine ⟨0, [], b + 1, _, .inl rfl, hv.succ, rfl, ?_⟩
      rw [show 0 + ([] : List Tok).length + (b + 1) = b + 1 by simp, Nat.pow_succ]
      omega

/-- **A stop needs few visits.**  If the last digit of the word is 2, the string of `Stops.shape` ends before it, so a word of
`l.length + 1` digits needs fewer than `3 ^ (l.length - 1)` visits ... -/
theorem Stops.few {X : List Tok → Prop} (H : one.Shape X) {l : List Tok} (hl : .sep ∉ l) {n : Nat}
    (h : Stops one ⟨.F, n, l ++ [.d2]⟩) : 3 * n < 3 ^ l.length := by
  obtain ⟨i, m, b, v, -, ⟨t, q, ht, rfl⟩, e, hn⟩ := h.shape H (by simpa using hl)
  have := short ht (by rwa [← List.append_assoc, ← List.append_assoc] at e)
  simp only [List.length_append, List.length_replicate] at this
  have := Nat.pow_le_pow_right (show 0 < 3 by decide) this
  rw [Nat.pow_succ] at this
  omega

/-- ... and behind an extra 0 or 1 no more than twice as many. -/
theorem Stops.few' {l : List Tok} (hl : .sep ∉ l) {n : Nat}
    (h : Stops one ⟨.Z, n, l ++ [.d2]⟩ ∨ Stops one ⟨.O, n, l ++ [.d2]⟩) : 3 * (n + 1) ≤ 2 * 3 ^ l.length := by
  have hl : .sep ∉ l ++ [.d2] := by simpa using hl
  have key : ∀ {b}, Twos b (l ++ [.d2]) → 3 * 3 ^ b ≤ 3 ^ l.length := by
    rintro b ⟨t, q, ht, e⟩
    have := short ht e
    rw [List.length_replicate] at this
    rw [Nat.mul_comm, ← Nat.pow_succ]
    exact Nat.pow_le_pow_right (by decide) this
  rcases h with h | h
  · obtain ⟨b, hb, e⟩ := (twos hl n).2 h
    have := key hb; omega
  · obtain ⟨b, hb, e⟩ := (twos hl n).1 h
    have := key hb; omega

/-! ### The middle pieces -/

/-- Digits 0 and 2, then a digit 1. -/
def XA (x : List Tok) : Prop := ∃ y, (∀ t ∈ y, t = .d0 ∨ t = .d2) ∧ x = y ++ [.d1]
/-- Nothing. -/
def XB (x : List Tok) : Prop := x = []
/-- A digit 2. -/
def XC (x : List Tok) : Prop := x = [.d2]
/-- Nothing, or a digit 1. -/
def XE (x : List Tok) : Prop := x = [] ∨ x = [.d1]
/-- 1s, then a digit 2. -/
def XF (x : List Tok) : Prop := ∃ k, x = List.replicate k Tok.d1 ++ [.d2]
/-- 0s, then a digit 1. -/
def XG (x : List Tok) : Prop := ∃ k, x = List.replicate k Tok.d0 ++ [.d1]

theorem pow3 (b : Nat) : 3 ^ (b + 1) = 3 * 3 ^ b := by rw [Nat.pow_succ, Nat.mul_comm]

theorem oneA_shape : oneA.Shape XA := by
  have key : ∀ u, .sep ∉ u → ∀ m, Stops oneA ⟨.F, m + 1, ad u 1⟩ →
      ∃ x b v, XA x ∧ Twos b v ∧ u = x ++ v ∧ m + 1 < 3 ^ (x.length + b) := by
    intro u hu
    induction u with
    | nil =>
      intro m h
      exact absurd ((h.next rfl).next (s' := ⟨.O, 2 * m + 1, []⟩) rfl |>.next (p := []) rfl) not_stops_W
    | cons t u ih =>
      have hu' : .sep ∉ u := fun h => hu (.tail _ h)
      have ih := ih hu'
      intro m h
      cases t with
      | sep => exact absurd (.head _) hu
      | d0 =>
        have h : Stops oneA ⟨.F, 1 + m / 3, ad (ad u 0) 1⟩ := h.next rfl
        rw [show ad u 0 = u by cases u <;> rfl, Nat.add_comm] at h
        obtain ⟨x, b, v, ⟨y, hy, rfl⟩, hv, rfl, e⟩ := ih _ h
        refine ⟨.d0 :: (y ++ [.d1]), b, v, ⟨.d0 :: y, by simpa using hy, rfl⟩, hv, rfl, ?_⟩
        rw [show (Tok.d0 :: (y ++ [.d1])).length + b = (y ++ [Tok.d1]).length + b + 1 by simp; omega, pow3]
        omega
      | d1 =>
        have h : Stops oneA ⟨.Z, 2 * (m + 1), ad u 0⟩ := h.next rfl
        rw [show ad u 0 = u by cases u <;> rfl] at h
        obtain ⟨b, hv, e⟩ := (twos hu' _).2 h
        refine ⟨[.d1], b, u, ⟨[], by simp, rfl⟩, hv, rfl, ?_⟩
        rw [show [Tok.d1].length + b = b + 1 by simp; omega, pow3]
        omega
      | d2 =>
        have h : Stops oneA ⟨.F, (m + 1 + 2) / 3, ad u 1⟩ := h.next rfl
        rw [show (m + 1 + 2) / 3 = m / 3 + 1 by omega] at h
        obtain ⟨x, b, v, ⟨y, hy, rfl⟩, hv, rfl, e⟩ := ih _ h
        refine ⟨.d2 :: (y ++ [.d1]), b, v, ⟨.d2 :: y, by simpa using hy, rfl⟩, hv, rfl, ?_⟩
        rw [show (Tok.d2 :: (y ++ [.d1])).length + b = (y ++ [Tok.d1]).length + b + 1 by simp; omega, pow3]
        omega
  intro n u hu h
  have h : Stops oneA ⟨.F, 1 + n / 3, ad u 1⟩ := h
  rw [Nat.add_comm] at h
  obtain ⟨x, b, v, hx, hv, rfl, e⟩ := key u hu _ h
  refine ⟨x, b, v, hx, hv, rfl, ?_⟩
  rw [show 1 + x.length + b = x.length + b + 1 by omega, pow3]
  omega

theorem oneB_shape : oneB.Shape XB := by
  intro n u hu h
  obtain ⟨b, hv, e⟩ := (twos hu _).1 h
  refine ⟨[], b, u, rfl, hv, rfl, ?_⟩
  rw [show 1 + ([] : List Tok).length + b = b + 1 by simp; omega, pow3]
  omega

theorem oneC_shape (s : Nat) (e : List Tok) : (oneC s e).Shape XC := by
  intro n u hu h
  rcases u with _ | ⟨_ | _ | _ | _, u⟩
  · exact absurd h not_stops_W
  · exact absurd h not_stops_W
  · exact absurd h not_stops_W
  · obtain ⟨b, hv, e⟩ := (twos (fun h => hu (.tail _ h)) _).2 h
    refine ⟨[.d2], b, u, rfl, hv, rfl, ?_⟩
    rw [show 1 + [Tok.d2].length + b = b + 1 + 1 by simp; omega, pow3, pow3]
    omega
  · exact absurd (.head _) hu

theorem oneD_shape (s : Nat) (e : List Tok) : (oneD s e).Shape XC := by
  intro n u hu h
  rcases u with _ | ⟨_ | _ | _ | _, u⟩
  · exact absurd h not_stops_W
  · exact absurd h not_stops_W
  · exact absurd h not_stops_W
  · obtain ⟨b, hv, e⟩ := (twos (fun h => hu (.tail _ h)) _).1 h
    refine ⟨[.d2], b, u, rfl, hv, rfl, ?_⟩
    rw [show 1 + [Tok.d2].length + b = b + 1 + 1 by simp; omega, pow3, pow3]
    omega
  · exact absurd (.head _) hu

theorem oneE_shape : oneE.Shape XE := by
  intro n u hu h
  rcases u with _ | ⟨_ | _ | _ | _, u⟩
  · exact absurd h not_stops_W
  · cases n with
    | zero => exact ⟨[], 0, _, .inl rfl, .zero (.inl rfl) u, rfl, by decide⟩
    | succ n => exact absurd (h.next (p := [.sep]) (s' := ⟨.W, 2 * (2 * n + 1), u⟩) rfl) not_stops_W
  · obtain ⟨b, hv, e⟩ := (twos (fun h => hu (.tail _ h)) _).2 h
    refine ⟨[.d1], b, u, .inr rfl, hv, rfl, ?_⟩
    rw [show 1 + [Tok.d1].length + b = b + 1 + 1 by simp; omega, pow3, pow3]
    omega
  · exact absurd h not_stops_W
  · exact absurd (.head _) hu

theorem oneF_shape : oneF.Shape XF := by
  have key : ∀ u, .sep ∉ u → ∀ m, Stops oneF (through m u).2 →
      ∃ x b v, XF x ∧ Twos b v ∧ u = x ++ v ∧ m < 2 * 3 ^ (x.length + b) := by
    intro u hu
    induction u with
    | nil => exact fun m h => absurd h not_stops_W
    | cons t u ih =>
      have hu' : .sep ∉ u := fun h => hu (.tail _ h)
      intro m h
      cases t with
      | sep => exact absurd (.head _) hu
      | d0 => exact absurd h not_stops_W
      | d1 =>
        obtain ⟨x, b, v, ⟨k, rfl⟩, hv, rfl, e⟩ := ih hu' _ h
        refine ⟨.d1 :: (List.replicate k Tok.d1 ++ [.d2]), b, v, ⟨k + 1, rfl⟩, hv, rfl, ?_⟩
        rw [show (Tok.d1 :: (List.replicate k Tok.d1 ++ [Tok.d2])).length + b
          = (List.replicate k Tok.d1 ++ [Tok.d2]).length + b + 1 by simp; omega, pow3]
        omega
      | d2 =>
        obtain ⟨b, hv, e⟩ := (twos hu' _).2 h
        refine ⟨[.d2], b, u, ⟨0, rfl⟩, hv, rfl, ?_⟩
        rw [show [Tok.d2].length + b = b + 1 by simp; omega, pow3]
        omega
  intro n u hu h
  obtain ⟨x, b, v, hx, hv, rfl, e⟩ := key u hu _ h
  refine ⟨x, b, v, hx, hv, rfl, ?_⟩
  rw [show 1 + x.length + b = x.length + b + 1 by omega, pow3]
  omega

theorem oneG_shape : oneG.Shape XG := by
  have key : ∀ u, .sep ∉ u → ∀ m, Stops oneG (through' m u).2 →
      ∃ x b v, XG x ∧ Twos b v ∧ u = x ++ v ∧ m < 2 * 3 ^ (x.length + b) := by
    intro u hu
    induction u with
    | nil => exact fun m h => absurd h not_stops_W
    | cons t u ih =>
      have hu' : .sep ∉ u := fun h => hu (.tail _ h)
      intro m h
      cases t with
      | sep => exact absurd (.head _) hu
      | d2 => exact absurd h not_stops_W
      | d0 =>
        obtain ⟨x, b, v, ⟨k, rfl⟩, hv, rfl, e⟩ := ih hu' _ h
        refine ⟨.d0 :: (List.replicate k Tok.d0 ++ [.d1]), b, v, ⟨k + 1, rfl⟩, hv, rfl, ?_⟩
        rw [show (Tok.d0 :: (List.replicate k Tok.d0 ++ [Tok.d1])).length + b
          = (List.replicate k Tok.d0 ++ [Tok.d1]).length + b + 1 by simp; omega, pow3]
        omega
      | d1 =>
        obtain ⟨b, hv, e⟩ := (twos hu' _).2 h
        refine ⟨[.d1], b, u, ⟨0, rfl⟩, hv, rfl, ?_⟩
        rw [show [Tok.d1].length + b = b + 1 by simp; omega, pow3]
        omega
  intro n u hu h
  obtain ⟨x, b, v, hx, hv, rfl, e⟩ := key u hu _ h
  refine ⟨x, b, v, hx, hv, rfl, ?_⟩
  rw [show 1 + x.length + b = x.length + b + 1 by omega, pow3]
  omega

/-! ## A halt needs a stop -/

/-- `k` complete rounds of the program lead from `l₀` to `l`. -/
inductive Reach (one : One) (l₀ : List Tok) : Nat → List Tok → Prop
  | zero : Reach one l₀ 0 l₀
  | succ {k : Nat} {l l' : List Tok} : Reach one l₀ k l → Ends one ⟨.F, 1, l⟩ l' → Reach one l₀ (k + 1) l'

section Machine

variable {Q : Type} {δ : Q → Bool → Option (Bool × Dir × Q)} {A B C D E X : Q}

/-- **A machine that halts has a round, reached by complete rounds, in which the program stops.** -/
theorem halts_stops (h : Rows δ A B C D E) (hX : X = A ∨ δ X false = some (false, .L, C))
    (B' : CBase (Visit δ D E X)) (H : one.Ok (Visit δ D E X)) (T : one.Any) {l₀ : List Tok} {n : Nat} {c : Cfg Q}
    (hs : steps δ n c = some (cfg A (word l₀))) (hh : Halts δ c) : ∃ k l, Reach one l₀ k l ∧ Stops one ⟨.F, 1, l⟩ := by
  refine Classical.byContradiction fun hn => ?_
  have R : ∀ k, ∃ l, Reach one l₀ k l ∧ ∃ t, k ≤ t ∧ steps δ t c = some (cfg A (word l)) := by
    intro k
    induction k with
    | zero => exact ⟨_, .zero, n, Nat.zero_le _, hs⟩
    | succ k ih =>
      obtain ⟨l, r, t, hk, ht⟩ := ih
      obtain ⟨l', e⟩ := (any_round T l 1).resolve_left fun h => hn ⟨k, l, r, h⟩
      obtain ⟨c', v⟩ := e.visits B' H
      obtain ⟨i, j, x, v, w, _⟩ := VS.pop (n := 0) v
      obtain ⟨rfl, _⟩ := w.zero
      obtain ⟨s, _, e'⟩ := round δ h hX v
      exact ⟨l', .succ r e, t + (s + 1), by omega, steps_seq δ ht e'⟩
  refine not_halts_of_forall δ (fun m => ?_) hh
  obtain ⟨l, _, t, hk, ht⟩ := R m
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  exact steps_le δ ht

end Machine

end TM.Front
