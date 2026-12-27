import TM.FrontStop

/-!
# The two-word sweepers: a halt needs a front that almost reaches the end of the word

`TM.FrontStop` proves that a machine whose table fits halts only if some round of the program stops.  This file shows that
a stop cannot come from a slow loss of visits.  While a round is out of step (mode `F`, `Z` or `O`) call it the *front*.

**`stop_near_end`.** If a round stops, then in some round `r` the front comes to a place with `g` tokens left, where
`3 ^ g < 250 * (r + 1) ^ 2`.  So the front must get through the whole last block of digits but about `2 log₃ r + 5` of them.

The proof keeps two estimates of the number of visits that arrive at each place of the word, from below (`lo`) and from
above (`up`).  Both depend only on which tokens are separators and which are digits.  When a round puts the word back in
step, both are multiplied by 36 on the rest of the word, so their quotient does not grow there (`Inv`, `add_rest`): the
errors of rounding do not add up.  Only the digits that the front takes from the last block add an error, and it is small as
long as many visits are left there.  The last block is the number `A` of visits made to it (`num A`), and
a round replaces `A / l` by at most about `1.1 + A / (36 l)`: it stays below 1.2, while a stop needs more than 1.5. -/

namespace TM.Front

open TM.Push

set_option linter.unusedSimpArgs false

/-! ## The two estimates -/

def lo : Tok → Nat → Nat
  | .sep, l => 2 * l - 4
  | _, l => l / 3 - 1

def up : Tok → Nat → Nat
  | .sep, u => 2 * u + 12
  | _, u => u / 3 + 8

/-- The estimates at the end of a word. -/
def Lo : Nat → List Tok → Nat
  | l, [] => l
  | l, t :: w => Lo (lo t l) w

def Up : Nat → List Tok → Nat
  | u, [] => u
  | u, t :: w => Up (up t u) w

/-- At least 40 visits arrive at every token. -/
def Ok : Nat → List Tok → Prop
  | _, [] => True
  | l, t :: w => 40 ≤ l ∧ Ok (lo t l) w

instance : (l : Nat) → (w : List Tok) → Decidable (Ok l w)
  | _, [] => inferInstanceAs (Decidable True)
  | l, t :: w => @instDecidableAnd _ _ _ (instDecidableOk (lo t l) w)

theorem Lo_append (l : Nat) (v w : List Tok) : Lo l (v ++ w) = Lo (Lo l v) w := by
  induction v generalizing l with
  | nil => rfl
  | cons t v ih => exact ih _

theorem Up_append (l : Nat) (v w : List Tok) : Up l (v ++ w) = Up (Up l v) w := by
  induction v generalizing l with
  | nil => rfl
  | cons t v ih => exact ih _

theorem Ok_append {l : Nat} {v w : List Tok} (h : Ok l v) (h' : Ok (Lo l v) w) : Ok l (v ++ w) := by
  induction v generalizing l with
  | nil => exact h'
  | cons t v ih => exact ⟨h.1, ih h.2 h'⟩

theorem lo_sep (l : Nat) : lo .sep l = 2 * l - 4 := rfl
theorem lo_d0 (l : Nat) : lo .d0 l = l / 3 - 1 := rfl
theorem lo_d1 (l : Nat) : lo .d1 l = l / 3 - 1 := rfl
theorem lo_d2 (l : Nat) : lo .d2 l = l / 3 - 1 := rfl
theorem up_sep (u : Nat) : up .sep u = 2 * u + 12 := rfl
theorem up_d0 (u : Nat) : up .d0 u = u / 3 + 8 := rfl
theorem up_d1 (u : Nat) : up .d1 u = u / 3 + 8 := rfl
theorem up_d2 (u : Nat) : up .d2 u = u / 3 + 8 := rfl

@[simp] theorem lo_digit (n l : Nat) : lo (digit n) l = l / 3 - 1 := by
  unfold digit; split <;> rfl

@[simp] theorem up_digit (n u : Nat) : up (digit n) u = u / 3 + 8 := by
  unfold digit; split <;> rfl

theorem Ok.left {l : Nat} {v w : List Tok} (h : Ok l (v ++ w)) : Ok l v := by
  induction v generalizing l with
  | nil => trivial
  | cons t v ih => exact ⟨h.1, ih h.2⟩

/-- `a` visits already promised to the rest of the word: how many of them pass the next token. -/
def Pass1 : Tok → Nat → Nat → Prop
  | .sep, a, a' => a' = 2 * a
  | _, a, a' => a / 3 ≤ a' ∧ a' ≤ (a + 2) / 3

def Passes : Nat → List Tok → Nat → Prop
  | a, [], a' => a' = a
  | a, t :: q, a' => ∃ b, Pass1 t a b ∧ Passes b q a'

theorem pass_sep {a a' : Nat} : Pass1 .sep a a' ↔ a' = 2 * a := .rfl
theorem pass_d0 {a a' : Nat} : Pass1 .d0 a a' ↔ a / 3 ≤ a' ∧ a' ≤ (a + 2) / 3 := .rfl
theorem pass_d1 {a a' : Nat} : Pass1 .d1 a a' ↔ a / 3 ≤ a' ∧ a' ≤ (a + 2) / 3 := .rfl
theorem pass_d2 {a a' : Nat} : Pass1 .d2 a a' ↔ a / 3 ≤ a' ∧ a' ≤ (a + 2) / 3 := .rfl

/-- `n` visits are left in mode `m`, and `a` more are promised to the rest; `l`, `u` are the estimates at this place of the old
word and `l'`, `u'` in the new one. -/
def Inv : Mode → Nat → Nat → Nat → Nat → Nat → Nat → Prop
  | .F, n, a, l, u, l', u' => l ≤ l' ∧ u' ≤ u ∧ n + a ≤ u' ∧ l ≤ 4 * n + 4
  | .W, n, a, l, u, l', u' => 36 * l ≤ l' ∧ u' ≤ 36 * u ∧ n + a ≤ u'
  | .Z, n, a, l, u, l', u' => 6 * l ≤ l' ∧ u' ≤ 6 * u ∧ n + 6 * a ≤ u' ∧ 6 * l ≤ 4 * n + 4
  | .O, n, a, l, u, l', u' => 6 * l ≤ l' ∧ u' ≤ 6 * u ∧ n + 6 * a ≤ u' ∧ 6 * l ≤ 4 * n + 10

/-- One step: the tokens `q` are read, `p` are left, and `b` more visits are promised to the rest. -/
def Fit (m : Mode) (n : Nat) (q p : List Tok) (m' : Mode) (n' b : Nat) : Prop :=
  ∀ l u l' u' a a', 40 ≤ l → Ok l q → Inv m n a l u l' u' → Passes a q a' →
    Inv m' n' (a' + b) (Lo l q) (Up u q) (Lo l' p) (Up u' p) ∧ Ok l' p

/-- What the rule for a digit 1 has to fulfil, if it does not come to the end of the word. -/
def One.Fits (one : One) : Prop := ∀ n w, 4 ≤ (one n w).2.l.length → ∃ q w' b, .d1 :: w = q ++ w' ∧ (one n w).2.l = add b w' ∧
  q ≠ [] ∧ b ≤ 2 ∧ Fit .F (n + 1) q (one n w).1 (one n w).2.m (one n w).2.n b

local macro "fit" : tactic => `(tactic| (
  simp only [Inv, Lo, Up, Ok, Passes, lo_sep, lo_d0, lo_d1, lo_d2, up_sep, up_d0, up_d1, up_d2, lo_digit, up_digit,
    pass_sep, pass_d0, pass_d1, pass_d2, and_true] at *
  omega))

theorem oneA_fits : oneA.Fits := fun n w _ => by
  refine ⟨[.d1], w, 1, rfl, ad_eq _ _, by simp, by decide, fun l u l' u' a a' h o i ⟨b, hb, hc⟩ => ?_⟩
  simp only [oneA]
  fit

theorem oneB_fits : oneB.Fits := fun n w _ => by
  refine ⟨[.d1], w, 0, rfl, (add_zero _).symm, by simp, by decide, fun l u l' u' a a' h o i ⟨b, hb, hc⟩ => ?_⟩
  simp only [oneB]
  fit

theorem oneC_fits {s : Nat} (hs : s ≤ 4) {e : List Tok} (he : e.length ≤ 3) : (oneC s e).Fits := fun n w hw => by
  cases w with
  | nil => simp only [oneC] at hw; omega
  | cons t w =>
    refine ⟨[.d1, t], w, 0, rfl, by cases t <;> exact (add_zero _).symm, by simp, by decide,
      fun l u l' u' a a' h o i ⟨b, hb, c, hc, hd⟩ => ?_⟩
    cases t <;> simp only [oneC] <;> fit

theorem oneD_fits {s : Nat} (hs : s ≤ 2) {e : List Tok} (he : e.length ≤ 3) : (oneD s e).Fits := fun n w hw => by
  cases w with
  | nil => simp only [oneD] at hw; omega
  | cons t w =>
    refine ⟨[.d1, t], w, 0, rfl, by cases t <;> exact (add_zero _).symm, by simp, by decide,
      fun l u l' u' a a' h o i ⟨b, hb, c, hc, hd⟩ => ?_⟩
    cases t <;> simp only [oneD] <;> fit

theorem oneE_fits : oneE.Fits := fun n w hw => by
  cases w with
  | nil => simp [oneE] at hw
  | cons t w =>
    cases t with
    | d0 =>
      refine ⟨[.d1], .d0 :: w, 1, rfl, ?_, by simp, by decide, fun l u l' u' a a' h o i ⟨b, hb, hc⟩ => ?_⟩
      · exact congrArg (_ :: ·) (add_zero w).symm
      · simp only [oneE]; fit
    | d1 | d2 =>
      refine ⟨[.d1, _], w, 0, rfl, (add_zero _).symm, by simp, by decide,
        fun l u l' u' a a' h o i ⟨b, hb, c, hc, hd⟩ => ?_⟩
      simp only [oneE]; fit
    | sep =>
      refine ⟨[.d1, _], w, 2, rfl, ad_eq _ _, by simp, by decide,
        fun l u l' u' a a' h o i ⟨b, hb, c, hc, hd⟩ => ?_⟩
      simp only [oneE]; fit

/-- A run through several tokens, `m` visits left: one separator is written ahead of the tokens that are read. -/
def Run (m : Nat) (q p : List Tok) (m' : Mode) (n' b : Nat) : Prop :=
  ∀ l u l' u' a a', 40 ≤ l → Ok l q → (6 * l ≤ l' ∧ u' ≤ 6 * u ∧ m + 6 * a ≤ u' ∧ 6 * l ≤ 4 * m + 8) →
    Passes a q a' → Inv m' n' (a' + b) (Lo l q) (Up u q) (Lo l' p) (Up u' p) ∧ Ok l' p

/-- One more token of the run. -/
theorem Run.cons {m m₁ n' b : Nat} {t t' : Tok} {q p : List Tok} {m' : Mode} (hq : q ≠ []) (h : Run m₁ q p m' n' b)
    (h1 : m₁ ≤ m / 3 + 2) (h2 : m / 3 ≤ m₁) (ht : t = .d0 ∨ t = .d1 ∨ t = .d2) (k : Nat) (e : t' = digit k) :
    Run m (t :: q) (t' :: p) m' n' b := by
  subst e
  rintro l u l' u' a a' hl ⟨_, o⟩ i ⟨c, hc, hp⟩
  have h40 : 40 ≤ lo t l := by
    cases q with
    | nil => exact absurd rfl hq
    | cons => exact o.1
  have key := h (lo t l) (up t u) (lo (digit k) l') (up (digit k) u') c a' h40 o
    (by rcases ht with rfl | rfl | rfl <;> fit) hp
  exact ⟨key.1, by omega, key.2⟩

theorem through_fits (w : List Tok) (m : Nat) (h : 4 ≤ (through m w).2.l.length) : ∃ q w' b, w = q ++ w' ∧
    (through m w).2.l = add b w' ∧ q ≠ [] ∧ b ≤ 2 ∧ Run m q (through m w).1 (through m w).2.m (through m w).2.n b := by
  induction w generalizing m with
  | nil => simp [through] at h
  | cons t w ih =>
    cases t with
    | d1 =>
      obtain ⟨q, w', b, e, e', hq, hb, r⟩ := ih (m / 3 + 1) h
      exact ⟨.d1 :: q, w', b, by rw [e]; rfl, e', by simp, hb,
        r.cons hq (by omega) (by omega) (.inr (.inl rfl)) _ rfl⟩
    | d0 | d2 | sep =>
      refine ⟨[_], w, 0, rfl, (add_zero _).symm, by simp, by decide, fun l u l' u' a a' hl o i ⟨b, hb, hc⟩ => ?_⟩
      simp only [through]; fit

theorem through'_fits (w : List Tok) (m : Nat) (h : 4 ≤ (through' m w).2.l.length) : ∃ q w' b, w = q ++ w' ∧
    (through' m w).2.l = add b w' ∧ q ≠ [] ∧ b ≤ 2 ∧ Run m q (through' m w).1 (through' m w).2.m (through' m w).2.n b := by
  induction w generalizing m with
  | nil => simp [through'] at h
  | cons t w ih =>
    cases t with
    | d0 =>
      obtain ⟨q, w', b, e, e', hq, hb, r⟩ := ih (m / 3) h
      exact ⟨.d0 :: q, w', b, by rw [e]; rfl, e', by simp, hb,
        r.cons hq (by omega) (by omega) (.inl rfl) _ rfl⟩
    | d1 | d2 =>
      refine ⟨[_], w, 0, rfl, (add_zero _).symm, by simp, by decide, fun l u l' u' a a' hl o i ⟨b, hb, hc⟩ => ?_⟩
      simp only [through']; fit
    | sep =>
      refine ⟨[_], w, 2, rfl, ad_eq _ _, by simp, by decide, fun l u l' u' a a' hl o i ⟨b, hb, hc⟩ => ?_⟩
      simp only [through']; fit

/-- The separator that the run writes first. -/
theorem Run.fit {n n' b : Nat} {q p : List Tok} {m' : Mode} (hq : q ≠ []) (h : Run (2 * n + 1) q p m' n' b) :
    Fit .F (n + 1) (.d1 :: q) (.sep :: p) m' n' b := by
  rintro l u l' u' a a' hl ⟨_, o⟩ i ⟨c, hc, hp⟩
  have h40 : 40 ≤ lo .d1 l := by
    cases q with
    | nil => exact absurd rfl hq
    | cons => exact o.1
  have key := h (lo .d1 l) (up .d1 u) (lo .sep l') (up .sep u') c a' h40 o (by fit) hp
  exact ⟨key.1, by have := i.1; omega, key.2⟩

theorem oneF_fits : oneF.Fits := fun n w hw => by
  obtain ⟨q, w', b, e, e', hq, hb, r⟩ := through_fits w _ hw
  exact ⟨.d1 :: q, w', b, by rw [e]; rfl, e', by simp, hb, r.fit hq⟩

theorem oneG_fits : oneG.Fits := fun n w hw => by
  obtain ⟨q, w', b, e, e', hq, hb, r⟩ := through'_fits w _ hw
  exact ⟨.d1 :: q, w', b, by rw [e]; rfl, e', by simp, hb, r.fit hq⟩

variable {one : One}

/-- One step of the front with enough visits left. -/
theorem front_step (H : one.Fits) {m : Mode} (hm : m ≠ .W) {n : Nat} (hn : 2 ≤ n) (t : Tok) (w : List Tok)
    (hf : ∀ p s, step one ⟨m, n, t :: w⟩ = .go p s → 4 ≤ s.l.length) :
    ∃ q w' p m' n' b, step one ⟨m, n, t :: w⟩ = .go p ⟨m', n', add b w'⟩ ∧ t :: w = q ++ w' ∧
      Fit m n q p m' n' b ∧ b ≤ 2 ∧ (q = [] → b = 0) := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  cases m with
  | W => exact absurd rfl hm
  | Z =>
    refine ⟨[], _, [], .O, n, 0, by rw [add_zero]; rfl, rfl, fun l u l' u' a a' h o i hp => ?_, by decide, fun _ => rfl⟩
    fit
  | O =>
    cases t <;> refine ⟨[_], _, _, _, _, 0, by rw [add_zero]; rfl, rfl,
      fun l u l' u' a a' h o i ⟨b, hb, hc⟩ => ?_, by decide, fun _ => rfl⟩ <;> fit
  | F =>
    cases t with
    | d1 =>
      obtain ⟨q, w', b, e, e', h0, h2, f⟩ := H n w (hf _ _ rfl)
      exact ⟨q, w', _, _, _, b, by rw [← e']; rfl, e, f, h2, fun h => absurd h h0⟩
    | d0 | d2 | sep => 
      refine ⟨[_], _, _, _, _, 0, by rw [add_zero]; rfl, rfl,
        fun l u l' u' a a' h o i ⟨b, hb, hc⟩ => ?_, by decide, fun _ => rfl⟩
      fit

/-! ## The rest of the word -/

/-- The estimates `l`, `u` at the front of `w` fit the word in round `r`, and `a` visits are promised to `w` and already made.
Before the last block the quotient of the estimates is below `1.1 r / (r + 1)`, and the last block has taken at most `1.2 l`
visits.  Inside the last block (`c = 15`) both are a little less exact. -/
def T (r l u a : Nat) (w : List Tok) : Prop := a ≤ u ∧ ∃ σ A c, w = add a (σ ++ num A) ∧ Ok l σ ∧ (c = 0 ∨ c = 15 ∧ σ = []) ∧
  10 * (r + 1) * Up u σ ≤ 11 * r * (Lo l σ + c) ∧ 10 * A ≤ 12 * Lo l σ + 36

/-- The same for a word that a round starts from, with `l` visits at its first token. -/
def J (r l : Nat) (w : List Tok) : Prop := ∃ σ A, w = σ ++ num A ∧ Ok l σ ∧
  10 * (r + 1) * Up l σ ≤ 11 * r * Lo l σ ∧ 10 * A ≤ 12 * Lo l σ + 36

theorem T.tok {r l u a : Nat} (hr : 10 ≤ r) {t : Tok} {w : List Tok} (h : T r l u a (t :: w)) :
    ∃ a', Pass1 t a a' ∧ a' + 2 ≤ up t u ∧ T r (lo t l) (up t u) a' w := by
  obtain ⟨hau, σ, A, c, e, ok, hc, hu, ha⟩ := h
  cases σ with
  | cons t' σ =>
    have hc : c = 0 ∨ c = 15 ∧ σ = [] := hc.imp id (fun h => ⟨h.1, by simp at h⟩)
    have key : ∃ a', Pass1 t a a' ∧ w = add a' (σ ++ num A) ∧ lo t = lo t' ∧ up t = up t' ∧ a' + 2 ≤ up t u := by
      cases t' with
      | sep => cases e; exact ⟨_, rfl, rfl, rfl, rfl, by rw [up_sep]; omega⟩
      | d0 | d1 | d2 =>
        rw [List.cons_append, add] at e
        injection e with e1 e2
        subst e1 e2
        refine ⟨_, ?_, rfl, ?_, ?_, ?_⟩
        · unfold digit; split <;> simp only [Pass1] <;> omega
        · funext x; rw [lo_digit]; rfl
        · funext x; rw [up_digit]; rfl
        · rw [up_digit]; omega
    obtain ⟨a', h1, rfl, h2, h3, h4⟩ := key
    rw [h2, h3] at *
    exact ⟨a', h1, h4, by omega, σ, A, c, rfl, ok.2, hc, hu, ha⟩
  | nil =>
    rw [List.nil_append, add_num] at e
    have hA : a + A ≠ 0 := by intro h; rw [h, num_zero] at e; cases e
    rw [num_succ hA] at e
    injection e with e1 e2
    subst e1 e2
    refine ⟨min ((a + 2) / 3) ((a + A + 1) / 3), ?_, ?_, ?_, [], (a + A + 1) / 3 - min ((a + 2) / 3) ((a + A + 1) / 3), 15,
      ?_, trivial, .inr ⟨rfl, rfl⟩, ?_, ?_⟩
    · unfold digit; split <;> simp only [Pass1] <;> omega
    · rw [up_digit]; omega
    · rw [up_digit]; omega
    · rw [List.nil_append, add_num]; congr 1; omega
    · simp only [Lo, Up, lo_digit, up_digit] at hu ⊢
      have hu : 10 * (r + 1) * u ≤ 11 * r * (l + 15) := Nat.le_trans hu (Nat.mul_le_mul_left _ (by omega))
      have h1 : 10 * (r + 1) * (3 * (u / 3 + 8)) ≤ 11 * r * (3 * (l / 3 - 1 + 15)) := by
        have a : 10 * (r + 1) * (3 * (u / 3 + 8)) ≤ 10 * (r + 1) * u + 10 * (r + 1) * 24 := by
          rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
        have b : 11 * r * (l + 15) + 11 * r * 24 ≤ 11 * r * (3 * (l / 3 - 1 + 15)) := by
          rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
        omega
      have e1 : 10 * (r + 1) * (3 * (u / 3 + 8)) = 3 * (10 * (r + 1) * (u / 3 + 8)) := by ac_rfl
      have e2 : 11 * r * (3 * (l / 3 - 1 + 15)) = 3 * (11 * r * (l / 3 - 1 + 15)) := by ac_rfl
      omega
    · simp only [Lo, lo_digit] at ha ⊢
      omega

/-- A block of `d` digits has taken at least `(3 ^ d + 3) / 6` visits. -/
theorem num_length {A : Nat} (h : A ≠ 0) : 3 ^ (num A).length + 3 ≤ 6 * A := by
  induction A using Nat.strongRecOn with
  | ind A ih =>
    rw [num_succ h, List.length_cons, Nat.pow_succ]
    by_cases h' : (A + 1) / 3 = 0
    · rw [h', num_zero]; simp; omega
    · have := ih _ (by omega) h'
      omega

/-- **With many tokens left, many visits arrive.** -/
theorem T.many {r l u a : Nat} {w : List Tok} (hr : 10 ≤ r) (h : T r l u a w) (hw : 250 * (r + 1) ^ 2 ≤ 3 ^ w.length) :
    40 ≤ l ∧ ∃ σ A c, w = add a (σ ++ num A) ∧ Ok l σ ∧ (c = 0 ∨ c = 15 ∧ σ = [] ∧ 15 * (r + 1) ^ 2 ≤ l) ∧
      10 * (r + 1) * Up u σ ≤ 11 * r * (Lo l σ + c) ∧ 10 * A ≤ 12 * Lo l σ + 36 := by
  have hp : 11 ^ 2 ≤ (r + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  obtain ⟨hau, σ, A, c, rfl, ok, hc, hu, ha⟩ := h
  cases σ with
  | cons t σ => exact ⟨ok.1, _, A, c, rfl, ok, hc.imp id (fun h => by simp at h), hu, ha⟩
  | nil =>
    have hu' : 10 * u ≤ 11 * (l + 15) := by
      simp only [Lo, Up] at hu
      refine Nat.le_of_mul_le_mul_left (c := r + 1) ?_ (by omega)
      calc (r + 1) * (10 * u) = 10 * (r + 1) * u := by ac_rfl
        _ ≤ 11 * r * (l + c) := hu
        _ ≤ 11 * (r + 1) * (l + 15) := Nat.mul_le_mul (by omega) (by omega)
        _ = _ := by ac_rfl
    have key : 15 * (r + 1) ^ 2 ≤ l := by
      rw [List.nil_append, add_num] at hw
      simp only [Lo] at ha
      by_cases h0 : a + A = 0
      · rw [h0, num_zero] at hw; simp at hw; omega
      · have := num_length h0; omega
    exact ⟨by omega, [], A, c, rfl, ok, hc.imp id (fun h => ⟨h.1, h.2, key⟩), hu, ha⟩

/-- **Back in step, both estimates are multiplied by 36 on the rest of the word.** -/
theorem add_rest (A : Nat) (σ : List Tok) {n l u l' u' : Nat} (h : Inv .W n 0 l u l' u') (ok : Ok l σ) :
    ∃ σ' n', add n (σ ++ num A) = σ' ++ num (A + n') ∧ (σ = [] → σ' = []) ∧ Ok l' σ' ∧
      Inv .W n' 0 (Lo l σ) (Up u σ) (Lo l' σ') (Up u' σ') := by
  induction σ generalizing n l u l' u' with
  | nil => exact ⟨[], n, by rw [List.nil_append, List.nil_append, add_num, Nat.add_comm], id, trivial, h⟩
  | cons t σ ih =>
    have key : ∃ t' m, add n (t :: (σ ++ num A)) = t' :: add m (σ ++ num A) ∧
        Inv .W m 0 (lo t l) (up t u) (lo t' l') (up t' u') := by
      obtain ⟨h1, h2, h3⟩ := h
      cases t with
      | sep => exact ⟨.sep, _, rfl, by fit⟩
      | d0 => exact ⟨_, _, rfl, by fit⟩
      | d1 => exact ⟨_, _, rfl, by fit⟩
      | d2 => exact ⟨_, _, rfl, by fit⟩
    obtain ⟨t', m, e, i⟩ := key
    obtain ⟨σ', n', e', _, ok', i'⟩ := ih i ok.2
    have hl : 40 ≤ l := ok.1
    exact ⟨t' :: σ', n', by rw [List.cons_append, e, e']; rfl, by simp, ⟨by have := h.1; omega, ok'⟩, i'⟩

/-- **A round that comes back in step in time leaves a word whose estimates fit the next round.** -/
theorem back {r l u a l' u' n i : Nat} {o w : List Tok} (hr : 10 ≤ r) (h : T r l u a w) (hi : Inv .W n a l u l' u')
    (hw : 250 * (r + 1) ^ 2 ≤ 3 ^ w.length) (ho : Ok i o) (el : Lo i o = l') (eu : Up i o = u') :
    J (r + 1) i (o ++ add n w) := by
  obtain ⟨_, σ, A, c, rfl, ok, hc, hu, ha⟩ := h.many hr hw
  rw [add_add]
  obtain ⟨σ', n', e, e0, ok', i1, i2, i3⟩ := add_rest A σ (n := n + a) hi ok
  subst el eu
  rw [← Lo_append] at i1
  rw [← Up_append] at i2 i3
  refine ⟨o ++ σ', A + n', by rw [e, List.append_assoc], Ok_append ho ok', ?_⟩
  generalize Lo i (o ++ σ') = L' at *
  generalize Up i (o ++ σ') = U' at *
  generalize hL : Lo l σ = L at *
  generalize hU : Up u σ = U at *
  -- the error of this round: `r (r + 2) < (r + 1) ^ 2`
  have hc' : 36 * c * (r * (r + 2)) ≤ L' := by
    rcases hc with rfl | ⟨rfl, rfl, h6⟩
    · simp
    · have : L = l := hL.symm
      subst this
      have : r * (r + 2) ≤ (r + 1) ^ 2 := by rw [Nat.pow_two]; simp only [Nat.mul_add, Nat.add_mul]; omega
      omega
  have q1 : 10 * (r + 1) * U' ≤ 11 * r * (L' + 36 * c) := by
    calc 10 * (r + 1) * U' ≤ 10 * (r + 1) * (36 * U) := Nat.mul_le_mul_left _ i2
      _ = 36 * (10 * (r + 1) * U) := by ac_rfl
      _ ≤ 36 * (11 * r * (L + c)) := Nat.mul_le_mul_left _ hu
      _ = 11 * r * (36 * L + 36 * c) := by rw [← Nat.mul_add]; ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  have q2 : 10 * (r + 1 + 1) * U' ≤ 11 * (r + 1) * L' := by
    refine Nat.le_of_mul_le_mul_left (c := r + 1) ?_ (by omega)
    calc (r + 1) * (10 * (r + 1 + 1) * U') = (r + 2) * (10 * (r + 1) * U') := by
          rw [show r + 1 + 1 = r + 2 from rfl]; ac_rfl
      _ ≤ (r + 2) * (11 * r * (L' + 36 * c)) := Nat.mul_le_mul_left _ q1
      _ = 11 * (r * (r + 2) * L') + 11 * (36 * c * (r * (r + 2))) := by rw [Nat.mul_add, Nat.mul_add]; ac_rfl
      _ ≤ 11 * (r * (r + 2) * L') + 11 * L' := Nat.add_le_add_left (Nat.mul_le_mul_left _ hc') _
      _ = 11 * ((r * (r + 2) + 1) * L') := by rw [Nat.add_mul]; omega
      _ = (r + 1) * (11 * (r + 1) * L') := by
          rw [show r * (r + 2) + 1 = (r + 1) * (r + 1) by simp only [Nat.mul_add, Nat.add_mul]; omega]; ac_rfl
  refine ⟨q2, ?_⟩
  have q3 : 10 * U' ≤ 11 * L' := by
    refine Nat.le_of_mul_le_mul_left (c := r + 1) ?_ (by omega)
    calc (r + 1) * (10 * U') ≤ 10 * (r + 1 + 1) * U' := by
          rw [show (r + 1) * (10 * U') = 10 * (r + 1) * U' by ac_rfl]
          exact Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := q2
      _ = _ := by ac_rfl
  omega

/-! ## A round -/

/-- The front gets from one state to another; the last one may be the first that is back in step. -/
inductive Goes (one : One) : St → St → Prop
  | refl (s : St) : Goes one s s
  | step {s s' s'' : St} {p : List Tok} : s.m ≠ .W → step one s = .go p s' → Goes one s' s'' → Goes one s s''

/-- From `s` on, the front never gets close to the end of the word. -/
def Far (one : One) (r : Nat) (s : St) : Prop := ∀ s', Goes one s s' → 250 * (r + 1) ^ 2 ≤ 3 ^ s'.l.length

theorem ends_add (l : List Tok) (n : Nat) : Ends one ⟨.W, n, l⟩ (add n l) := by
  induction l generalizing n with
  | nil =>
    induction n using Nat.strongRecOn with
    | ind n ih =>
      cases n with
      | zero => rw [add_zero]; exact .done rfl
      | succ n =>
        rw [add, num_succ (by omega)]
        by_cases h : n = 0
        · subst h; exact .go (p := [_]) rfl (by rw [num_zero]; exact .done rfl)
        · exact .go (p := [_]) rfl (ih ((n + 2) / 3) (by omega))
  | cons t l ih =>
    cases n with
    | zero => rw [add_zero]; exact .done rfl
    | succ n => cases t <;> exact .go (p := [_]) rfl (ih _)

theorem sep_num (n : Nat) : Tok.sep ∉ num n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n = 0
    · subst h; rw [num_zero]; simp
    · rw [num_succ h, List.mem_cons, not_or]
      exact ⟨by unfold digit; split <;> simp, ih _ (by omega)⟩

/-- A few more visits make a word of digits longer by at most one digit. -/
theorem length_add {w : List Tok} (hw : .sep ∉ w) {b : Nat} (hb : b ≤ 2) (h : w ≠ [] ∨ b ≤ 1) :
    (add b w).length ≤ w.length + 1 := by
  induction w generalizing b with
  | nil =>
    have h : b = 0 ∨ b = 1 := by have := h.resolve_left (fun h => h rfl); omega
    rcases h with rfl | rfl
    · rw [add, num_zero]; exact Nat.zero_le _
    · rw [add, num_succ (by decide), num_zero]; exact Nat.le_refl _
  | cons t w ih =>
    rw [List.mem_cons, not_or] at hw
    cases t with
    | sep => exact absurd rfl hw.1
    | d0 | d1 | d2 =>
      simp only [add, List.length_cons]
      exact Nat.succ_le_succ (ih hw.2 (by omega) (.inr (by omega)))

theorem T.forty {r l u a : Nat} {w : List Tok} (hr : 10 ≤ r) (h : T r l u a w)
    (hw : .sep ∈ w ∨ 250 * (r + 1) ^ 2 ≤ 3 ^ w.length) : 40 ≤ l := by
  rcases hw with hw | hw
  · obtain ⟨_, σ, A, _, rfl, ok, _⟩ := h
    cases σ with
    | nil => rw [List.nil_append, add_num] at hw; exact absurd hw (sep_num _)
    | cons => exact ok.1
  · exact (h.many hr hw).1

theorem T.toks {r l u a : Nat} (hr : 10 ≤ r) {q w : List Tok} (h : T r l u a (q ++ w))
    (hw : .sep ∈ w ∨ 250 * (r + 1) ^ 2 ≤ 3 ^ (w.length + 1)) :
    ∃ a', Passes a q a' ∧ Ok l q ∧ (q ≠ [] → a' + 2 ≤ Up u q) ∧ T r (Lo l q) (Up u q) a' w := by
  induction q generalizing l u a with
  | nil => exact ⟨a, rfl, trivial, fun h => absurd rfl h, h⟩
  | cons t q ih =>
    have h40 := h.forty hr (hw.imp (by simp; exact .inr ∘ .inr) fun h =>
      Nat.le_trans h (Nat.pow_le_pow_right (by omega) (by simp)))
    obtain ⟨b, hb, hb2, h'⟩ := h.tok hr
    obtain ⟨a', ha, ok, h2, h''⟩ := ih h'
    refine ⟨a', ⟨b, hb, ha⟩, ⟨h40, ok⟩, fun _ => ?_, h''⟩
    by_cases hq : q = []
    · subst hq; cases ha; exact hb2
    · exact h2 hq

theorem T.more {r l u a b : Nat} {w : List Tok} (h : T r l u a w) (hb : a + b ≤ u) : T r l u (a + b) (add b w) := by
  obtain ⟨_, σ, A, c, rfl, h⟩ := h
  exact ⟨hb, σ, A, c, by rw [add_add, Nat.add_comm], h⟩

/-- One step of the front, with everything that is known about the next state. -/
theorem go_on (H : one.Fits) {r l u a l' u' i : Nat} (hr : 10 ≤ r) {s : St} {o : List Tok} (hm : s.m ≠ .W) (hf : Far one r s)
    (h : T r l u a s.l) (hi : Inv s.m s.n a l u l' u') (ho : Ok i o) (el : Lo i o = l') (eu : Up i o = u') :
    ∃ p s' l₁ u₁ a₁ l₂ u₂, step one s = .go p s' ∧ Far one r s' ∧ T r l₁ u₁ a₁ s'.l ∧ Inv s'.m s'.n a₁ l₁ u₁ l₂ u₂ ∧
      Ok i (o ++ p) ∧ Lo i (o ++ p) = l₂ ∧ Up i (o ++ p) = u₂ := by
  obtain ⟨m, n, w⟩ := s
  have hp : 11 ^ 2 ≤ (r + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have big : ∀ {v : List Tok}, 250 * (r + 1) ^ 2 ≤ 3 ^ v.length → 5 ≤ v.length := fun {v} hv =>
    Nat.le_of_not_lt fun hlt => by
      have : 3 ^ v.length ≤ 3 ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
      omega
  have hw := hf _ (.refl _)
  have h40 := (h.many hr hw).1
  have hn : 2 ≤ n := by cases m <;> simp only [Inv] at hi <;> first | omega | exact absurd rfl hm
  cases w with
  | nil => have := big hw; simp at this
  | cons t w =>
    obtain ⟨q, w', p, m', n', b, e, ew, f, hb, hq⟩ := front_step H hm hn t w fun p s hs => by
      have := big (hf _ (.step hm hs (.refl _))); omega
    have hf' : Far one r ⟨m', n', add b w'⟩ := fun s hs => hf s (.step hm e hs)
    have hw' : 250 * (r + 1) ^ 2 ≤ 3 ^ (add b w').length := hf' _ (.refl _)
    have h1 : T r l u a (q ++ w') := by rw [← ew]; exact h
    have hw0 : w' ≠ [] := by
      rintro rfl
      have := big hw'
      have := length_add (w := [.d2]) (by simp) hb (.inl (by simp))
      match b, hb with
      | 0, _ | 1, _ | 2, _ => simp [add, num, digit] at *
    obtain ⟨a', ha, ok, h2, h3⟩ := h1.toks hr (by
      by_cases hs : Tok.sep ∈ w'
      · exact .inl hs
      · exact .inr (Nat.le_trans hw' (Nat.pow_le_pow_right (by omega) (length_add hs hb (.inl hw0)))))
    obtain ⟨hi', op⟩ := f _ _ _ _ _ _ h40 ok hi ha
    have hab : a' + b ≤ Up u q := by
      by_cases h0 : q = []
      · have := h3.1; have := hq h0; omega
      · have := h2 h0; omega
    exact ⟨p, _, _, _, _, _, _, e, hf', h3.more hab, hi', Ok_append ho (by rw [el]; exact op),
      by rw [Lo_append, el], by rw [Up_append, eu]⟩

theorem no_stop (H : one.Fits) {r i : Nat} (hr : 10 ≤ r) {s : St} (hs : Stops one s) {l u a l' u' : Nat} {o : List Tok}
    (hm : s.m ≠ .W) (hf : Far one r s) (h : T r l u a s.l) (hi : Inv s.m s.n a l u l' u') (ho : Ok i o) (el : Lo i o = l')
    (eu : Up i o = u') : False := by
  induction hs generalizing l u a l' u' o with
  | now e' =>
    obtain ⟨p, s', _, _, _, _, _, e, _⟩ := go_on H hr hm hf h hi ho el eu
    rw [e] at e'; cases e'
  | @go _ s' _ e' hs ih =>
    obtain ⟨p, s₁, _, _, _, _, _, e, hf', h', hi', ho', el', eu'⟩ := go_on H hr hm hf h hi ho el eu
    rw [e] at e'; cases e'
    by_cases hW : s'.m = .W
    · obtain ⟨m, n, w⟩ := s'; cases hW; exact not_stops_W hs
    · exact ih hW hf' h' hi' ho' el' eu'

theorem Ends.unique {s : St} {y y' : List Tok} (h : Ends one s y) (h' : Ends one s y') : y = y' := by
  induction h generalizing y' with
  | done e => cases h' with
    | done e' => rw [e] at e'; cases e'; rfl
    | go e' _ => rw [e] at e'; cases e'
  | go e _ ih => cases h' with
    | done e' => rw [e] at e'; cases e'
    | go e' h' => rw [e] at e'; cases e'; rw [ih h']

theorem good_end (H : one.Fits) {r i : Nat} (hr : 10 ≤ r) {s : St} {y : List Tok} (hs : Ends one s y) {l u a l' u' : Nat}
    {o : List Tok} (hm : s.m ≠ .W) (hf : Far one r s) (h : T r l u a s.l) (hi : Inv s.m s.n a l u l' u') (ho : Ok i o)
    (el : Lo i o = l') (eu : Up i o = u') : J (r + 1) i (o ++ y) := by
  induction hs generalizing l u a l' u' o with
  | done e' =>
    obtain ⟨p, s', _, _, _, _, _, e, _⟩ := go_on H hr hm hf h hi ho el eu
    rw [e] at e'; cases e'
  | @go _ s' _ _ e' hs ih =>
    obtain ⟨p, s₁, _, _, _, _, _, e, hf', h', hi', ho', el', eu'⟩ := go_on H hr hm hf h hi ho el eu
    rw [e] at e'; cases e'
    rw [← List.append_assoc]
    by_cases hW : s'.m = .W
    · obtain ⟨m, n, w⟩ := s'
      cases hW
      rw [hs.unique (ends_add _ _)]
      exact back hr h' hi' (hf' _ (.refl _)) ho' el' eu'
    · exact ih hW hf' h' hi' ho' el' eu'

/-! ## The front of the word that no longer changes -/

/-- A round goes through `P` without changing it; `n` visits come out behind it, and `b` more are promised to the rest. -/
def Still (one : One) (P : List Tok) (n b : Nat) : Prop := b ≤ 3 * n + 4 ∧ ∀ v, Goes one ⟨.F, 1, P ++ v⟩ ⟨.F, n, add b v⟩ ∧
  ∀ y, Ends one ⟨.F, n, add b v⟩ y → Ends one ⟨.F, 1, P ++ v⟩ (P ++ y)

/-- The same by computation, for a word of separators and 0s. -/
def still : Nat → List Tok → Option Nat
  | n, [] => some n
  | n, .sep :: w => still (2 * n) w
  | n, .d0 :: w => if n % 3 = 1 then still ((n + 2) / 3) w else none
  | _, _ => none

theorem still_goes {n i : Nat} {P : List Tok} (h : still n P = some i) (v : List Tok) :
    Goes one ⟨.F, n, P ++ v⟩ ⟨.F, i, v⟩ ∧ ∀ y, Ends one ⟨.F, i, v⟩ y → Ends one ⟨.F, n, P ++ v⟩ (P ++ y) := by
  induction P generalizing n with
  | nil => cases h; exact ⟨.refl _, fun _ h => h⟩
  | cons t P ih =>
    cases t with
    | sep =>
      have := ih h
      exact ⟨.step (by simp) rfl this.1, fun y hy => .go (p := [.sep]) rfl (this.2 y hy)⟩
    | d0 =>
      simp only [still] at h
      split at h
      · rename_i hn
        have := ih h
        have e : step one ⟨.F, n, .d0 :: (P ++ v)⟩ = .go [.d0] ⟨.F, (n + 2) / 3, P ++ v⟩ := by
          have : step one ⟨.F, n, .d0 :: (P ++ v)⟩ = .go [digit ((n + 2) % 3)] ⟨.F, (n + 2) / 3, P ++ v⟩ := by
            cases n <;> rfl
          rw [this, show (n + 2) % 3 = 0 by omega]; rfl
        exact ⟨.step (by simp) e this.1, fun y hy => .go (p := [.d0]) e (this.2 y hy)⟩
      · cases h
    | d1 => cases h
    | d2 => cases h

theorem still_ok {P : List Tok} {n : Nat} (h : still 1 P = some n) : Still one P n 0 :=
  ⟨by omega, fun v => by rw [add_zero]; exact still_goes h v⟩

/-- For `oneA` a digit 1 can stay as it is, too: every round promises one more visit to the rest there.  `a` visits are
promised already. -/
def stillA : Nat → Nat → List Tok → Option (Nat × Nat)
  | n, a, [] => some (n, a)
  | n, a, .sep :: w => stillA (2 * n) (2 * a) w
  | n, a, t :: w =>
    let d := match t with | .d0 => 0 | .d1 => 1 | _ => 2
    if (a + d) % 3 = 0 ∧ digit ((n + 2) % 3) = t then stillA ((n + 2) / 3) ((a + d) / 3) w
    else if (a + d) % 3 = 1 ∧ 0 < n ∧ digit ((n - 1) % 3) = t then stillA (1 + (n - 1) / 3) ((a + d) / 3 + 1) w
    else none

theorem stillA_goes {n a i b : Nat} {P : List Tok} (h : stillA n a P = some (i, b)) (v : List Tok) :
    Goes oneA ⟨.F, n, add a (P ++ v)⟩ ⟨.F, i, add b v⟩ ∧
      ∀ y, Ends oneA ⟨.F, i, add b v⟩ y → Ends oneA ⟨.F, n, add a (P ++ v)⟩ (P ++ y) := by
  induction P generalizing n a with
  | nil => cases h; exact ⟨.refl _, fun _ h => h⟩
  | cons t P ih =>
    have dig : ∀ d t, d < 3 → digit d = t →
        (if (a + d) % 3 = 0 ∧ digit ((n + 2) % 3) = t then stillA ((n + 2) / 3) ((a + d) / 3) P
          else if (a + d) % 3 = 1 ∧ 0 < n ∧ digit ((n - 1) % 3) = t then stillA (1 + (n - 1) / 3) ((a + d) / 3 + 1) P
          else none) = some (i, b) →
        Goes oneA ⟨.F, n, add a (t :: (P ++ v))⟩ ⟨.F, i, add b v⟩ ∧
          ∀ y, Ends oneA ⟨.F, i, add b v⟩ y → Ends oneA ⟨.F, n, add a (t :: (P ++ v))⟩ (t :: (P ++ y)) := by
      rintro d t hd rfl h
      rw [add_digit _ _ hd]
      split at h
      · rename_i hc
        have := ih h
        rw [hc.1]
        have e : step oneA ⟨.F, n, digit 0 :: add ((a + d) / 3) (P ++ v)⟩ =
            .go [digit d] ⟨.F, (n + 2) / 3, add ((a + d) / 3) (P ++ v)⟩ := by
          rw [← hc.2]; cases n <;> rfl
        exact ⟨.step (by simp) e this.1, fun y hy => .go (p := [_]) e (this.2 y hy)⟩
      · split at h
        · rename_i hc
          have := ih h
          rw [hc.1]
          obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
          have e : step oneA ⟨.F, m + 1, digit 1 :: add ((a + d) / 3) (P ++ v)⟩ =
              .go [digit d] ⟨.F, 1 + (m + 1 - 1) / 3, add ((a + d) / 3 + 1) (P ++ v)⟩ := by
            rw [← hc.2.2, Nat.add_comm ((a + d) / 3), ← add_add, ← ad_eq _ 1]; rfl
          exact ⟨.step (by simp) e this.1, fun y hy => .go (p := [_]) e (this.2 y hy)⟩
        · cases h
    cases t with
    | sep =>
      have := ih h
      exact ⟨.step (by simp) rfl this.1, fun y hy => .go (p := [.sep]) rfl (this.2 y hy)⟩
    | d0 => exact dig 0 _ (by omega) rfl h
    | d1 => exact dig 1 _ (by omega) rfl h
    | d2 => exact dig 2 _ (by omega) rfl h

theorem stillA_ok {P : List Tok} {n b : Nat} (hb : b ≤ 3 * n + 4) (h : stillA 1 0 P = some (n, b)) : Still oneA P n b :=
  ⟨hb, fun v => by have := stillA_goes h v; rwa [add_zero] at this⟩

theorem Goes.trans {a b c : St} (h : Goes one a b) (h' : Goes one b c) : Goes one a c := by
  induction h with
  | refl => exact h'
  | step hm e _ ih => exact .step hm e (ih h')

/-- One round of a word whose first part `P` no longer changes. -/
theorem round_J (H : one.Fits) {r i b : Nat} (hr : 10 ≤ r) {P v : List Tok} (hP : Still one P i b) (h : J r (i + b) v)
    (hf : Far one r ⟨.F, 1, P ++ v⟩) (T1 : one.Any) :
    ∃ v', Ends one ⟨.F, 1, P ++ v⟩ (P ++ v') ∧ J (r + 1) (i + b) v' := by
  obtain ⟨hb, hP⟩ := hP
  obtain ⟨g, e⟩ := hP v
  obtain ⟨σ, A, rfl, ok, hu, ha⟩ := h
  have hf' : Far one r ⟨.F, i, add b (σ ++ num A)⟩ := fun s hs => hf s (g.trans hs)
  have t : T r (i + b) (i + b) b (add b (σ ++ num A)) := ⟨by omega, σ, A, 0, rfl, ok, .inl rfl, hu, ha⟩
  have iv : Inv .F i b (i + b) (i + b) (i + b) (i + b) := ⟨by omega, by omega, by omega, by omega⟩
  rcases any_round T1 (add b (σ ++ num A)) i with hs | ⟨y, hy⟩
  · exact (no_stop H hr hs (fun h => nomatch h) hf' t iv (o := []) trivial rfl rfl).elim
  · exact ⟨y, e _ hy, good_end H hr hy (fun h => nomatch h) hf' t iv (o := []) trivial rfl rfl⟩

theorem Reach.unique {l₀ l l' : List Tok} {k : Nat} (h : Reach one l₀ k l) (h' : Reach one l₀ k l') : l = l' := by
  induction h generalizing l' with
  | zero => cases h'; rfl
  | succ _ e ih => cases h' with
    | succ h' e' => cases ih h'; exact e.unique e'

/-! ## The first rounds, by running them -/

def ev (one : One) : Nat → St → Option (List Tok)
  | 0, _ => none
  | f + 1, s => match step one s with
    | .stop => none
    | .done l => some l
    | .go p s' => (ev one f s').map (p ++ ·)

theorem ev_ends {f : Nat} {s : St} {y : List Tok} (h : ev one f s = some y) : Ends one s y := by
  induction f generalizing s y with
  | zero => cases h
  | succ f ih =>
    simp only [ev] at h
    split at h
    · cases h
    · rename_i e; cases h; exact .done e
    · rename_i p s' e
      cases h' : ev one f s' with
      | none => rw [h'] at h; cases h
      | some z => rw [h'] at h; cases h; exact .go e (ih h')

def evs (one : One) (f : Nat) : Nat → List Tok → Option (List Tok)
  | 0, w => some w
  | k + 1, w => (evs one f k w).bind fun w => ev one f ⟨.F, 1, w⟩

theorem evs_reach {f k : Nat} {l₀ l : List Tok} (h : evs one f k l₀ = some l) :
    Reach one l₀ k l ∧ ∀ j x, j < k → Reach one l₀ j x → ¬ Stops one ⟨.F, 1, x⟩ := by
  induction k generalizing l with
  | zero => cases h; exact ⟨.zero, fun j _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ k ih =>
    simp only [evs] at h
    cases h' : evs one f k l₀ with
    | none => rw [h'] at h; cases h
    | some z =>
      rw [h'] at h
      obtain ⟨a, b⟩ := ih h'
      have e := ev_ends h
      refine ⟨.succ a e, fun j x hj hx => ?_⟩
      by_cases hk : j < k
      · exact b j x hk hx
      · obtain rfl : j = k := by omega
        cases hx.unique a; exact e.not_stops

/-- The word after `k` rounds is `P σ num(A)`: a check by computation.  `i` is the number of visits behind `P`. -/
def Start (one : One) (l₀ : List Tok) (f k : Nat) (P σ : List Tok) (i A : Nat) : Prop :=
  10 ≤ k ∧ evs one f k l₀ = some (P ++ (σ ++ ad [] A)) ∧ Ok i σ ∧
    10 * (k + 1) * Up i σ ≤ 11 * k * Lo i σ ∧ 10 * A ≤ 12 * Lo i σ + 36

instance {l₀ : List Tok} {f k i : Nat} {P σ : List Tok} {A : Nat} : Decidable (Start one l₀ f k P σ i A) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- **If some round stops, then in some round `r` the front comes to a place with `g` tokens left and
`3 ^ g < 250 (r + 1) ^ 2`**: the front is still out of step there, or just back in step. -/
theorem stop_near_end (H : one.Fits) (T1 : one.Any) {l₀ : List Tok} {f R i b A : Nat} {P σ : List Tok}
    (hP : Still one P i b) (S : Start one l₀ f R P σ (i + b) A) {k : Nat} {l : List Tok} (hr : Reach one l₀ k l)
    (hs : Stops one ⟨.F, 1, l⟩) :
    ∃ r w s, R ≤ r ∧ Reach one l₀ r w ∧ Goes one ⟨.F, 1, w⟩ s ∧ 3 ^ s.l.length < 250 * (r + 1) ^ 2 := by
  refine Classical.byContradiction fun hn => ?_
  obtain ⟨h10, he, ok, hu, ha⟩ := S
  obtain ⟨h0, hb⟩ := evs_reach he
  have hf : ∀ r w, R ≤ r → Reach one l₀ r w → Far one r ⟨.F, 1, w⟩ := fun r w h1 h2 s h3 =>
    Nat.le_of_not_lt fun h5 => hn ⟨r, w, s, h1, h2, h3, h5⟩
  have key : ∀ d, ∃ v, Reach one l₀ (R + d) (P ++ v) ∧ J (R + d) (i + b) v := by
    intro d
    induction d with
    | zero => exact ⟨_, h0, σ, A, by rw [ad_eq]; rfl, ok, hu, ha⟩
    | succ d ih =>
      obtain ⟨v, hv, hj⟩ := ih
      obtain ⟨v', e, hj'⟩ := round_J H (by omega) hP hj (hf _ _ (by omega) hv) T1
      exact ⟨v', .succ hv e, hj'⟩
  by_cases hk : k < R
  · exact hb k l hk hr hs
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hk)
    obtain ⟨v, hv, hj⟩ := key d
    obtain ⟨v', e, _⟩ := round_J H (by omega) hP hj (hf _ _ (by omega) hv) T1
    cases hr.unique hv
    exact e.not_stops hs

end TM.Front
