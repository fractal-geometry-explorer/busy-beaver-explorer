import Jump

/-!
# The end of an epoch, for every right word

`Jump.lean` follows the right word for as long as no application of σ meets its end.  Here is the application that does.
Every right word splits into digits, a digit being two or three cells of a 4-cycle or of a 2-cycle of σ:

    form 0:  0 0 1^(k+1)      form 1:  0 1 1^(k+1)      form 2:  0 0 0 1^k      form 3:  0 1 0 1^k

(the form counts the applications before the digit first stands as `0 0 1^(k+1)`, the only form that passes something on
to the next digit).  `time` is the number of the application that reaches the last digit, and `epoch_end` gives the
exact tape at that moment: the register has gone up by `time`, and behind it stands, digit by digit,

    1 X    for k = 0           1 c 0 X    for k = e + 1, with c the e binary digits of (time of the rest - 1) mod 2^e.

So the left word at the end of an epoch is an explicit function of the right word at its start, for every register, every left
word below it and every tape behind the right word.  What it does not give is the reset that follows, which turns this left word
into the next right word.
-/

namespace H145349.Link

open TM

/-- The `t`-th application of σ on `s` runs into the last digit; `P` is what it leaves on the left word (behind the marks), `l` what
is left of the right word. -/
inductive End : Nat → List Bool → (Tape → Tape) → List Bool → Prop
  | last (r) : End 1 (false :: false :: r) id r
  | seq {a t s u P l} : It a s u → End t u P l → End (a + t) s P l
  | one {q P l} : End 1 (false :: false :: q) P l →
      End 1 (false :: false :: true :: false :: false :: q)
        (fun L => P (app [true, false, true, false, true, true] L)) l
  | block {e c u P l} : c < 2 ^ e → End (c + 1) u P l →
      End 1 (false :: false :: (List.replicate (e + 2) true ++ u))
        (fun L => P (marks 0 (bits (e + 1) (2 ^ e + c) L))) l

theorem End.pos {t : Nat} {s : List Bool} {P : Tape → Tape} {l : List Bool} (h : End t s P l) : 1 ≤ t := by
  induction h <;> omega

/-- From `L | 1^(k+2) s`, as `PA`. -/
def EA (t : Nat) (s : List Bool) (P : Tape → Tape) (l : List Bool) : Prop :=
  ∀ (k w V : Nat) (L L0 X : Tape), V + (t - 1) < 2 ^ w →
    bits w V L0 = rep k [false, false] (cons true (cons true L)) →
    Go (t - 1) (F L (List.replicate (k + 2) true ++ s) X) (F (P (marks 0 (bits w (V + (t - 1)) L0))) l X)

/-- One application that starts at a chain of marks, as `PM`. -/
def EM (t : Nat) (s : List Bool) (P : Tape → Tape) (l : List Bool) : Prop :=
  t = 1 → ∀ (r : List Bool), s = false :: false :: r → ∀ (j : Nat) (L X : Tape),
    Go 0 (F (marks j L) r X) (F (P (marks j L)) l X)

theorem ea_of_em {r l : List Bool} {P : Tape → Tape} (h : EM 1 (false :: false :: r) P l) :
    EA 1 (false :: false :: r) P l := by
  intro k w V L L0 X _ hb
  have h3 := (go_push k L r X).trans (h rfl r rfl 0 (rep k [false, false] (cons true (cons true L))) X)
  have e : V + (1 - 1) = V := by omega
  rw [e, hb]
  exact h3

theorem End.claim {t : Nat} {s : List Bool} {P : Tape → Tape} {l : List Bool} (h : End t s P l) :
    EA t s P l ∧ EM t s P l := by
  induction h with
  | last r =>
    have m : EM 1 (false :: false :: r) id r := by
      intro _ r' h j L X
      simp only [List.cons.injEq, true_and] at h
      subst h
      exact Go.refl _
    exact ⟨ea_of_em m, m⟩
  | @seq a t s u P l h1 h2 ih =>
    have ht := h2.pos
    refine ⟨?_, ?_⟩
    · intro k w V L L0 X hV hb
      rcases Nat.eq_zero_or_pos a with ha | ha
      · subst ha
        rw [h1.eq_of_zero rfl, Nat.zero_add]
        rw [Nat.zero_add] at hV
        exact ih.1 k w V L L0 X hV hb
      · have g1 := h1.claim.1 ha k w V L L0 X (by omega) hb
        obtain ⟨k', L', b1, b2⟩ := bits_inc w (V + (a - 1)) L0 (by omega)
        have g2 := ih.1 k' w (V + (a - 1) + 1) L' L0 X (by omega) b2
        have g3 : Go 1 (F (bits w (V + (a - 1)) L0) (false :: u) X) (F L' (List.replicate (k' + 2) true ++ u) X) := by
          refine ⟨4 * k' + 10, by omega, ?_⟩
          have h := carry k' L' (rT u X)
          have z := rep_app_comm k' [true, true] (rT u X)
          simp only [app_cons, app_nil] at z
          unfold F
          rw [b1, rT_ones]
          rw [z] at h
          exact h
        have g4 := (g1.trans g3).trans g2
        have e : V + (a - 1) + 1 + (t - 1) = V + (a + t - 1) := by omega
        rw [e] at g4
        exact g4.mono (by omega)
    · intro hn r hr j L X
      have ha : a = 0 := by omega
      subst ha
      have e := h1.eq_of_zero rfl
      subst e
      exact ih.2 (by omega) r hr j L X
  | @one q P l _ ih =>
    have m : EM 1 (false :: false :: true :: false :: false :: q)
        (fun L => P (app [true, false, true, false, true, true] L)) l := by
      intro _ r' h j L X
      simp only [List.cons.injEq, true_and] at h
      subst h
      have h1 : Go 0 (F (marks j L) (true :: false :: false :: q) X) (F (marks (j + 1) L) q X) :=
        ⟨8, by omega, push1 (marks j L) (rT q X)⟩
      exact h1.trans (ih.2 rfl q rfl (j + 1) L X)
    exact ⟨ea_of_em m, m⟩
  | @block e c u P l hc _ ih =>
    have m : EM 1 (false :: false :: (List.replicate (e + 2) true ++ u))
        (fun L => P (marks 0 (bits (e + 1) (2 ^ e + c) L))) l := by
      intro _ r' h j L X
      simp only [List.cons.injEq, true_and] at h
      subst h
      have h1 := ih.1 e (e + 1) (2 ^ e) (marks j L) (marks j L) X (by rw [Nat.pow_succ]; omega) (bits_pow e _)
      exact h1.mono (by omega)
    exact ⟨ea_of_em m, m⟩

/-- `t` applications on the machine, the last of which runs into the last digit. -/
theorem End.sound {t : Nat} {s : List Bool} {P : Tape → Tape} {l : List Bool} (h : End t s P l)
    (w V : Nat) (L0 X : Tape) (hV : V + t < 2 ^ w) :
    Go t (F (bits w V L0) (false :: s) X) (F (P (marks 0 (bits w (V + t) L0))) l X) := by
  have ht := h.pos
  obtain ⟨k, L', h1, h2⟩ := bits_inc w V L0 (by omega)
  have h3 := h.claim.1 k w (V + 1) L' L0 X (by omega) h2
  have h4 : Go 1 (F (bits w V L0) (false :: s) X) (F L' (List.replicate (k + 2) true ++ s) X) := by
    refine ⟨4 * k + 10, by omega, ?_⟩
    have h := carry k L' (rT s X)
    have z := rep_app_comm k [true, true] (rT s X)
    simp only [app_cons, app_nil] at z
    unfold F
    rw [h1, rT_ones]
    rw [z] at h
    exact h
  have h5 := h4.trans h3
  have e : V + 1 + (t - 1) = V + t := by omega
  rw [e] at h5
  exact h5.mono (by omega)

/-- The first `a < t` applications do not meet the end. -/
theorem End.split {t : Nat} {s : List Bool} {P : Tape → Tape} {l : List Bool} (h : End t s P l) :
    ∀ a b, t = a + (b + 1) → ∃ u, It a s u ∧ End (b + 1) u P l := by
  have base : ∀ {s : List Bool} {P : Tape → Tape} {l : List Bool}, End 1 s P l →
      ∀ a b, 1 = a + (b + 1) → ∃ u, It a s u ∧ End (b + 1) u P l := by
    intro s P l h a b hab
    have h1 : a = 0 := by omega
    have h2 : b = 0 := by omega
    subst h1 h2; exact ⟨s, .zero _, h⟩
  induction h with
  | last r => exact base (.last r)
  | @seq c t s u P l h1 h2 ih =>
    intro a b hab
    rcases Nat.le_total a c with hac | hac
    · obtain ⟨m, g1, g2⟩ := h1.split a (c - a) (by omega)
      refine ⟨m, g1, ?_⟩
      have e : b + 1 = (c - a) + t := by omega
      rw [e]; exact .seq g2 h2
    · obtain ⟨m, g1, g2⟩ := ih (a - c) b (by omega)
      refine ⟨m, ?_, g2⟩
      have e : a = c + (a - c) := by omega
      rw [e]; exact .seq h1 g1
  | one h _ => exact base (.one h)
  | block hc h _ => exact base (.block hc h)

theorem End.start {t : Nat} {s : List Bool} {P : Tape → Tape} {l : List Bool} (h : End t s P l) :
    t = 1 → ∃ q, s = false :: false :: q := by
  induction h with
  | last r => intro _; exact ⟨r, rfl⟩
  | @seq a t s u P l h1 h2 ih =>
    intro hn
    have := h2.pos
    have ha : a = 0 := by omega
    subst ha
    rw [h1.eq_of_zero rfl]; exact ih (by omega)
  | one _ _ => intro _; exact ⟨_, rfl⟩
  | block _ _ _ => intro _; exact ⟨_, rfl⟩

/-! ## Digits -/

/-- A digit: the form (0 to 3) and `k`. -/
structure Dig where
  form : Fin 4
  k : Nat

def Dig.word : Dig → List Bool
  | ⟨0, k⟩ => false :: false :: List.replicate (k + 1) true
  | ⟨1, k⟩ => false :: true :: List.replicate (k + 1) true
  | ⟨2, k⟩ => false :: false :: false :: List.replicate k true
  | ⟨3, k⟩ => false :: true :: false :: List.replicate k true

/-- The right word with the digits `ds` and the last digit `z`. -/
def word : List Dig → Dig → List Bool
  | [], z => z.word
  | d :: ds, z => d.word ++ word ds z

/-- The number of the application that runs into the last digit. -/
def time : List Dig → Dig → Nat
  | [], z => z.form.val + 1
  | ⟨f, 0⟩ :: ds, z => f.val + (4 * (time ds z - 1) + 1)
  | ⟨f, e + 1⟩ :: ds, z => f.val + (2 * ((time ds z - 1) / 2 ^ e) + 1)

/-- What the digits have become on the left, in front of a left word that ends in a mark. -/
def out : List Dig → Dig → Tape → Tape
  | [], _, L => L
  | ⟨_, 0⟩ :: ds, z, L => out ds z (app [true, false, true, false, true, true] L)
  | ⟨_, e + 1⟩ :: ds, z, L => out ds z (marks 0 (bits (e + 1) (2 ^ e + (time ds z - 1) % 2 ^ e) L))

/-- After `form` applications the digit stands as `0 0 1^(k+1)`. -/
theorem Dig.settle (d : Dig) (r : List Bool) :
    It d.form.val (d.word ++ r) (false :: false :: (List.replicate (d.k + 1) true ++ r)) := by
  obtain ⟨⟨f, hf⟩, k⟩ := d
  have hc : f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3 := by omega
  rcases hc with h | h | h | h <;> subst h
  · exact .zero _
  · exact .r01 _
  · exact .seq (a := 1) (b := 1) (.r000 _) (.r01 _)
  · exact .seq (a := 1) (b := 2) (.r01 _) (.seq (a := 1) (b := 1) (.r000 _) (.r01 _))

theorem time_pos : ∀ (ds : List Dig) (z : Dig), 1 ≤ time ds z
  | [], z => by simp [time]
  | ⟨f, 0⟩ :: ds, z => by simp only [time]; omega
  | ⟨f, e + 1⟩ :: ds, z => by simp only [time]; omega

theorem end_word : ∀ (ds : List Dig) (z : Dig),
    End (time ds z) (word ds z) (out ds z) (List.replicate (z.k + 1) true)
  | [], z => by
    have h := z.settle []
    simp only [List.append_nil] at h
    exact .seq h (.last _)
  | ⟨f, 0⟩ :: ds, z => by
    have ih := end_word ds z
    have hp := time_pos ds z
    obtain ⟨u, h1, h2⟩ := ih.split (time ds z - 1) 0 (by omega)
    obtain ⟨q, rfl⟩ := h2.start rfl
    exact .seq (Dig.settle ⟨f, 0⟩ (word ds z)) (.seq (It.cyc1 _ h1) (.one h2))
  | ⟨f, e + 1⟩ :: ds, z => by
    have ih := end_word ds z
    have hp := time_pos ds z
    have hq : 0 < 2 ^ e := Nat.pow_pos (by omega)
    have hd := Nat.div_add_mod (time ds z - 1) (2 ^ e)
    have hm := Nat.mod_lt (time ds z - 1) hq
    rw [Nat.mul_comm] at hd
    obtain ⟨u, h1, h2⟩ := ih.split ((time ds z - 1) / 2 ^ e * 2 ^ e) ((time ds z - 1) % 2 ^ e) (by omega)
    exact .seq (Dig.settle ⟨f, e + 1⟩ (word ds z)) (.seq (It.cycB e _ h1) (.block hm h2))

/-- **The end of an epoch.**  From the frame `V | 0 s`, with `s` the word of the digits `ds`, `z`, the machine reaches the frame with `V + time`
in the register, the digits `ds` written behind it, and only the ones of the last digit left on the right. -/
theorem epoch_end (ds : List Dig) (z : Dig) (w V : Nat) (L X : Tape) (h : V + time ds z < 2 ^ w) :
    Go (time ds z) (F (bits w V L) (false :: word ds z) X)
      (F (out ds z (marks 0 (bits w (V + time ds z) L))) (List.replicate (z.k + 1) true) X) :=
  (end_word ds z).sound w V L X h

end H145349.Link
