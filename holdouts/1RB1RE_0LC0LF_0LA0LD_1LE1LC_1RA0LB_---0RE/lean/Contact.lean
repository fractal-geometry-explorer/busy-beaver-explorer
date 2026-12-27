import Leap

/-! # A halt needs a contact

`Inv` is a pattern of remainders mod 3 and 2 in the two lists.  `inv_step`: from a stage with this pattern there is always a rule, and the pattern
stays, unless the stage is a **contact**: a first run longer than 2 is about to be pushed down (`k ≥ 2`) while it stands directly on a run that is even or,
for the bottom run, 3 mod 6 (`Bad`).  Normally single 1s lie between the two.  So a halt needs a contact (`halt_needs_contact`), whatever the lists are. -/

namespace H40254

open TM

/-- Nothing but empty runs. -/
def Blank (T : List Nat) : Prop := ∀ x ∈ T, x = 0

instance (T : List Nat) : Decidable (Blank T) := inferInstanceAs (Decidable (∀ x ∈ T, x = 0))

/-- A run on top of `T` must not be longer than 1. -/
def Bad (T : List Nat) : Prop := if Blank T.tail then hd T % 6 = 3 else hd T % 2 = 0

instance (T : List Nat) : Decidable (Bad T) := by unfold Bad; infer_instance

/-- The pattern below the first run: every run is 1 mod 3, the bottom one 0 or 1 mod 3. -/
def Low : List Nat → Prop
  | [] => True
  | u :: T => if Blank T then u % 3 ≠ 2 else u % 3 = 1 ∧ Low T ∧ (u = 1 ∨ ¬ Bad T)

/-- The first run `h` on the runs `T`; `z` says that the second list starts with a 0. -/
def Top (h : Nat) (T : List Nat) (z : Prop) : Prop :=
  if Blank T then h % 3 ≠ 0 ∨ (h % 2 = 0 ∧ z) else Low T ∧ (h % 3 = 2 ∨ (h % 6 = 1 ∧ z))

/-- After the last push: a 2 on any run. -/
def Mid (S : List Nat) : Prop := ∃ m T, S = 2 :: m :: T ∧ if Blank T then m % 3 ≠ 2 else m % 3 = 1 ∧ Low T

def Inv : Sk → Prop
  | .B S V => 0 < hd S ∧ (Top (hd S) S.tail (hd V = 0) ∨ (hd V = 0 ∧ Mid S))
  | .C S V => Top (hd S) S.tail True ∨ Mid S ∨ (hd V = 0 ∧ Low S)

/-- A first run longer than 2 stands directly on a bad run and is about to be pushed down. -/
def Contact : Sk → Prop
  | .B S V => 2 ≤ hd V ∧ 2 < hd S ∧ Bad S.tail
  | .C _ _ => False

theorem blank_nil : Blank [] := fun _ h => nomatch h

theorem blank_cons {x : Nat} {T : List Nat} : Blank (x :: T) ↔ x = 0 ∧ Blank T := by simp [Blank]

theorem blank_hd {T : List Nat} (h : Blank T) : hd T = 0 := by
  cases T with
  | nil => rfl
  | cons x T => exact (blank_cons.mp h).1

theorem blank_tail {T : List Nat} (h : Blank T) : Blank T.tail := fun x hx => h x (List.mem_of_mem_tail hx)

theorem low_blank {T : List Nat} (h : Blank T) : Low T := by
  cases T with
  | nil => trivial
  | cons x T => rw [blank_cons] at h; simp [Low, h.1, h.2]

theorem not_bad_blank {T : List Nat} (h : Blank T) : ¬ Bad T := by simp [Bad, blank_tail h, blank_hd h]

theorem top_alone {h : Nat} {T : List Nat} {z : Prop} (hT : Blank T) (hh : h % 3 ≠ 0) : Top h T z := by simp [Top, hT, hh]

/-- What stands in a list that is not blank. -/
theorem low_cons {T : List Nat} (hT : ¬ Blank T) (hl : Low T) :
    (Blank T.tail ∧ hd T % 3 ≠ 2 ∧ 0 < hd T) ∨ (¬ Blank T.tail ∧ hd T % 3 = 1 ∧ Low T.tail ∧ (hd T = 1 ∨ ¬ Bad T.tail)) := by
  cases T with
  | nil => exact absurd blank_nil hT
  | cons t T =>
    by_cases hb : Blank T
    · simp only [Low, hb, ite_eq_left] at hl
      refine Or.inl ⟨hb, hl, Nat.pos_of_ne_zero fun h0 => hT (blank_cons.mpr ⟨h0, hb⟩)⟩
    · simp only [Low, hb, ite_eq_right, not_false_eq_true] at hl
      exact Or.inr ⟨hb, hl⟩

/-- A run on `T` that is 2 mod 3 is 2 mod 3 again on what the head leaves. -/
theorem low_sub {T : List Nat} {m : Nat} (hT : ¬ Blank T) (hl : Low T) (hm : hd T = m + 3) : Low (m :: T.tail) := by
  rcases low_cons hT hl with ⟨h1, h2, _⟩ | ⟨h1, h2, h3, h4⟩
  · simp only [Low, h1, ite_eq_left]; omega
  · simp only [Low, h1, ite_eq_right, not_false_eq_true]
    exact ⟨by omega, h3, h4.elim (fun h => by omega) Or.inr⟩

theorem top_two {T : List Nat} {z : Prop} (hl : Low T) : Top 2 T z := by
  unfold Top; split
  · exact Or.inl (by decide)
  · exact ⟨hl, Or.inl rfl⟩

/-- The pass over an even run. -/
theorem even_step {S V : List Nat} (hr : hd S % 2 = 0)
    (hi : ∀ m, hd S.tail = m + 1 → Top (hd S + m + 3) S.tail.tail (hd V = 0)) (hb : hd S.tail = 0 → Blank S.tail.tail) :
    ∃ s', rule (.C S V) = some s' ∧ Inv s' := by
  simp only [rule, hr, ite_eq_left]
  cases h1 : hd S.tail with
  | zero =>
    have hb := hb h1
    refine ⟨_, rfl, by simp [hd], Or.inl ?_⟩
    exact top_alone (T := S.tail.tail.tail) (blank_tail hb) (show (hd S.tail.tail + 1) % 3 ≠ 0 by rw [blank_hd hb]; decide)
  | succ m => exact ⟨_, rfl, by simp [hd], Or.inl (hi m h1)⟩

/-- **From the pattern there is always a rule, and the pattern stays, unless there is a contact.** -/
theorem inv_step {s : Sk} (hi : Inv s) (hc : ¬ Contact s) : ∃ s', rule s = some s' ∧ Inv s' := by
  cases s with
  | B S V =>
    obtain ⟨h0, hi⟩ := hi
    cases hv : hd V with
    | zero =>
      refine ⟨.C S V.tail, by simp [rule, hv], ?_⟩
      rcases hi with h | ⟨_, h⟩
      · refine Or.inl ?_
        simpa only [hv] using h
      · exact Or.inr (Or.inl h)
    | succ k =>
      have hi : Top (hd S) S.tail False := by
        rcases hi with h | ⟨h, _⟩
        · simpa [hv] using h
        · omega
      obtain ⟨m, hm⟩ : ∃ m, hd S = m + 1 := ⟨hd S - 1, by omega⟩
      refine ⟨.B (2 :: m :: S.tail) (k :: V.tail), by simp [rule, hv, hm], by simp [hd], ?_⟩
      rw [hm] at hi
      have hkey : if Blank S.tail then m % 3 ≠ 2 else m % 3 = 1 ∧ Low S.tail := by
        unfold Top at hi
        split at hi
        · next hb => simp only [hb, ite_eq_left]; simp at hi; omega
        · next hb => simp only [hb, ite_eq_right, not_false_eq_true]; simp at hi; exact ⟨by omega, hi.1⟩
      cases k with
      | zero => exact Or.inr ⟨rfl, m, _, rfl, hkey⟩
      | succ k =>
        refine Or.inl (top_two ?_)
        show Low (m :: S.tail)
        unfold Low
        split at hkey
        · next hb => simp only [hb, ite_eq_left]; exact hkey
        · next hb =>
          simp only [hb, ite_eq_right, not_false_eq_true]
          refine ⟨hkey.1, hkey.2, ?_⟩
          by_cases h1 : m = 1
          · exact Or.inl h1
          · exact Or.inr fun h2 => hc ⟨by omega, by omega, h2⟩
  | C S V =>
    -- the odd passes are alike in all cases
    have odd : hd S % 2 = 1 → (Blank S.tail → hd S % 3 ≠ 0 ∨ hd V = 0) → Low S.tail → ∃ s', rule (.C S V) = some s' ∧ Inv s' := by
      intro hr ha hl
      have hr' : ¬ hd S % 2 = 0 := by omega
      by_cases hb : Blank S.tail
      · simp only [rule, hr', ite_eq_right, not_false_eq_true, blank_hd hb]
        refine ⟨_, rfl, by simp [hd], Or.inl ?_⟩
        simp only [Top, List.tail_cons, blank_tail (blank_tail hb), ite_eq_left]
        have h2 := blank_hd (blank_tail hb)
        simp only [hd, List.headD_cons] at *
        rcases ha hb with h | h
        · exact Or.inl (by omega)
        · by_cases h3 : (S.headD 0) % 3 = 0
          · exact Or.inr ⟨by omega, h⟩
          · exact Or.inl (by omega)
      · have h1 := low_cons hb hl
        have h3 : hd S.tail % 3 ≠ 2 ∧ 0 < hd S.tail := by rcases h1 with h | h <;> omega
        simp only [rule, hr', ite_eq_right, not_false_eq_true]
        obtain h4 | ⟨m, h4⟩ : hd S.tail = 1 ∨ ∃ m, hd S.tail = m + 3 := by
          by_cases h : hd S.tail = 1
          · exact Or.inl h
          · exact Or.inr ⟨hd S.tail - 3, by omega⟩
        · rw [h4]
          refine ⟨_, rfl, Or.inr (Or.inr ⟨rfl, ?_⟩)⟩
          rcases h1 with h | h
          · exact low_blank h.1
          · exact h.2.2.1
        · rw [h4]
          exact ⟨_, rfl, by simp [hd], Or.inl (top_two (low_sub hb hl h4))⟩
    rcases hi with hi | ⟨m, T, rfl, hi⟩ | ⟨hv, hl⟩
    · unfold Top at hi
      split at hi
      · next hb =>
        by_cases hr : hd S % 2 = 0
        · exact even_step hr (fun m hm => by rw [blank_hd hb] at hm; cases hm) (fun _ => blank_tail hb)
        · exact odd (by omega) (fun _ => Or.inl (by simp at hi; omega)) (low_blank hb)
      · next hb =>
        obtain ⟨hl, hh⟩ := hi
        by_cases hr : hd S % 2 = 0
        · have h1 := low_cons hb hl
          refine even_step hr (fun m hm => ?_) (fun h => by rcases h1 with h2 | h2 <;> omega)
          unfold Top
          rcases h1 with h2 | h2
          · simp only [h2.1, ite_eq_left]; exact Or.inl (by omega)
          · simp only [h2.1, ite_eq_right, not_false_eq_true]; exact ⟨h2.2.2.1, Or.inl (by omega)⟩
        · exact odd (by omega) (fun h => absurd h hb) hl
    · refine even_step (S := 2 :: m :: T) (show 2 % 2 = 0 from rfl) (fun k hk => ?_) (fun h => ?_)
      · have hk : m = k + 1 := hk
        show Top (2 + k + 3) T _
        unfold Top
        split at hi
        · next hb => simp only [hb, ite_eq_left]; exact Or.inl (by omega)
        · next hb => simp only [hb, ite_eq_right, not_false_eq_true]; exact ⟨hi.2, Or.inl (by omega)⟩
      · have h : m = 0 := h
        split at hi
        · next hb => exact hb
        · omega
    · by_cases hs : Blank S
      · refine even_step (by simp [blank_hd hs]) (fun m hm => ?_) (fun _ => blank_tail (blank_tail hs))
        rw [blank_hd (blank_tail hs)] at hm; cases hm
      · have h0 := low_cons hs hl
        have hl' : Low S.tail := by
          rcases h0 with h | h
          · exact low_blank h.1
          · exact h.2.2.1
        by_cases hr : hd S % 2 = 0
        · refine even_step hr (fun m hm => ?_) (fun h => ?_)
          · rcases h0 with h | ⟨hb, h2, _, h3⟩
            · rw [blank_hd h.1] at hm; cases hm
            · have h3 : ¬ Bad S.tail := h3.elim (fun h => by omega) id
              unfold Bad at h3
              unfold Top
              rcases low_cons hb hl' with h4 | h4
              · simp only [h4.1, ite_eq_left] at h3 ⊢
                by_cases h5 : hd S.tail % 3 = 0
                · exact Or.inr ⟨by omega, hv⟩
                · exact Or.inl (by omega)
              · simp only [h4.1, ite_eq_right, not_false_eq_true] at h3 ⊢
                exact ⟨h4.2.2.1, Or.inr ⟨by omega, hv⟩⟩
          · rcases h0 with h0 | ⟨hb, _⟩
            · exact blank_tail h0.1
            · rcases low_cons hb hl' with h4 | h4 <;> omega
        · exact odd (by omega) (fun _ => Or.inr hv) hl'

/-- **A halt needs a contact:** if the machine halts from a stage with the pattern, the rules come to a contact first. -/
theorem halt_needs_contact {s : Sk} (hi : Inv s) (hh : Halts trans s.cfg) : ∃ n s', rules n s = some s' ∧ Contact s' := by
  obtain ⟨n, hn⟩ := (halts_iff s).mp hh
  clear hh
  induction n generalizing s with
  | zero => cases hn
  | succ n ih =>
    by_cases hc : Contact s
    · exact ⟨0, s, rfl, hc⟩
    · obtain ⟨s', h1, h2⟩ := inv_step hi hc
      obtain ⟨k, t, h3, h4⟩ := ih h2 (by simpa [rules, h1] using hn)
      exact ⟨k + 1, t, by simp [rules, h1, h3], h4⟩

/-! ## The two holdouts

Both runs lose the pattern for a while after early contacts.  After ten million moves they have it, checked on the lists in runs. -/

/-- A list on which a longer run may stand. -/
def okR : List (Nat × Nat) → Bool
  | [] => true
  | [(t, 1)] => t % 6 ≠ 3
  | (t, _ + 1) :: _ => t % 6 = 1
  | _ => false

def lowR : List (Nat × Nat) → Bool
  | [] => true
  | (_, 0) :: _ => false
  | (1, _ + 1) :: S => lowR S
  | (x, 1) :: S => (S.isEmpty && x % 3 ≠ 2) || (x % 3 = 1 && lowR S && okR S)
  | _ => false

/-- The second list starts with a 0. -/
def zeroR : List (Nat × Bool × Nat) → Bool
  | [] => true
  | (k, z, _ + 1) :: _ => z || k = 0
  | _ => false

def invR (y : Two) : Bool :=
  let h := (popS y.1).1
  let T := (popS y.1).2
  0 < h && ((T.isEmpty && (h % 3 ≠ 0 || (h % 2 = 0 && zeroR y.2))) || (lowR T && (h % 3 = 2 || (h % 6 = 1 && zeroR y.2))))

theorem okR_sound {S : List (Nat × Nat)} (h : okR S = true) : ¬ Bad (exS S) := by
  unfold okR at h
  split at h
  · exact not_bad_blank blank_nil
  · next t => simpa [Bad, exS, rp, hd, blank_nil] using h
  · next t n S _ =>
    have h : t % 6 = 1 := by simpa using h
    unfold Bad
    rw [show hd (exS ((t, n + 1) :: S)) = t from rfl]
    split <;> omega
  · cases h

theorem low_push {u : Nat} {T : List Nat} (hu : u % 3 = 1) (hl : Low T) (h : u = 1 ∨ ¬ Bad T) : Low (u :: T) := by
  unfold Low
  split
  · omega
  · exact ⟨hu, hl, h⟩

theorem lowR_sound {S : List (Nat × Nat)} (h : lowR S = true) : Low (exS S) := by
  induction S with
  | nil => trivial
  | cons p S ih =>
    unfold lowR at h
    split at h
    · trivial
    · cases h
    · next n S' he =>
      cases he
      have hl := ih h
      show Low (rp (n + 1) [1] (exS S))
      clear h ih
      induction n with
      | zero => exact low_push rfl hl (Or.inl rfl)
      | succ n ihn => exact low_push rfl ihn (Or.inl rfl)
    · next x S' _ he =>
      cases he
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at h
      rcases h with ⟨rfl, h⟩ | ⟨⟨h1, h2⟩, h3⟩
      · simpa [Low, exS, rp, blank_nil] using h
      · exact low_push h1 (ih h2) (Or.inr (okR_sound h3))
    · cases h

theorem zeroR_sound {V : List (Nat × Bool × Nat)} (h : zeroR V = true) : hd (exV V) = 0 := by
  unfold zeroR at h
  split at h
  · rfl
  · next k z n V =>
    cases z with
    | true => rfl
    | false => simpa [exV, rp, un, hd] using h
  · cases h

theorem invR_sound {y : Two} (h : invR y = true) : Inv y.sk := by
  simp only [invR, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at h
  obtain ⟨h0, h⟩ := h
  have e1 := popS_hd y.1
  have e2 := popS_tl y.1
  refine ⟨by rw [e1]; exact h0, Or.inl ?_⟩
  rw [e1, e2]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1]
    simp only [Top, exS, blank_nil, ite_eq_left]
    exact h2.imp id fun h => ⟨h.1, zeroR_sound h.2⟩
  · unfold Top
    split
    · exact Or.inl (by omega)
    · exact ⟨lowR_sound h1, h2.imp id fun h => ⟨h.1, zeroR_sound h.2⟩⟩

/-- `f` moves: the sum of the lower bounds and the lists at the end. -/
def go : Nat → Nat → Two → Option (Nat × Two)
  | 0, n, x => some (n, x)
  | f + 1, n, x => match move x with
    | some (k, y) => go f (n + k) y
    | none => none

theorem go_reach {f n N : Nat} {x y : Two} (h : go f n x = some (N, y)) : Reach (N - n) x.sk y.sk ∧ n ≤ N := by
  induction f generalizing n x with
  | zero => cases h; exact ⟨by simpa using Reach.refl _, Nat.le_refl _⟩
  | succ f ih =>
    simp only [go] at h
    split at h
    · next k z hk =>
      obtain ⟨h1, h2⟩ := ih h
      exact ⟨((move_sound hk).trans h1).le (by omega), by omega⟩
    · cases h

/-- After `f` moves from the first list `s` more than `2^e` steps are made and the pattern holds. -/
def calm (s f e : Nat) : Bool :=
  match go f 0 ([(s, 1)], []) with
  | some (N, y) => e ≤ Nat.log2 N && 0 < N && invR y
  | none => false

theorem go_moves (f n : Nat) (x : Two) : moves f n x = (go f n x).map Prod.fst := by
  induction f generalizing n x with
  | zero => rfl
  | succ f ih =>
    simp only [moves, go]
    cases move x with
    | none => rfl
    | some y => exact ih _ _

theorem calm_far {s f e : Nat} (h : calm s f e = true) : far s f e = true := by
  unfold calm at h
  unfold far
  rw [go_moves]
  split at h
  · next N y hN => rw [hN]; simp only [Bool.and_eq_true] at h; simpa using h.1
  · cases h

/-- **If the machine halts from the first list `s`, a contact comes after more than `2^e` steps.** -/
theorem late_contact {s f e : Nat} (h : calm s f e = true) (hh : Halts trans (Sk.cfg (.B [s] []))) :
    ∃ t c, 2 ^ e ≤ t ∧ steps t (Sk.cfg (.B [s] [])) = some (Sk.cfg c) ∧ Contact c := by
  unfold calm at h
  split at h
  · next N y hN =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨⟨t, h4, h5⟩, _⟩ := go_reach hN
    have h6 : 2 ^ e ≤ N := (Nat.le_log2 (by omega)).mp h1
    obtain ⟨n, c, h7, h8⟩ := halt_needs_contact (invR_sound h3) ((halts_iff_of_steps' trans h5).mp hh)
    have key : ∀ n (a : Sk), rules n a = some c → ∃ u, steps u a.cfg = some c.cfg := by
      intro n
      induction n with
      | zero => intro a ha; cases ha; exact ⟨0, rfl⟩
      | succ n ih =>
        intro a ha
        cases hr : rule a with
        | none => simp [rules, hr] at ha
        | some b =>
          obtain ⟨u, hu⟩ := ih b (by simpa [rules, hr] using ha)
          obtain ⟨v, _, hv⟩ := Reach.rule hr
          exact ⟨v + u, steps_seq trans hv hu⟩
    obtain ⟨u, hu⟩ := key n _ h7
    exact ⟨t + u, c, by omega, steps_seq trans h5 hu, h8⟩
  · cases h

/-- The same from blank tape, for `1RB1RE_0LC0LF_0LA0LD_1LE1LC_1RA0LB_---0RE`. -/
theorem blank_contact {f e : Nat} (h : calm 1 f e = true) (hh : HaltsFromBlank) :
    ∃ t c, 2 ^ e ≤ t ∧ steps t init = some (Sk.cfg c) ∧ Contact c := by
  have h1 : steps 1 init = some (Sk.cfg (.B [1] [])) := by
    show some _ = some (Cfg.mk _ _ _)
    rw [show lt [1] = cons true (cons false blank) from rfl, cons_false_blank]; rfl
  obtain ⟨t, c, h2, h3, h4⟩ := late_contact h ((halts_iff_of_steps' trans h1).mp hh)
  exact ⟨1 + t, c, by omega, steps_seq trans h1 h3, h4⟩

/-- For `1RB0LC_1RC1RA_0LD0LF_0LB0LE_1LA1LD_---0RA`; `ren` only gives its states our names. -/
theorem sister_contact {f e : Nat} (h : calm 2 f e = true) (hh : TM.Halts sis (blankCfg .A)) :
    ∃ t c, 2 ^ e ≤ t ∧ (TM.steps sis t (blankCfg .A)).map ren = some (Sk.cfg c) ∧ Contact c := by
  have h1 : steps 2 (ren (blankCfg .A)) = some (Sk.cfg (.B [2] [])) := by
    show some _ = some (Cfg.mk _ _ _)
    rw [show lt [2] = cons true (cons true (cons false blank)) from rfl, cons_false_blank]; rfl
  obtain ⟨t, c, h2, h3, h4⟩ := late_contact h ((halts_iff_of_steps' trans h1).mp ((ren_halts _).mp hh))
  exact ⟨2 + t, c, by omega, (ren_steps _ _).symm.trans (steps_seq trans h1 h3), h4⟩

/-! ## By the kernel alone -/

set_option maxRecDepth 100000 in
theorem blank_contact_kernel (hh : HaltsFromBlank) : ∃ t c, 2 ^ 68 ≤ t ∧ steps t init = some (Sk.cfg c) ∧ Contact c :=
  blank_contact (f := 10000) (by decide +kernel) hh

set_option maxRecDepth 100000 in
theorem sister_contact_kernel (hh : TM.Halts sis (blankCfg .A)) :
    ∃ t c, 2 ^ 68 ≤ t ∧ (TM.steps sis t (blankCfg .A)).map ren = some (Sk.cfg c) ∧ Contact c :=
  sister_contact (f := 10000) (by decide +kernel) hh

#print axioms halt_needs_contact
#print axioms blank_contact_kernel
#print axioms sister_contact_kernel

end H40254
