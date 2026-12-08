import Walk

/-!
# 1RB---_0LC0RB_1RA1LD_1LE1LF_1LB0LF_0RC0LA: the doubler pattern after an epoch (the conversion automaton)

During an epoch the widget left by the `110` visit walks over the old counter `X` (after the first 2047 visits) and
re-cuts it on the new grid. Which tokens of the new counter are doublers does not depend on how the carries arrive:
it is computed by a carry automaton on `X` alone. Run `m := 0` over `X`:

- a doubler sets `m := 2m + 1`;
- a digit with bit `b` is *effective* `(b + m) mod 2` and sets `m := (b + m) / 2`.

The new counter has a digit at index `j` exactly where `X[j]` is a digit with effective bit 1, a doubler everywhere
else, and only digits after the end of `X` (`patL`, theorem `walk_pattern`).

Why: the widget consumes the old tokens one by one, in S mode (state `001`, it emits a digit) or in U mode (a `110`
visit sweeping, it emits a doubler); the mode for token `j + 1` is S exactly when token `j` was an effective-1 digit.
The only writes into the part of `X` not yet consumed are single carries right after each doubler (`001 D S` and
`U(D S)` both visit `S` once), so when the widget reaches token `j` the rest of the tape is `inc m (X.drop j)`, with
`m` the automaton's value there.
-/

namespace H128426

open TM

/-- The bit of a digit (doublers: 0). -/
def Tok.bit : Tok → Nat
  | .i => 1
  | _ => 0

/-- The automaton's step. -/
def mstep (m : Nat) : Tok → Nat
  | .D => 2 * m + 1
  | .o => m / 2
  | .i => (m + 1) / 2

/-- Is the new token at this index a doubler? (`o` with `m` even and `i` with `m` odd have effective bit 0.) -/
def effD (m : Nat) : Tok → Bool
  | .D => true
  | .o => m % 2 == 0
  | .i => m % 2 == 1

/-- The doubler pattern of the new counter over the indices of `X` (`true` = doubler). -/
def patL : Nat → List Tok → List Bool
  | _, [] => []
  | m, t :: w => effD m t :: patL (mstep m t) w

/-! ## `inc` facts -/

theorem inc_zero : ∀ w : List Tok, inc 0 w = w
  | [] => by simp [inc, incNil]
  | .D :: w => by simp [inc, inc_zero w]
  | .o :: w => by simp [inc, inc_zero w]
  | .i :: w => by simp [inc, inc_zero w]

theorem inc_incNil : ∀ (b a : Nat), inc a (incNil b) = incNil (a + b)
  | 0, a => by simp [incNil, inc]
  | b + 1, a => by
    rw [incNil]
    have ih := inc_incNil (b / 2)
    rw [show a + (b + 1) = (a + b) + 1 by omega, incNil]
    by_cases hb : b % 2 = 1
    · simp only [hb, ite_true, inc]
      rw [ih]
      have e : (a + 1) / 2 + b / 2 = (a + b) / 2 := by omega
      rw [e]
      by_cases ha : a % 2 = 1
      · have : (a + b) % 2 = 0 := by omega
        simp [ha, this]
      · have : (a + b) % 2 = 1 := by omega
        simp [ha, this]
    · simp only [hb, ite_false, inc]
      rw [ih]
      have e : a / 2 + b / 2 = (a + b) / 2 := by omega
      rw [e]
      by_cases ha : a % 2 = 1
      · have : (a + b) % 2 = 1 := by omega
        simp [ha, this]
      · have : (a + b) % 2 = 0 := by omega
        simp [ha, this]
decreasing_by omega

/-- Visits add up. -/
theorem inc_inc : ∀ (w : List Tok) (a b : Nat), inc a (inc b w) = inc (a + b) w
  | [], a, b => by simp [inc, inc_incNil]
  | .D :: w, a, b => by simp [inc, inc_inc w]; congr 1; omega
  | .o :: w, a, b => by
    have ih := inc_inc w
    by_cases hb : b % 2 = 1 <;> by_cases ha : a % 2 = 1
    · have e1 : inc b (.o :: w) = .i :: inc (b / 2) w := by simp [inc, hb]
      have e2 : inc (a + b) (.o :: w) = .o :: inc ((a + b) / 2) w := by
        simp [inc, show (a + b) % 2 = 0 by omega]
      rw [e1, e2]; simp only [inc, ha, ite_true, ih]; congr 2; omega
    · have e1 : inc b (.o :: w) = .i :: inc (b / 2) w := by simp [inc, hb]
      have e2 : inc (a + b) (.o :: w) = .i :: inc ((a + b) / 2) w := by
        simp [inc, show (a + b) % 2 = 1 by omega]
      rw [e1, e2]; simp only [inc, ha, ite_false, ih]; congr 2; omega
    · have e1 : inc b (.o :: w) = .o :: inc (b / 2) w := by simp [inc, hb]
      have e2 : inc (a + b) (.o :: w) = .i :: inc ((a + b) / 2) w := by
        simp [inc, show (a + b) % 2 = 1 by omega]
      rw [e1, e2]; simp only [inc, ha, ite_true, ih]; congr 2; omega
    · have e1 : inc b (.o :: w) = .o :: inc (b / 2) w := by simp [inc, hb]
      have e2 : inc (a + b) (.o :: w) = .o :: inc ((a + b) / 2) w := by
        simp [inc, show (a + b) % 2 = 0 by omega]
      rw [e1, e2]; simp only [inc, ha, ite_false, ih]; congr 2; omega
  | .i :: w, a, b => by
    have ih := inc_inc w
    by_cases hb : b % 2 = 1 <;> by_cases ha : a % 2 = 1
    · have e1 : inc b (.i :: w) = .o :: inc ((b + 1) / 2) w := by simp [inc, hb]
      have e2 : inc (a + b) (.i :: w) = .i :: inc ((a + b + 1) / 2) w := by
        simp [inc, show (a + b) % 2 = 0 by omega]
      rw [e1, e2]; simp only [inc, ha, ite_true, ih]; congr 2; omega
    · have e1 : inc b (.i :: w) = .o :: inc ((b + 1) / 2) w := by simp [inc, hb]
      have e2 : inc (a + b) (.i :: w) = .o :: inc ((a + b + 1) / 2) w := by
        simp [inc, show (a + b) % 2 = 1 by omega]
      rw [e1, e2]; simp only [inc, ha, ite_false, ih]; congr 2; omega
    · have e1 : inc b (.i :: w) = .i :: inc ((b + 1) / 2) w := by simp [inc, hb]
      have e2 : inc (a + b) (.i :: w) = .o :: inc ((a + b + 1) / 2) w := by
        simp [inc, show (a + b) % 2 = 1 by omega]
      rw [e1, e2]; simp only [inc, ha, ite_true, ih]; congr 2; omega
    · have e1 : inc b (.i :: w) = .i :: inc ((b + 1) / 2) w := by simp [inc, hb]
      have e2 : inc (a + b) (.i :: w) = .i :: inc ((a + b + 1) / 2) w := by
        simp [inc, show (a + b) % 2 = 0 by omega]
      rw [e1, e2]; simp only [inc, ha, ite_false, ih]; congr 2; omega

theorem incNil_isD : ∀ n, (incNil n).map Tok.isD = List.replicate (incNil n).length false
  | 0 => by simp [incNil]
  | n + 1 => by
    rw [incNil]
    have ih := incNil_isD (n / 2)
    split <;> simp [Tok.isD, ih, List.replicate_succ]
decreasing_by omega

/-- Visits of a pure counter only append digits to its doubler pattern. -/
theorem inc_isD : ∀ (w : List Tok) (n : Nat), ∃ k, (inc n w).map Tok.isD = w.map Tok.isD ++ List.replicate k false
  | [], n => ⟨(incNil n).length, by simp [inc, incNil_isD]⟩
  | .D :: w, n => by
    obtain ⟨k, hk⟩ := inc_isD w (2 * n)
    exact ⟨k, by simp [inc, hk, Tok.isD]⟩
  | .o :: w, n => by
    obtain ⟨k, hk⟩ := inc_isD w (n / 2)
    exact ⟨k, by simp only [inc, List.map_cons, hk]; split <;> simp [Tok.isD]⟩
  | .i :: w, n => by
    obtain ⟨k, hk⟩ := inc_isD w ((n + 1) / 2)
    exact ⟨k, by simp only [inc, List.map_cons, hk]; split <;> simp [Tok.isD]⟩

/-- `vis` on a pure counter is `inc`. -/
theorem vis_pure : ∀ (fuel m : Nat) (E : List Tok) (t : Tp), vis fuel m ⟨E, none⟩ = some t → t = ⟨inc m E, none⟩
  | 0, _, _, _, h => by simp [vis] at h
  | fuel + 1, 0, E, t, h => by simp only [vis, Option.some.injEq] at h; subst h; simp [inc_zero]
  | fuel + 1, m + 1, [], t, h => by simp only [vis, Option.some.injEq] at h; subst h; simp [inc]
  | fuel + 1, m + 1, .D :: E, t, h => by
    simp only [vis, Option.map_eq_some_iff] at h
    obtain ⟨x, h1, rfl⟩ := h
    rw [vis_pure fuel _ E x h1]; simp [emit, inc]
  | fuel + 1, m + 1, .o :: E, t, h => by
    simp only [vis, Option.map_eq_some_iff] at h
    obtain ⟨x, h1, rfl⟩ := h
    rw [vis_pure fuel _ E x h1]; simp [emit, inc]
  | fuel + 1, m + 1, .i :: E, t, h => by
    simp only [vis, Option.map_eq_some_iff] at h
    obtain ⟨x, h1, rfl⟩ := h
    rw [vis_pure fuel _ E x h1]; simp only [emit, inc]
    rw [show (m + 1 + 1) / 2 = (m + 2) / 2 by omega]; rfl

/-- The automaton's value after a word. -/
def mrun : Nat → List Tok → Nat
  | m, [] => m
  | m, t :: w => mrun (mstep m t) w

/-- The full pattern: over `w`, then over the digits that the carries left pending at the end write there (with
`m = 0` from then on, `o` becomes a doubler and `i` stays a digit). -/
def patE (m : Nat) (w : List Tok) : List Bool := patL m w ++ (incNil (mrun m w)).map (fun t => t == .o)

theorem patE_cons (m : Nat) (t : Tok) (w : List Tok) : patE m (t :: w) = effD m t :: patE (mstep m t) w := by
  simp [patE, patL, mrun]

theorem incNil_digits : ∀ n, ∀ t ∈ incNil n, t ≠ .D
  | 0 => by simp [incNil]
  | n + 1 => by
    rw [incNil]
    intro t ht
    simp only [List.mem_cons] at ht
    rcases ht with rfl | ht
    · split <;> simp
    · exact incNil_digits (n / 2) t ht
decreasing_by omega

theorem patL_digits0 : ∀ w : List Tok, (∀ t ∈ w, t ≠ .D) → patL 0 w = w.map (fun t => t == .o) ∧ mrun 0 w = 0
  | [], _ => by simp [patL, mrun]
  | t :: w, h => by
    have ih := patL_digits0 w (fun x hx => h x (List.mem_cons_of_mem _ hx))
    cases t with
    | D => exact absurd rfl (h .D (List.mem_cons_self))
    | o => simp [patL, mrun, mstep, effD, ih]
    | i => simp [patL, mrun, mstep, effD, ih]

theorem patE_nil (m : Nat) : patE m [] = patE 0 (incNil m) := by
  have := patL_digits0 (incNil m) (incNil_digits m)
  simp [patE, patL, mrun, this.1, this.2, incNil]

/-! ## The invariant of the walk

`pat` is the target pattern, read from index `p` (the index of the first token of `t.E`). With a widget `g` before
`R`: `R = inc m Rest`, `b` is the pattern bit of the index the widget will emit next, and the tokens emitted so far,
then `b`, then `patE m Rest`, are `pat` from `p` on. S states (`000`, `011`, `001`) emit a digit next, `110` emits a
doubler. Without a widget: the doubler pattern is `pat` from `p` on, then digits. -/

def gOK : Bool → Wg → Prop
  | false, .w000 => True
  | false, .w011 => True
  | false, .w001 => True
  | true, .w110 => True
  | _, _ => False

def Good (pat : List Bool) (p : Nat) : Tp → Prop
  | ⟨E, none⟩ => ∃ k, E.map Tok.isD = pat.drop p ++ List.replicate k false
  | ⟨E, some (g, R)⟩ => ∃ m Rest b, R = inc m Rest ∧ gOK b g ∧ E.map Tok.isD ++ b :: patE m Rest = pat.drop p

/-- What a `110` sweep at index `p` needs. -/
def UInv (pat : List Bool) (p : Nat) (R : List Tok) : Prop :=
  ∃ m Rest, R = inc m Rest ∧ true :: patE m Rest = pat.drop p

/-- The pattern bit at index `p` is `a` (or the pattern has ended and `a` is a digit). -/
def PB (pat : List Bool) (p : Nat) (a : Bool) : Prop :=
  pat.drop p = a :: pat.drop (p + 1) ∨ (pat.drop p = [] ∧ a = false)

theorem drop_succ_of {l : List Bool} {p : Nat} {a : Bool} {r : List Bool} (h : l.drop p = a :: r) :
    l.drop (p + 1) = r := by
  rw [← List.drop_drop, h]; rfl

theorem pb_of {l : List Bool} {p : Nat} {a : Bool} {r : List Bool} (h : l.drop p = a :: r) : PB l p a :=
  Or.inl (by rw [drop_succ_of h, h])

theorem good_tail {pat : List Bool} {p : Nat} {t : Tok} {E : List Tok} {w : Option (Wg × List Tok)}
    (h : Good pat p ⟨t :: E, w⟩) : Good pat (p + 1) ⟨E, w⟩ ∧ PB pat p t.isD := by
  rcases w with _ | ⟨g, R⟩
  · obtain ⟨k, hk⟩ := h
    simp only [List.map_cons] at hk
    rcases hd : pat.drop p with _ | ⟨a, r⟩
    · rw [hd] at hk
      have h1 : pat.drop (p + 1) = [] := by rw [← List.drop_drop, hd]; rfl
      cases k with
      | zero => simp at hk
      | succ k =>
        simp only [List.nil_append, List.replicate_succ, List.cons.injEq] at hk
        exact ⟨⟨k, by rw [h1, hk.2]; simp⟩, Or.inr ⟨hd, hk.1⟩⟩
    · rw [hd] at hk
      simp only [List.cons_append, List.cons.injEq] at hk
      refine ⟨⟨k, by rw [drop_succ_of hd, hk.2]⟩, ?_⟩
      rw [hk.1]; exact pb_of hd
  · obtain ⟨m, Rest, b, h1, h2, h3⟩ := h
    simp only [List.map_cons, List.cons_append] at h3
    exact ⟨⟨m, Rest, b, h1, h2, (drop_succ_of h3.symm).symm⟩, pb_of h3.symm⟩

theorem good_emit {pat : List Bool} {p : Nat} {a : Bool} {t : Tok} {x : Tp}
    (hpb : PB pat p a) (ht : t.isD = a) (hx : Good pat (p + 1) x) : Good pat p (emit [t] x) := by
  obtain ⟨E, w⟩ := x
  rcases w with _ | ⟨g, R⟩
  · obtain ⟨k, hk⟩ := hx
    rcases hpb with hpb | ⟨hpb, ha⟩
    · exact ⟨k, by simp [hk, hpb, ht]⟩
    · have h1 : pat.drop (p + 1) = [] := by rw [← List.drop_drop, hpb]; rfl
      rw [h1] at hk
      exact ⟨k + 1, by simp [hk, hpb, ht, ha, List.replicate_succ]⟩
  · obtain ⟨m, Rest, b, h1, h2, h3⟩ := hx
    refine ⟨m, Rest, b, h1, h2, ?_⟩
    rcases hpb with hpb | ⟨hpb, ha⟩
    · simp [hpb, ht, h3]
    · have h1 : pat.drop (p + 1) = [] := by rw [← List.drop_drop, hpb]; rfl
      rw [h1] at h3; simp at h3

/-- Normal form: if `Rest` is empty, the pending carries are moved into `Rest`. -/
theorem norm_rest (m : Nat) (Rest : List Tok) : ∃ m' Rest', inc m Rest = inc m' Rest' ∧
    patE m Rest = patE m' Rest' ∧ (Rest' = [] → m' = 0) := by
  rcases Rest with _ | ⟨t, w⟩
  · refine ⟨0, incNil m, ?_, patE_nil m, fun h => ?_⟩
    · simp [inc, inc_zero]
    · cases m with
      | zero => rfl
      | succ n => simp [incNil] at h
  · exact ⟨m, t :: w, rfl, rfl, fun h => by simp at h⟩

/-- The head of `inc m (t :: w)`. -/
theorem inc_cons_D (m : Nat) (w : List Tok) : inc m (.D :: w) = .D :: inc (2 * m) w := rfl

theorem inc_cons_dig (m : Nat) (t : Tok) (w : List Tok) (ht : t ≠ .D) :
    inc m (t :: w) = (if effD m t then Tok.o else Tok.i) :: inc (mstep m t) w := by
  cases t with
  | D => exact absurd rfl ht
  | o =>
    simp only [inc, effD, mstep]
    by_cases h : m % 2 = 1 <;> simp [h]
  | i =>
    simp only [inc, effD, mstep]
    by_cases h : m % 2 = 1 <;> simp [h]

theorem good_walk (pat : List Bool) : ∀ fuel : Nat,
    (∀ m p t t', Good pat p t → vis fuel m t = some t' → Good pat p t') ∧
    (∀ p g R t', Good pat p ⟨[], some (g, R)⟩ → wstep fuel g R = some t' → Good pat p t') ∧
    (∀ p R t', UInv pat p R → uvis fuel R = some t' → Good pat p t')
  | 0 => ⟨fun _ _ _ _ _ h => by simp [vis] at h, fun _ _ _ _ _ h => by simp [wstep] at h,
      fun _ _ _ _ h => by simp [uvis] at h⟩
  | fuel + 1 => by
    obtain ⟨ihv, ihs, ihu⟩ := good_walk pat fuel
    refine ⟨?_, ?_, ?_⟩
    · intro m p t t' hg h
      obtain ⟨E, w⟩ := t
      cases m with
      | zero => simp only [vis, Option.some.injEq] at h; subst h; exact hg
      | succ m =>
        rcases E with _ | ⟨tk, E⟩
        · rcases w with _ | ⟨g, R⟩
          · simp only [vis, Option.some.injEq] at h; subst h
            obtain ⟨k, hk⟩ := hg
            simp only [List.map_nil] at hk
            have h0 : pat.drop p = [] := by
              cases hd : pat.drop p with
              | nil => rfl
              | cons a r => rw [hd] at hk; simp at hk
            refine ⟨(incNil (m + 1)).length, ?_⟩
            rw [incNil_isD, h0]; simp
          · simp only [vis, Option.bind_eq_some_iff] at h
            obtain ⟨x, h1, h2⟩ := h
            exact ihv _ _ _ _ (ihs _ _ _ _ hg h1) h2
        · obtain ⟨hg', hpb⟩ := good_tail hg
          cases tk with
          | D =>
            simp only [vis, Option.map_eq_some_iff] at h
            obtain ⟨x, h1, rfl⟩ := h
            exact good_emit hpb rfl (ihv _ _ _ _ hg' h1)
          | o =>
            simp only [vis, Option.map_eq_some_iff] at h
            obtain ⟨x, h1, rfl⟩ := h
            exact good_emit hpb (by split <;> rfl) (ihv _ _ _ _ hg' h1)
          | i =>
            simp only [vis, Option.map_eq_some_iff] at h
            obtain ⟨x, h1, rfl⟩ := h
            exact good_emit hpb (by split <;> rfl) (ihv _ _ _ _ hg' h1)
    · intro p g R t' hg h
      obtain ⟨m0, Rest0, b, hR, hgk, he⟩ := hg
      simp only [List.map_nil, List.nil_append] at he
      obtain ⟨m, Rest, hR', hP', hz⟩ := norm_rest m0 Rest0
      rw [hR'] at hR; rw [hP'] at he
      cases g with
      | w010 => cases b <;> exact absurd hgk id
      | w000 =>
        simp only [wstep, Option.some.injEq] at h; subst h
        refine ⟨m, Rest, b, hR, ?_, by simpa using he⟩
        cases b <;> simp_all [gOK]
      | w011 =>
        simp only [wstep, Option.some.injEq] at h; subst h
        refine ⟨m, Rest, b, hR, ?_, by simpa using he⟩
        cases b <;> simp_all [gOK]
      | w110 =>
        simp only [wstep] at h
        have hb : b = true := by cases b <;> simp_all [gOK]
        subst hb
        exact ihu _ _ _ ⟨m, Rest, hR, he⟩ h
      | w001 =>
        have hb : b = false := by cases b <;> simp_all [gOK]
        subst hb
        rcases Rest with _ | ⟨tk, Rest⟩
        · have := hz rfl; subst this
          simp only [inc, incNil] at hR; subst hR
          simp only [wstep, Option.some.injEq] at h; subst h
          refine ⟨1, ?_⟩; rw [← he]; simp [patE, patL, mrun, incNil, Tok.isD]
        · rw [patE_cons] at he
          by_cases hD : tk = .D
          · subst hD
            rw [inc_cons_D] at hR; subst hR
            simp only [wstep] at h
            split at h
            · rename_i E' e
              simp only [Option.some.injEq] at h; subst h
              have := vis_pure _ _ _ _ e
              simp only [Tp.mk.injEq, and_true] at this
              refine ⟨2 * m + 1, Rest, true, ?_, trivial, ?_⟩
              · rw [this, inc_inc]; congr 1; omega
              · rw [← he]; simp [Tok.isD, effD, mstep]
            · cases h
          · rw [inc_cons_dig m tk Rest hD] at hR
            cases he' : effD m tk
            · rw [he'] at hR; simp only [Bool.false_eq_true, ite_false] at hR; subst hR
              simp only [wstep, Option.some.injEq] at h; subst h
              refine ⟨mstep m tk, Rest, false, rfl, trivial, ?_⟩
              rw [← he, he']; simp [Tok.isD]
            · rw [he'] at hR; simp only [ite_true] at hR; subst hR
              simp only [wstep, Option.map_eq_some_iff] at h
              obtain ⟨x, h1, rfl⟩ := h
              refine good_emit (pb_of he.symm) rfl (ihu (p + 1) _ x ⟨mstep m tk, Rest, rfl, ?_⟩ h1)
              have := drop_succ_of he.symm
              rw [this, he']
    · intro p R t' hu h
      obtain ⟨m0, Rest0, hR, he⟩ := hu
      obtain ⟨m, Rest, hR', hP', hz⟩ := norm_rest m0 Rest0
      rw [hR'] at hR; rw [hP'] at he
      rcases Rest with _ | ⟨tk, Rest⟩
      · have := hz rfl; subst this
        simp only [inc, incNil] at hR; subst hR
        simp only [uvis, Option.some.injEq] at h; subst h
        refine ⟨1, ?_⟩; rw [← he]; simp [patE, patL, mrun, incNil, Tok.isD]
      · rw [patE_cons] at he
        by_cases hD : tk = .D
        · subst hD
          rw [inc_cons_D] at hR; subst hR
          simp only [uvis] at h
          split at h
          · rename_i E' e
            have := vis_pure _ _ _ _ e
            simp only [Tp.mk.injEq, and_true] at this
            simp only [Option.map_eq_some_iff] at h
            obtain ⟨x, h1, rfl⟩ := h
            refine good_emit (pb_of he.symm) rfl (ihu (p + 1) E' x ⟨2 * m + 1, Rest, ?_, ?_⟩ h1)
            · rw [this, inc_inc]; congr 1; omega
            · rw [drop_succ_of he.symm]; simp [effD, mstep]
          · cases h
        · rw [inc_cons_dig m tk Rest hD] at hR
          cases he' : effD m tk
          · rw [he'] at hR; simp only [Bool.false_eq_true, ite_false] at hR; subst hR
            simp only [uvis, Option.some.injEq] at h; subst h
            refine ⟨mstep m tk, Rest, false, rfl, trivial, ?_⟩
            rw [← he, he']; simp [Tok.isD]
          · rw [he'] at hR; simp only [ite_true] at hR; subst hR
            simp only [uvis] at h
            split at h
            · rename_i x e
              simp only [Option.map_eq_some_iff] at h
              obtain ⟨y, h1, rfl⟩ := h
              have hx := ihu (p + 1) _ x ⟨mstep m tk, Rest, rfl, by rw [drop_succ_of he.symm, he']⟩ e
              exact good_emit (pb_of he.symm) rfl (ihv _ _ _ _ hx h1)
            · cases h

/-- **The conversion lemma.** If the counter after the first 2047 visits is `X = i :: Xs`, then whenever the walk of
the widget `011` over `Xs` (the epoch's last part) ends with a pure counter `E`, the doubler pattern of `E` is
`patE 0 X` followed by digits. -/
theorem walk_pattern (Xs : List Tok) (fuel K : Nat) (E : List Tok)
    (h : vis fuel K ⟨[], some (.w011, Xs)⟩ = some ⟨E, none⟩) :
    ∃ k, E.map Tok.isD = patE 0 (.i :: Xs) ++ List.replicate k false := by
  have h0 : Good (patE 0 (.i :: Xs)) 0 ⟨[], some (.w011, Xs)⟩ :=
    ⟨0, Xs, false, (inc_zero Xs).symm, trivial, by simp [patE_cons, effD, mstep]⟩
  obtain ⟨k, hk⟩ := (good_walk _ fuel).1 _ _ _ _ h0 h
  exact ⟨k, by simpa using hk⟩

end H128426

namespace H128426

open TM

/-- The epoch in token terms: if the first 2047 visits leave `i :: Xs` and the widget walk over `Xs` ends pure, the
epoch takes `W` to that pure counter, whose doubler pattern is `patE 0 (i :: Xs)` followed by digits. -/
theorem epoch_pattern (W Xs E : List Tok) (fuel : Nat) (h1 : inc 2047 W = .i :: Xs)
    (h2 : vis fuel 253952 ⟨[], some (.w011, Xs)⟩ = some ⟨E, none⟩) :
    Epoch (app (enc W) blank) (app (enc E) blank) ∧
      ∃ k, E.map Tok.isD = patE 0 (inc 2047 W) ++ List.replicate k false := by
  refine ⟨epoch_of_parts (inc_sound W 2047) ?_ ((walk_sound fuel).1 _ _ _ h2), ?_⟩
  · rw [h1, app_enc_cons]
    simpa [Tp.tape, Wg.bits, Tok.bits, wD, wi, app_app, enc] using ui (app (enc Xs) blank)
  · rw [h1]; exact walk_pattern Xs fuel 253952 E h2

end H128426
