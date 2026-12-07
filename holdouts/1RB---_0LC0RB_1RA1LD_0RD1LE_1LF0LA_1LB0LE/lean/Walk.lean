import Widget

/-!
# 1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE: the widget walk at token level

A tape `Tp`: a pure token word `E` (new grid), then possibly a widget `g` and an old-grid pure word `R`, then blank.
`vis fuel m t` computes `m` visits at the head of `t`: through `E` like a pure counter, and at the widget by the
widget rules (`wstep` for one visit at the widget, `uvis` for a visit of `110 R`). `walk_sound` proves all three
against the machine.
-/

namespace H130321

open TM

inductive Wg where
  | w010 | w000 | w011 | w001 | w110
  deriving DecidableEq, Repr

def Wg.bits : Wg → List Bool
  | .w010 => [false, true, false]
  | .w000 => [false, false, false]
  | .w011 => [false, true, true]
  | .w001 => [false, false, true]
  | .w110 => [true, true, false]

structure Tp where
  E : List Tok
  w : Option (Wg × List Tok)
  deriving DecidableEq, Repr

def Tp.tape : Tp → Tape
  | ⟨E, none⟩ => app (enc E) blank
  | ⟨E, some (g, R)⟩ => app (enc E) (app g.bits (app (enc R) blank))

def emit (ts : List Tok) (t : Tp) : Tp := ⟨ts ++ t.E, t.w⟩

mutual
def vis : Nat → Nat → Tp → Option Tp
  | 0, _, _ => none
  | _ + 1, 0, t => some t
  | _ + 1, m + 1, ⟨[], none⟩ => some ⟨incNil (m + 1), none⟩
  | fuel + 1, m + 1, ⟨.D :: E, w⟩ => (vis fuel (2 * (m + 1)) ⟨E, w⟩).map (emit [.D])
  | fuel + 1, m + 1, ⟨.o :: E, w⟩ =>
    (vis fuel ((m + 1) / 2) ⟨E, w⟩).map (emit [if (m + 1) % 2 = 1 then .i else .o])
  | fuel + 1, m + 1, ⟨.i :: E, w⟩ =>
    (vis fuel ((m + 2) / 2) ⟨E, w⟩).map (emit [if (m + 1) % 2 = 1 then .o else .i])
  | fuel + 1, m + 1, ⟨[], some (g, R)⟩ => (wstep fuel g R).bind (vis fuel m)

def wstep : Nat → Wg → List Tok → Option Tp
  | 0, _, _ => none
  | _ + 1, .w010, R => some ⟨[], some (.w000, R)⟩
  | _ + 1, .w000, R => some ⟨[], some (.w011, R)⟩
  | _ + 1, .w011, R => some ⟨[], some (.w001, R)⟩
  | fuel + 1, .w001, .D :: R =>
    match vis fuel 1 ⟨R, none⟩ with
    | some ⟨E', none⟩ => some ⟨[.o], some (.w110, E')⟩
    | _ => none
  | fuel + 1, .w001, .o :: R => (uvis fuel R).map (emit [.o])
  | _ + 1, .w001, .i :: R => some ⟨[.o], some (.w000, R)⟩
  | _ + 1, .w001, [] => some ⟨[.o, .o], none⟩
  | fuel + 1, .w110, R => uvis fuel R

def uvis : Nat → List Tok → Option Tp
  | 0, _ => none
  | fuel + 1, .D :: R =>
    match vis fuel 1 ⟨R, none⟩ with
    | some ⟨E', none⟩ => (uvis fuel E').map (emit [.D])
    | _ => none
  | fuel + 1, .o :: R =>
    match uvis fuel R with
    | some x => (vis fuel 1 x).map (emit [.D])
    | none => none
  | _ + 1, .i :: R => some ⟨[.D], some (.w011, R)⟩
  | _ + 1, [] => some ⟨[.D, .i], none⟩
end

theorem tape_cons (t : Tok) (E : List Tok) (w : Option (Wg × List Tok)) :
    Tp.tape ⟨t :: E, w⟩ = app t.bits (Tp.tape ⟨E, w⟩) := by
  cases w with
  | none => simp only [Tp.tape, app_enc_cons]
  | some p => obtain ⟨g, R⟩ := p; simp only [Tp.tape, app_enc_cons]

theorem tape_emit (ts : List Tok) (t : Tp) : (emit ts t).tape = app (enc ts) t.tape := by
  obtain ⟨E, w⟩ := t
  induction ts with
  | nil => rfl
  | cons a ts ih =>
    simp only [emit, List.cons_append] at ih ⊢
    rw [tape_cons, ih, app_enc_cons]

theorem enc_one (t : Tok) (S : Tape) : app (enc [t]) S = app t.bits S := by
  simp [enc]

theorem walk_sound : ∀ fuel : Nat,
    (∀ m t t', vis fuel m t = some t' → VisitN m t.tape t'.tape) ∧
    (∀ g R t', wstep fuel g R = some t' → Visit (Tp.tape ⟨[], some (g, R)⟩) t'.tape) ∧
    (∀ R t', uvis fuel R = some t' → Visit (app [true, true, false] (app (enc R) blank)) t'.tape)
  | 0 => ⟨fun _ _ _ h => by simp [vis] at h, fun _ _ _ h => by simp [wstep] at h,
      fun _ _ h => by simp [uvis] at h⟩
  | fuel + 1 => by
    obtain ⟨ihv, ihs, ihu⟩ := walk_sound fuel
    refine ⟨?_, ?_, ?_⟩
    · intro m t t' h
      obtain ⟨E, w⟩ := t
      cases m with
      | zero => simp only [vis, Option.some.injEq] at h; subst h; exact VisitN.zero _
      | succ m =>
        rcases E with _ | ⟨tk, E⟩
        · rcases w with _ | ⟨g, R⟩
          · simp only [vis, Option.some.injEq] at h; subst h
            simpa [Tp.tape, enc] using incNil_sound (m + 1)
          · simp only [vis, Option.bind_eq_some_iff] at h
            obtain ⟨x, h1, h2⟩ := h
            exact VisitN.succ (ihs _ _ _ h1) (ihv _ _ _ h2)
        · cases tk with
          | D =>
            simp only [vis, Option.map_eq_some_iff] at h
            obtain ⟨x, h1, rfl⟩ := h
            rw [tape_emit, enc_one, tape_cons]
            exact VisitN.dbl _ (ihv _ _ _ h1)
          | o =>
            simp only [vis, Option.map_eq_some_iff] at h
            obtain ⟨x, h1, rfl⟩ := h
            rw [tape_emit, enc_one, tape_cons]
            have := VisitN.dig0 (m + 1) (ihv _ _ _ h1)
            by_cases hc : (m + 1) % 2 = 1 <;> simp only [hc, ite_true, ite_false] at this ⊢ <;> exact this
          | i =>
            simp only [vis, Option.map_eq_some_iff] at h
            obtain ⟨x, h1, rfl⟩ := h
            rw [tape_emit, enc_one, tape_cons]
            have := VisitN.dig1 (m + 1) (ihv _ _ _ h1)
            by_cases hc : (m + 1) % 2 = 1 <;> simp only [hc, ite_true, ite_false] at this ⊢ <;> exact this
    · intro g R t' h
      cases g with
      | w010 => simp only [wstep, Option.some.injEq] at h; subst h; exact v010 _
      | w000 => simp only [wstep, Option.some.injEq] at h; subst h; exact v000 _
      | w011 => simp only [wstep, Option.some.injEq] at h; subst h; exact v011 _
      | w110 => simp only [wstep] at h; exact ihu _ _ h
      | w001 =>
        rcases R with _ | ⟨tk, R⟩
        · simp only [wstep, Option.some.injEq] at h; subst h
          have h0 : Visit blank (app wo blank) := by
            have := v000 blank
            simp only [app_cons, app_nil, cons_false_blank] at this
            simpa [wo, app_cons, app_nil, cons_false_blank] using this
          have := r3 blank _ h0
          simpa [Tp.tape, enc, Wg.bits, Tok.bits, wo, app_cons, app_nil, cons_false_blank] using this
        · cases tk with
          | D =>
            simp only [wstep] at h
            split at h
            · rename_i E' e
              simp only [Option.some.injEq] at h; subst h
              have := v001D (VisitN.of_one (ihv _ _ _ e))
              simpa [Tp.tape, enc, Wg.bits, Tok.bits, wD, wo, app_app] using this
            · cases h
          | o =>
            simp only [wstep, Option.map_eq_some_iff] at h
            obtain ⟨x, h1, rfl⟩ := h
            rw [tape_emit, enc_one]
            have := v001o (ihu _ _ h1)
            simpa [Tp.tape, enc, Wg.bits, Tok.bits, wo, app_app] using this
          | i =>
            simp only [wstep, Option.some.injEq] at h; subst h
            have := v001i (app (enc R) blank)
            simpa [Tp.tape, enc, Wg.bits, Tok.bits, wi, wo, app_app] using this
    · intro R t' h
      rcases R with _ | ⟨tk, R⟩
      · simp only [uvis, Option.some.injEq] at h; subst h
        have h0 : Visit blank (app wo blank) := by
          have := v000 blank
          simpa [wo, app_cons, app_nil, cons_false_blank] using this
        have h1 : Visit (app wo blank) (app wi blank) := r1 (app [true, false] blank)
        have := r4 blank _ _ h0 h1
        simpa [Tp.tape, enc, Tok.bits, wi, wo, app_cons, app_nil, cons_false_blank] using this
      · cases tk with
        | D =>
          simp only [uvis] at h
          split at h
          · rename_i E' e
            simp only [Option.map_eq_some_iff] at h
            obtain ⟨x, h1, rfl⟩ := h
            rw [tape_emit, enc_one]
            have := uD (VisitN.of_one (ihv _ _ _ e)) (ihu _ _ h1)
            simpa [Tp.tape, enc, Tok.bits, wD, app_app] using this
          · cases h
        | o =>
          simp only [uvis] at h
          split at h
          · rename_i x e
            simp only [Option.map_eq_some_iff] at h
            obtain ⟨y, h1, rfl⟩ := h
            rw [tape_emit, enc_one]
            have := uo (ihu _ _ e) (VisitN.of_one (ihv _ _ _ h1))
            simpa [Tp.tape, enc, Tok.bits, wD, wo, app_app] using this
          · cases h
        | i =>
          simp only [uvis, Option.some.injEq] at h; subst h
          have := ui (app (enc R) blank)
          simpa [Tp.tape, enc, Tok.bits, Wg.bits, wD, wi, app_app] using this

/-- The counter of epoch 13, as tokens. -/
def w13 : List Tok := [.o, .D, .D, .o, .D, .D, .D, .D, .D, .o, .D, .D, .o, .o, .D, .D, .o, .D, .o, .o, .D, .o, .D, .o, .D, .D, .D, .o, .D, .D, .o, .D, .o, .o, .o, .D, .D, .D, .D, .o, .D, .o, .D, .D, .o, .D, .o, .D, .D, .D, .D, .D, .o, .D, .D, .o, .D, .o, .D, .o, .D, .o, .i, .D, .o, .i, .i, .D, .D, .o, .D, .D, .D, .D, .D, .D, .D, .D, .o, .D, .D, .o, .i, .i, .i, .i, .i, .i, .i, .D, .D, .o, .i, .i, .o, .o, .o, .o, .i, .o, .o, .o, .o, .o, .o, .o, .i, .o, .o, .i, .i, .i, .i, .i, .i, .i, .i, .i, .i, .o, .i, .i, .i]

/-- The walk on the real run: from epoch 12, the first 2047 visits, the `110` visit (`U(i S) = D 011 S`) and the
253952 visits at the widget give the counter of epoch 13, with no widget left. -/
theorem walk_B12 : (inc 2047 (Pre ++ f12 ++ I0)).head? = some .i ∧
    vis 100000 253952 ⟨[], some (.w011, (inc 2047 (Pre ++ f12 ++ I0)).tail)⟩ = some ⟨w13, none⟩ := by
  decide +kernel

end H130321
