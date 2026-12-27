import Model

/-! # 1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA: the one shape through which it can halt

`next` follows the machine from sample to sample on digit lists.  From blank tape it can stop only in the shapes `Stk`: a carry
arrives at an `S`, the rest of a digit whose run was used up just after an overflow, while the digits to its right have run out
too.  The most common case, an `S` without a run at the very end of the tape, is not one of them: the machine goes on from it.
So the machine never halts unless its digit list reaches `Stk` (`halts_only_stuck`).  Kernel only. -/

namespace H153488

open TM Dig Top Res

/-- The machine at a sample: the last run has `2z + 1` words. -/
def Sm (z : Nat) (l : List Dig) (t : Top) : Config :=
  ⟨app [true, false, true, false, true, true] (rep z P (enc l t)), cons true blank, .A⟩

/-- A run with at least one step. -/
def Moves (c d : Config) : Prop := ∃ n, steps (n + 1) c = some d

theorem Moves.trans {a b c : Config} (h : Moves a b) (g : Runs b c) : Moves a c := by
  obtain ⟨n, h⟩ := h; obtain ⟨m, g⟩ := g
  exact ⟨n + m, steps_congr H153488.trans (by omega) (steps_seq H153488.trans h g)⟩

theorem sm_start (z : Nat) (l : List Dig) (t : Top) :
    Moves (Sm z l t) (Dn (enc l t) (rep z P' (app K blank))) := by
  have h : Moves (Sm z l t) (Dn (rep z P (enc l t)) (app K blank)) := by
    unfold Sm; rw [eta (rep_P0 z (enc0 l t))]; exact ⟨15, rfl⟩
  exact h.trans (dn_rep z _ _ (enc0 l t))

theorem up_end (z : Nat) (Y : Tape) :
    Runs (Up Y (rep z P' (app K blank)))
      ⟨app [true, false, true, false, true, true, false, true, true] (rep z P Y), cons true blank, .A⟩ :=
  (up_rep z Y _).trans ⟨21, rfl⟩

set_option maxRecDepth 4000 in
theorem ov_end (z p : Nat) (l : List Dig) (t : Top) :
    Runs (Ov (app [false, true, true] (rep p P (enc l t))) (rep (z + 1) P' (app K blank))) (Sm 0 (w3 z :: U p :: l) t) := by
  refine (ov_w3 (z + 1) _ blank).trans ?_
  have h : ∀ Y, Runs (Ov (app [false, true, true, false, true, true, false, true, true] Y) (app (List.replicate 12 false) blank))
      ⟨app [true, false, true, false, true, true, false, false, true, true, false, false, true, true] Y,
        cons true (app (List.replicate 7 false) blank), .A⟩ := fun Y => ⟨76, rfl⟩
  have h := h (rep z P (app [false, true, true, false, false] (app [false, true, true] (rep p P (enc l t)))))
  rw [blank_pad, blank_pad] at h
  exact h

/-- What a sweep that ends with the answer `r` leaves at the right end. -/
def after (z : Nat) : Res → Option (Nat × List Dig × Top)
  | ok l t false => some (z + 1, l, t)
  | ok l t true => some (z, l, t)
  | ov p l t => if z = 0 then none else some (0, w3 (z - 1) :: U p :: l, t)
  | _ => none

/-- From sample to sample. -/
def next (z : Nat) (l : List Dig) (t : Top) : Option (Nat × List Dig × Top) := after z (carry l t)

theorem next_moves {z : Nat} {l : List Dig} {t : Top} {z' : Nat} {l' : List Dig} {t' : Top}
    (h : next z l t = some (z', l', t')) : Moves (Sm z l t) (Sm z' l' t') := by
  have s := sm_start z l t
  have g := carry_does l t (rep z P' (app K blank))
  unfold next at h
  generalize carry l t = r at h g
  match r, h, g with
  | ok a b false, h, g =>
    simp only [after, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    have e := s.trans (Runs.trans g (up_end z _))
    rw [rep_P, W_in] at e
    unfold Sm; rw [rep_P z, rep_P, show 2 * (z + 1) = 2 * z + 1 + 1 by omega, W_out, W_out]
    unfold Sm at e; rw [rep_P z] at e; exact e
  | ok a b true, h, g =>
    simp only [after, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    obtain ⟨Z, e, g⟩ := g
    have e' := s.trans (Runs.trans g (up_end z _))
    unfold Sm; unfold Sm at e'; rw [rep_P z] at e' ⊢; rw [rep_P z, e, W_in]
    rw [rep_P z] at e'; exact e'
  | ov p a b, h, g =>
    cases z with
    | zero => simp [after] at h
    | succ z =>
      simp only [after, Nat.succ_ne_zero, ite_false, Option.some.injEq, Prod.mk.injEq, Nat.add_sub_cancel] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact s.trans (Runs.trans g (ov_end z p a b))
  | ab _, h, _ => simp [after] at h
  | stuck, h, _ => simp [after] at h

/-! ## Which lists occur, and where they stop -/

/-- The digits an overflow leaves, up to the left end: only `U`s. -/
def Zone : List Dig → Top → Prop
  | U p :: l, t => (l = [] ∧ ((p = 0 ∧ t = t0 0) ∨ (0 < p ∧ t = s))) ∨ Zone l t
  | _, _ => False

/-- What stands to the left of a `T`, an `S` or a `U` with run `p`. -/
def Base (p : Nat) (l : List Dig) (t : Top) : Prop :=
  (l = [] ∧ ((p = 0 ∧ t = t0 0) ∨ (0 < p ∧ t = s))) ∨ Zone l t

/-- The lists between two overflows: digits W0 to W3, then perhaps one `T` or `S` and `U`s. -/
def Reg : List Dig → Top → Prop
  | [], _ => True
  | w0 _ :: l, t => Reg l t
  | w1 _ :: l, t => Reg l t
  | w2 _ :: l, t => Reg l t
  | w3 _ :: l, t => Reg l t
  | T p :: l, t => Base p l t
  | S p :: l, t => Base p l t
  | U _ :: _, _ => False

/-- Not one of the three top digits that disappear, and not a single `S`. -/
def Solid (l : List Dig) (t : Top) : Prop := (l = [] → t ≠ s ∧ t ≠ t0 0 ∧ t ≠ v) ∧ l ≠ [S 0]

/-- The shapes in which the model stops: the carry reaches an `S` (other than an `S` without a run in front of the end `t0 0`) or
the end `u`, through a digit W3, or through two digits W1 without a run (which are a W3). -/
inductive Stk : List Dig → Top → Prop
  | run (c : Nat) (l : List Dig) (t : Top) : Stk (S (c + 1) :: l) t
  | mid (c : Nat) (d : Dig) (l : List Dig) (t : Top) : Stk (S c :: d :: l) t
  | u : Stk [] u
  | w3 (c : Nat) {l : List Dig} {t : Top} : Stk l t → Stk (w3 c :: l) t
  | w1 (c : Nat) {l : List Dig} {t : Top} : Stk l t → Stk (w1 0 :: w1 c :: l) t
  | w13 (c : Nat) {l : List Dig} {t : Top} : Stk (w1 c :: l) t → Stk (w1 0 :: w3 c :: l) t

/-- What a carry into a list of the allowed form can give. -/
def Fine (l : List Dig) (t : Top) : Res → Prop
  | ok l' t' _ => Reg l' t' ∧ (Solid l' t' ∨ l = [S 0])
  | ab _ => l = [] ∧ (t = s ∨ t = t0 0 ∨ t = v)
  | ov p l' t' => Base p l' t'
  | stuck => Stk l t

theorem solid_cons {d : Dig} {l : List Dig} {t : Top} (h : ∀ c, d ≠ S c) : Solid (d :: l) t :=
  ⟨nofun, fun e => by cases e; exact h 0 rfl⟩
theorem solid_nil {t : Top} (h : t ≠ s ∧ t ≠ t0 0 ∧ t ≠ v) : Solid [] t := ⟨fun _ => h, nofun⟩

theorem carryTop_t3 (n : Nat) : carryTop (t3 n) = if n % 2 = 0 then ov (n / 2 + 1) [] s else ok [w0 (n / 2 + 1)] s true := by
  rw [carryTop]

theorem fine_top (t : Top) : Fine [] t (carryTop t) := by
  match t with
  | t0 0 => exact ⟨rfl, Or.inr (Or.inl rfl)⟩
  | t0 (n + 1) => exact ⟨trivial, Or.inl (solid_nil ⟨nofun, nofun, nofun⟩)⟩
  | t1 0 => exact ⟨trivial, Or.inl (solid_cons nofun)⟩
  | t1 1 => exact ⟨trivial, Or.inl (solid_nil ⟨nofun, nofun, nofun⟩)⟩
  | t1 (n + 2) => exact ⟨trivial, Or.inl (solid_nil ⟨nofun, nofun, nofun⟩)⟩
  | t2 n => exact ⟨trivial, Or.inl (solid_nil ⟨nofun, nofun, nofun⟩)⟩
  | s => exact ⟨rfl, Or.inl rfl⟩
  | v => exact ⟨rfl, Or.inr (Or.inr rfl)⟩
  | u => exact Stk.u
  | t3 n =>
    rw [carryTop_t3]; split
    · exact Or.inl ⟨rfl, Or.inr ⟨by omega, rfl⟩⟩
    · exact ⟨trivial, Or.inl (solid_cons nofun)⟩

theorem fine_pass3 (c : Nat) {l m : List Dig} {t t' : Top} {r : Res} (h : Fine l t r) (k : Stk l t → Stk m t') :
    Fine m t' (pass3 c r) := by
  match r, h with
  | ok _ _ false, h => exact ⟨h.1, Or.inl (solid_cons nofun)⟩
  | ok _ _ true, h => exact ⟨h.1, Or.inl (solid_cons nofun)⟩
  | ab m, _ => exact ⟨trivial, Or.inl (solid_nil ⟨nofun, (fun h => by cases h), nofun⟩)⟩
  | ov p l t, h => exact Or.inr h
  | stuck, h => exact k h

/-- Behind a `T` or an `S` the carry turns round at the next `U` or takes the top digit away. -/
theorem base_carry {p : Nat} {l : List Dig} {t : Top} (h : Base p l t) :
    (∃ l', carry l t = ok l' t false ∧ Reg l' t) ∨ carry l t = ab 1 ∨ (carry l t = ab 0 ∧ p ≠ 0) := by
  rcases h with ⟨rfl, ⟨_, rfl⟩ | ⟨h, rfl⟩⟩ | h
  · right; left; rw [carry]; rfl
  · right; right; exact ⟨by rw [carry]; rfl, by omega⟩
  · match l, h with
    | U q :: l, h => left; exact ⟨T q :: l, by rw [carry], h⟩

theorem fine_passT {p : Nat} {l m : List Dig} {t t' : Top} (h : Base p l t) : Fine m t' (passT p (carry l t)) := by
  rcases base_carry h with ⟨l', e, r⟩ | e | ⟨e, hp⟩ <;> rw [e]
  · exact ⟨r, Or.inl (solid_cons nofun)⟩
  · exact ⟨trivial, Or.inl (solid_nil ⟨nofun, nofun, nofun⟩)⟩
  · simp only [passT, show ¬ (2 * p + 0 = 0) by omega, ite_false]; exact ⟨trivial, Or.inl (solid_nil ⟨nofun, nofun, nofun⟩)⟩

theorem fine_passS {p : Nat} {l m : List Dig} {t t' : Top} (h : Base p l t) : Fine m t' (passS p (carry l t)) := by
  rcases base_carry h with ⟨l', e, r⟩ | e | ⟨e, hp⟩ <;> rw [e]
  · exact ⟨r, Or.inl (solid_cons nofun)⟩
  · exact ⟨trivial, Or.inl (solid_nil ⟨nofun, nofun, nofun⟩)⟩
  · simp only [passS, show ¬ (2 * p + 0 = 0) by omega, ite_false]; exact ⟨trivial, Or.inl (solid_nil ⟨nofun, nofun, nofun⟩)⟩

theorem carry_fine (l : List Dig) (t : Top) (h : Reg l t) : Fine l t (carry l t) := by
  fun_induction carry l t with
  | case1 t => exact fine_top t
  | case2 t c l => exact ⟨h, Or.inl (solid_cons nofun)⟩
  | case3 t c l => exact ⟨h, Or.inl (solid_cons nofun)⟩
  | case4 t c l => exact ⟨h, Or.inl (solid_cons nofun)⟩
  | case5 c l t ih => exact fine_pass3 c (ih h) (Stk.w3 c)
  | case6 t c l => exact absurd h id
  | case7 c l t ih => exact fine_passT h
  | case8 => exact ⟨trivial, Or.inr rfl⟩
  | case9 c l t hn =>
    match c, l, hn with
    | c + 1, l, _ => exact Stk.run c l t
    | 0, d :: l, _ => exact Stk.mid 0 d l t
    | 0, [], hn =>
      rcases h with ⟨_, ⟨_, h⟩ | ⟨h, _⟩⟩ | h
      · exact (hn h rfl rfl).elim
      · omega
      · exact absurd h id
  | case10 => exact Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
  | case11 => exact ⟨trivial, Or.inl (solid_cons nofun)⟩
  | case12 => exact ⟨trivial, Or.inl (solid_nil ⟨nofun, (fun h => by cases h), nofun⟩)⟩
  | case13 n => exact ⟨trivial, Or.inl (solid_nil ⟨nofun, nofun, nofun⟩)⟩
  | case14 n =>
    have g := fine_top (t3 n)
    rw [carryTop_t3] at g ⊢; split at g <;> rename_i e
    · rw [ite_eq_left e]; exact g
    · rw [ite_eq_right e]; exact ⟨g.1, Or.inl (solid_cons nofun)⟩
  | case15 n => exact ⟨trivial, Or.inl (solid_cons nofun)⟩
  | case16 n => exact fine_pass3 0 (fine_top (t1 n)) (fun h => by cases h)
  | case17 t c l => exact ⟨h, Or.inl (solid_cons nofun)⟩
  | case18 c l t ih => exact fine_pass3 c (ih h) (Stk.w1 c)
  | case19 t c l => exact ⟨h, Or.inl (solid_cons nofun)⟩
  | case20 c l t ih => exact fine_pass3 0 (ih h) (Stk.w13 c)
  | case21 t c l => exact ⟨h, Or.inl (solid_cons nofun)⟩
  | case22 c l t ih => exact fine_passS h
  | case23 => exact absurd h id

/-- The lists that occur at samples. -/
def Inv (z : Nat) (l : List Dig) (t : Top) : Prop :=
  (Reg l t ∧ Solid l t ∧ (z = 0 → ∃ c m, l = w0 c :: m)) ∨ (∃ c p m, l = w3 c :: U p :: m ∧ Base p m t)

theorem inv_next {z : Nat} {l : List Dig} {t : Top} (h : Inv z l t) :
    Stk l t ∨ ∃ z' l' t', next z l t = some (z', l', t') ∧ Inv z' l' t' := by
  rcases h with ⟨h, hs, hz⟩ | ⟨c, p, m, rfl, h⟩
  · have g := carry_fine l t h
    have e0 : z = 0 → ∃ l', carry l t = ok l' t false := by
      intro e; obtain ⟨c, m, rfl⟩ := hz e; exact ⟨_, by rw [carry]⟩
    unfold next
    generalize carry l t = r at g e0
    match r, g with
    | ok l' t' false, g => exact Or.inr ⟨_, _, _, rfl, Or.inl ⟨g.1, g.2.resolve_right hs.2, fun e => by omega⟩⟩
    | ok l' t' true, g =>
      refine Or.inr ⟨_, _, _, rfl, Or.inl ⟨g.1, g.2.resolve_right hs.2, fun e => ?_⟩⟩
      obtain ⟨_, e⟩ := e0 e; cases e
    | ab d, g => 
      obtain ⟨e, g⟩ := g; have hs := hs.1 e
      rcases g with g | g | g
      · exact absurd g hs.1
      · exact absurd g hs.2.1
      · exact absurd g hs.2.2
    | ov p l' t', g =>
      have : z ≠ 0 := fun e => by obtain ⟨_, e⟩ := e0 e; cases e
      exact Or.inr ⟨0, w3 (z - 1) :: U p :: l', t', by simp only [after, this, ite_false], Or.inr ⟨_, _, _, rfl, g⟩⟩
    | stuck, g => exact Or.inl g
  · right
    refine ⟨z, w0 (c + 1) :: T p :: m, t, ?_, Or.inl ⟨h, solid_cons nofun, fun _ => ⟨_, _, rfl⟩⟩⟩
    unfold next; rw [carry, carry]; rfl

/-! ## From blank tape -/

/-- `n` samples further. -/
def iter : Nat → Nat × List Dig × Top → Option (Nat × List Dig × Top)
  | 0, x => some x
  | n + 1, (z, l, t) => (next z l t).bind (iter n)

/-- The digits at step 2,162 from blank tape. -/
def start : Nat × List Dig × Top := (0, [w3 3, U 1, U 0, U 0], t0 0)

theorem reaches_start : steps 2162 init = some (Sm 0 [w3 3, U 1, U 0, U 0] (t0 0)) := by
  have h : fsteps 2162 (FCfg.blank .A) = some
      ⟨[true, false, true, false, true, true, false, false, true, true, false, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, false, false, true, true, false, true, true, false, true, true, false, true, true, false, false, false, true, true, false, true, true, false, false, false, true, true, false, true, true, true, true] ++ List.replicate 2 false, [true], .A⟩ := by decide +kernel
  refine (blank_reaches H153488.trans h).trans (congrArg some ?_)
  have e : ∀ v : List Bool, app (v ++ List.replicate 2 false) blank = app v blank := fun v => by
    rw [← app_app, blank_pad]
  unfold FCfg.toCfg
  rw [e]; rfl

theorem runs_or_stops (n : Nat) (z : Nat) (l : List Dig) (t : Top) (h : Inv z l t) :
    (∃ k z' l' t', iter k (z, l, t) = some (z', l', t') ∧ Stk l' t') ∨ ∃ c, steps n (Sm z l t) = some c := by
  induction n using Nat.strongRecOn generalizing z l t with
  | _ n ih =>
    rcases inv_next h with h | ⟨z', l', t', e, h'⟩
    · exact Or.inl ⟨0, z, l, t, rfl, h⟩
    · obtain ⟨m, g⟩ := next_moves e
      by_cases hn : n ≤ m + 1
      · right; exact steps_le H153488.trans (b := m + 1 - n) (by rw [show n + (m + 1 - n) = m + 1 by omega]; exact g)
      · rcases ih (n - (m + 1)) (by omega) z' l' t' h' with ⟨k, a, b, c, e', s⟩ | ⟨c, e'⟩
        · exact Or.inl ⟨k + 1, a, b, c, by simp only [iter, e, Option.bind_some, e'], s⟩
        · right; exact ⟨c, steps_congr H153488.trans (by omega) (steps_seq H153488.trans g e')⟩

/-- **The machine can halt from blank tape only if its digit list reaches one of the shapes `Stk`.** -/
theorem halts_only_stuck (h : HaltsFromBlank) : ∃ k z l t, iter k start = some (z, l, t) ∧ Stk l t := by
  by_cases g : ∃ k z l t, iter k start = some (z, l, t) ∧ Stk l t
  · exact g
  · refine absurd h (not_halts_of_forall H153488.trans fun n => ?_)
    have i : Inv 0 [w3 3, U 1, U 0, U 0] (t0 0) := Or.inr ⟨3, 1, [U 0, U 0], rfl, Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩))⟩
    rcases runs_or_stops n _ _ _ i with s | ⟨c, e⟩
    · exact absurd s g
    · obtain ⟨c', e'⟩ : ∃ c', steps (n + 2162) init = some c' :=
        ⟨c, steps_congr H153488.trans (by omega) (steps_seq H153488.trans reaches_start e)⟩
      exact steps_le H153488.trans e'

#print axioms halts_only_stuck

end H153488
