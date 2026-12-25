import TM.Shield
import TM.Fin

/-!
# A shield whose cut moves

`TM.Shield` needs a relation on the whole tape left of a fixed cell.  When the left end grows with every visit, no finite
relation can do.  Here only the part that differs is related: after a visit the cells next to the cut that both runs share
(`p` below) are handed over to the common side, so the cut moves left and a finite list of pairs is enough.

* `halts_iff_of_moving`: the two runs halt together, whatever stands right of the cut.
* `check`: the condition for a finite list of pairs of words (blank tape beyond them), as a computation;
  `halts_iff_of_check` is the same conclusion from `check = true`.
* `halts_rename`: a machine with renamed states halts from the renamed configuration exactly when the first does.

`tools/endscreen/tailpair.cpp` finds the list.  Kernel only.
-/

namespace TM

variable {Q : Type} (δ : Q → Bool → Option (Bool × Dir × Q))

/-- Every visit to the left part comes back in the same state from both related contents, and what it leaves is a common
word `p` in front of related contents. -/
def Moving (P : Tape → Tape → Prop) : Prop :=
  ∀ La Lb, P La Lb → ∀ (s : Q) (b w : Bool) (q : Q), δ s b = some (w, .L, q) →
    ∃ ka kb s' p La' Lb', P La' Lb' ∧ ∀ R : Tape,
      steps δ ka ⟨tail La, cons (La 0) R, q⟩ = some ⟨app p La', R, s'⟩ ∧
      steps δ kb ⟨tail Lb, cons (Lb 0) R, q⟩ = some ⟨app p Lb', R, s'⟩

theorem moving_flip {P : Tape → Tape → Prop} (h : Moving δ P) : Moving δ (fun a b => P b a) := by
  intro La Lb hp s b w q hq
  obtain ⟨ka, kb, s', p, La', Lb', hp', hr⟩ := h Lb La hp s b w q hq
  exact ⟨kb, ka, s', p, Lb', La', hp', fun R => ⟨(hr R).2, (hr R).1⟩⟩

private theorem one {c c' : Cfg Q} (h : step δ c = some c') : steps δ 1 c = some c' := by
  rw [steps_succ_of_step δ 0 h]; rfl

theorem moving_fwd {P : Tape → Tape → Prop} (hS : Moving δ P) :
    ∀ (n : Nat) (La Lb : Tape) (lw : List Bool) (R : Tape) (s : Q) (ch : Cfg Q), P La Lb →
      steps δ n ⟨app lw La, R, s⟩ = some ch → step δ ch = none → Halts δ ⟨app lw Lb, R, s⟩ := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro La Lb lw R s ch hp h1 h2
    rcases hd : δ s (R 0) with _ | ⟨w, d, s'⟩
    · exact ⟨0, _, rfl, by simp [step, hd]⟩
    · cases n with
      | zero =>
        simp at h1; subst h1; simp only [step, hd] at h2; cases d <;> simp at h2
      | succ n =>
        cases d with
        | R =>
          have hs : ∀ L : Tape, step δ ⟨app lw L, R, s⟩ = some ⟨app (w :: lw) L, tail R, s'⟩ := by
            intro L; simp [step, hd]
          rw [steps_succ_of_step δ n (hs La)] at h1
          exact Sync.halts_of_steps δ (one δ (hs Lb)) (ih n (by omega) La Lb (w :: lw) (tail R) s' ch hp h1 h2)
        | L =>
          cases lw with
          | cons b lw' =>
            have hs : ∀ L : Tape, step δ ⟨app (b :: lw') L, R, s⟩ =
                some ⟨app lw' L, cons b (cons w (tail R)), s'⟩ := by
              intro L; simp [step, hd]
            rw [steps_succ_of_step δ n (hs La)] at h1
            exact Sync.halts_of_steps δ (one δ (hs Lb))
              (ih n (by omega) La Lb lw' (cons b (cons w (tail R))) s' ch hp h1 h2)
          | nil =>
            have hs : ∀ L : Tape, step δ ⟨app [] L, R, s⟩ =
                some ⟨tail L, cons (L 0) (cons w (tail R)), s'⟩ := by
              intro L; simp [step, hd]
            rw [steps_succ_of_step δ n (hs La)] at h1
            obtain ⟨ka, kb, s'', p, La', Lb', hp', hr⟩ := hS La Lb hp s (R 0) w s' hd
            obtain ⟨hka, hrest⟩ := Sync.halt_after δ (hr (cons w (tail R))).1 h1 h2
            have hl := ih (n - ka) (by omega) La' Lb' p (cons w (tail R)) s'' ch hp' hrest h2
            exact Sync.halts_of_steps δ (one δ (hs Lb)) (Sync.halts_of_steps δ (hr (cons w (tail R))).2 hl)

/-- **The two runs halt together.** -/
theorem halts_iff_of_moving {P : Tape → Tape → Prop} (hS : Moving δ P) {La Lb : Tape} (hp : P La Lb)
    (lw : List Bool) (R : Tape) (s : Q) : Halts δ ⟨app lw La, R, s⟩ ↔ Halts δ ⟨app lw Lb, R, s⟩ := by
  constructor
  · rintro ⟨n, ch, h1, h2⟩; exact moving_fwd δ hS n La Lb lw R s ch hp h1 h2
  · rintro ⟨n, ch, h1, h2⟩
    exact moving_fwd δ (moving_flip δ hS) n Lb La lw R s ch hp h1 h2

/-! ## A finite list of pairs -/

/-- A visit: cells left of the head (nearest first, then blank tape), cells from the head to the cut, a state.  The result is
the state and the left part when the head leaves over the cut; `none` on a halt or when the fuel runs out. -/
def visit : Nat → List Bool → List Bool → Q → Option (Q × List Bool)
  | 0, _, _, _ => none
  | _ + 1, l, [], s => some (s, l)
  | n + 1, l, a :: r, s =>
    match δ s a with
    | none => none
    | some (w, .R, s') => visit n (w :: l) r s'
    | some (w, .L, s') => visit n l.tail (l.headD false :: w :: r) s'

theorem visit_ok : ∀ (n : Nat) (l r : List Bool) (s s' : Q) (l' : List Bool), visit δ n l r s = some (s', l') →
    ∃ k, ∀ R : Tape, steps δ k ⟨app l blank, app r R, s⟩ = some ⟨app l' blank, R, s'⟩
  | 0, _, _, _, _, _, h => by simp [visit] at h
  | n + 1, l, [], s, s', l', h => by
    simp only [visit, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨0, fun R => rfl⟩
  | n + 1, l, a :: r, s, s', l', h => by
    rcases hd : δ s a with _ | ⟨w, d, q⟩
    · simp [visit, hd] at h
    · cases d with
      | R =>
        simp only [visit, hd] at h
        obtain ⟨k, hk⟩ := visit_ok n (w :: l) r q s' l' h
        refine ⟨k + 1, fun R => ?_⟩
        rw [steps_succ_of_step δ k (c' := ⟨app (w :: l) blank, app r R, q⟩) (by simp [step, hd])]
        exact hk R
      | L =>
        simp only [visit, hd] at h
        obtain ⟨k, hk⟩ := visit_ok n l.tail (l.headD false :: w :: r) q s' l' h
        refine ⟨k + 1, fun R => ?_⟩
        rw [steps_succ_of_step δ k (c' := ⟨app l.tail blank, app (l.headD false :: w :: r) R, q⟩)
          (by simp [step, hd, app_head, app_tail])]
        exact hk R

/-- Only blank cells. -/
def allz (w : List Bool) : Bool := w.all (! ·)

theorem allz_ok : ∀ w : List Bool, allz w = true → app w blank = blank
  | [], _ => rfl
  | a :: w, h => by
    simp only [allz, List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [h.1, app_cons, allz_ok w h.2, cons_false_blank]

/-- Equal up to blank cells at the far end. -/
def eqz : List Bool → List Bool → Bool
  | [], b => allz b
  | a :: as, [] => allz (a :: as)
  | a :: as, b :: bs => a == b && eqz as bs

theorem eqz_ok : ∀ a b : List Bool, eqz a b = true → app a blank = app b blank
  | [], b, h => (allz_ok b h).symm
  | a :: as, [], h => allz_ok (a :: as) h
  | a :: as, b :: bs, h => by
    simp only [eqz, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, app_cons, app_cons, eqz_ok as bs h.2]

variable [DecidableEq Q]

/-- One visit in state `q` to the pair `(a, b)`: both come back in one state, and what they leave is a common word in front of
a pair of `S`. -/
def visitOk (S : List (List Bool × List Bool)) (fuel : Nat) (a b : List Bool) (q : Q) : Bool :=
  match visit δ fuel a.tail [a.headD false] q, visit δ fuel b.tail [b.headD false] q with
  | some (s, a'), some (t, b') =>
    s == t && (List.range (a'.length + 1)).any fun k =>
      a'.take k == b'.take k && S.any fun p => eqz (a'.drop k) p.1 && eqz (b'.drop k) p.2
  | _, _ => false

/-- Every visit in a state of `E` to a pair of `S`; `E` holds every state that a left move enters. -/
def check (E : List Q) (S : List (List Bool × List Bool)) (fuel : Nat) : Bool :=
  S.all fun p => E.all fun q => visitOk δ S fuel p.1 p.2 q

theorem moving_of_check {E : List Q} {S : List (List Bool × List Bool)} {fuel : Nat}
    (hE : ∀ s b w q, δ s b = some (w, .L, q) → q ∈ E) (h : check δ E S fuel = true) :
    Moving δ (fun La Lb => ∃ p ∈ S, La = app p.1 blank ∧ Lb = app p.2 blank) := by
  rintro _ _ ⟨⟨a, b⟩, hp, rfl, rfl⟩ s c w q hq
  have hv := List.all_eq_true.mp (List.all_eq_true.mp h _ hp) q (hE s c w q hq)
  simp only [visitOk] at hv
  split at hv
  · next s1 a' t b' ha hb =>
    simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hv
    obtain ⟨rfl, k, -, hk, ⟨a2, b2⟩, hS, ea, eb⟩ := hv
    obtain ⟨ka, ha⟩ := visit_ok δ _ _ _ _ _ _ ha
    obtain ⟨kb, hb⟩ := visit_ok δ _ _ _ _ _ _ hb
    refine ⟨ka, kb, s1, a'.take k, app a2 blank, app b2 blank, ⟨_, hS, rfl, rfl⟩, fun R => ⟨?_, ?_⟩⟩
    · rw [app_tail, app_head, ← eqz_ok _ _ ea, app_app, List.take_append_drop]; exact ha R
    · rw [app_tail, app_head, ← eqz_ok _ _ eb, hk, app_app, List.take_append_drop]; exact hb R
  · cases hv

/-- **The two runs halt together**, for a pair of the list, the same cells `lw` and the same tape `R` right of it. -/
theorem halts_iff_of_check {E : List Q} {S : List (List Bool × List Bool)} {fuel : Nat}
    (hE : ∀ s b w q, δ s b = some (w, .L, q) → q ∈ E) (h : check δ E S fuel = true)
    {a b : List Bool} (hab : (a, b) ∈ S) (lw : List Bool) (R : Tape) (s : Q) :
    Halts δ ⟨app lw (app a blank), R, s⟩ ↔ Halts δ ⟨app lw (app b blank), R, s⟩ :=
  halts_iff_of_moving δ (moving_of_check δ hE h) ⟨_, hab, rfl, rfl⟩ lw R s

omit [DecidableEq Q] in
/-- A configuration halts exactly when a later one of its run does. -/
theorem halts_iff_of_steps {n : Nat} {c c' : Cfg Q} (h : steps δ n c = some c') : Halts δ c ↔ Halts δ c' :=
  ⟨fun ⟨N, ch, h1, h2⟩ => ⟨N - n, ch, (Sync.halt_after δ h h1 h2).2, h2⟩, Sync.halts_of_steps δ h⟩

/-! ## Renamed states -/

section rename

omit [DecidableEq Q]
variable {T : Type} (η : T → Bool → Option (Bool × Dir × T)) (f : Q → T)

def Cfg.rename (c : Cfg Q) : Cfg T := ⟨c.l, c.r, f c.st⟩

variable (h : ∀ q b, η (f q) b = (δ q b).map fun t => (t.1, t.2.1, f t.2.2))
include h

theorem step_rename (c : Cfg Q) : step η (c.rename f) = (step δ c).map (Cfg.rename f) := by
  simp only [step, Cfg.rename, h]
  rcases δ c.st (c.r 0) with _ | ⟨w, d, s⟩
  · rfl
  · cases d <;> rfl

theorem steps_rename : ∀ (n : Nat) (c : Cfg Q), steps η n (c.rename f) = (steps δ n c).map (Cfg.rename f)
  | 0, _ => rfl
  | n + 1, c => by
    simp only [steps, step_rename δ η f h c]
    cases step δ c with
    | none => rfl
    | some d => exact steps_rename n d

theorem halts_rename (c : Cfg Q) : Halts η (c.rename f) ↔ Halts δ c := by
  constructor
  · rintro ⟨n, c', h1, h2⟩
    rw [steps_rename δ η f h] at h1
    cases hd : steps δ n c with
    | none => simp [hd] at h1
    | some d =>
      rw [hd] at h1
      simp only [Option.map_some, Option.some.injEq] at h1
      subst h1
      rw [step_rename δ η f h] at h2
      exact ⟨n, d, hd, by simpa using h2⟩
  · rintro ⟨n, c', h1, h2⟩
    exact ⟨n, c'.rename f, by rw [steps_rename δ η f h, h1]; rfl, by rw [step_rename δ η f h, h2]; rfl⟩

end rename

end TM
