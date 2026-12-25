import Machine

/-!
# 1RB0RF_1RC0LE_1LD0LC_1RE0RD_1LB0RA_1RC---: a halt needs a bad fork

Written by hand; the list `classes` was found by a search and is checked here by the kernel.

The tape on the right of the head is the *stored side*, read from the head outward.  It is `Clean` if it has no `111`
and no `1100` (this last one read towards the head).  A *fork* is a visit in state C with `1110` from the head's cell on
towards the left and `011` as the nearest stored cells (so `110` read towards the head).  It is *safe* if the cells
after the `1110` begin with `0`, `1100` or `10100`.

* `round`: from every configuration of the 60 `classes` with a clean stored side the machine comes to such a
  configuration again, or to an unsafe fork, after at least one step.  Neither side of the tape is bounded.
* `halt_needs_fork`: if the machine halts from blank tape, it comes to an unsafe fork before.
* `never_halts_of_safe`: if every fork of the run from blank tape is safe, the machine never halts.

That every fork of the run is safe is measured, not proved.  The twin 1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC--- has the same
theorem in a mirror.
-/

namespace H112382.Fork

open TM

set_option maxRecDepth 20000

/-- A configuration by its stored side `L` and the rest `R` (from the head's cell on), nearest cell first. -/
def view (s : St) (L R : Tape) : Config := ⟨tail R, cons (R 0) L, s⟩

/-- The table, with `true` for a move that adds a cell to the stored side. -/
def tr (s : St) (a : Bool) : Option (Bool × Bool × St) :=
  match trans s a with
  | none => none
  | some (w, .L, t) => some (w, true, t)
  | some (w, _, t) => some (w, false, t)

theorem step_push {s t : St} {a w : Bool} (h : tr s a = some (w, true, t)) (L R : Tape) :
    step (view s L (cons a R)) = some (view t (cons w L) R) := by
  cases s <;> cases a <;> simp [tr, trans] at h <;> obtain ⟨rfl, rfl⟩ := h <;> rfl

theorem step_pop {s t : St} {a w : Bool} (h : tr s a = some (w, false, t)) (b : Bool) (L R : Tape) :
    step (view s (cons b L) (cons a R)) = some (view t L (cons b (cons w R))) := by
  cases s <;> cases a <;> simp [tr, trans] at h <;> obtain ⟨rfl, rfl⟩ := h <;> rfl

/-! ## Clean stored sides -/

/-- Four cells in a row, nearest first, do not start with `111` and are not `0011`. -/
def ok4 (a b c d : Bool) : Bool := !(a && b && c) && !(!a && !b && c && d)

/-- No `111`, and no `1100` when read towards the head. -/
def Clean (L : Tape) : Prop := ∀ i, ok4 (L i) (L (i + 1)) (L (i + 2)) (L (i + 3)) = true

/-- The same for the known cells of a stored side. -/
def clean : List Bool → Bool
  | a :: b :: c :: d :: l => ok4 a b c d && clean (b :: c :: d :: l)
  | [a, b, c] => !(a && b && c)
  | _ => true

theorem Clean.tail {a : Bool} {L : Tape} (h : Clean (cons a L)) : Clean L := fun i => h (i + 1)

theorem Clean.drop : ∀ (p : List Bool) {L : Tape}, Clean (app p L) → Clean L
  | [], _, h => h
  | _ :: p, _, h => Clean.drop p h.tail

theorem Clean.clean : ∀ (l : List Bool) {L : Tape}, Clean (app l L) → clean l = true
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | [_, _], _, _ => rfl
  | [a, b, c], L, h => by
    have h0 := h 0
    change ok4 a b c (L 0) = true at h0
    revert h0
    cases a <;> cases b <;> cases c <;> simp [ok4, Fork.clean]
  | a :: b :: c :: d :: l, L, h => by
    have h0 : ok4 a b c d = true := h 0
    have h1 := Clean.clean (b :: c :: d :: l) h.tail
    simp only [Fork.clean, h0, h1, Bool.and_self]

theorem clean_cons {a x y z : Bool} {l : List Bool} {L : Tape} (h : clean (a :: x :: y :: z :: l) = true)
    (hL : Clean (app (x :: y :: z :: l) L)) : Clean (app (a :: x :: y :: z :: l) L) := by
  simp only [clean, Bool.and_eq_true] at h
  intro i
  cases i with
  | zero => exact h.1
  | succ i => exact hL i

/-- New cells on top of three old ones: it is enough to check the known cells. -/
theorem clean_app : ∀ (p : List Bool) {x y z : Bool} {L : Tape}, clean (p ++ [x, y, z]) = true →
    Clean (app [x, y, z] L) → Clean (app (p ++ [x, y, z]) L)
  | [], _, _, _, _, _, h => h
  | [_], _, _, _, _, h, hL => clean_cons h hL
  | [_, b], x, y, z, _, h, hL =>
    clean_cons h (clean_app [b] (by simp only [List.cons_append, List.nil_append, clean, Bool.and_eq_true] at h ⊢; exact h.2) hL)
  | [_, b, c], x, y, z, _, h, hL =>
    clean_cons h (clean_app [b, c] (by simp only [List.cons_append, List.nil_append, clean, Bool.and_eq_true] at h ⊢; exact h.2) hL)
  | _ :: b :: c :: d :: p, x, y, z, _, h, hL =>
    clean_cons h (clean_app (b :: c :: d :: p) (by simp only [List.cons_append, clean, Bool.and_eq_true] at h ⊢; exact h.2) hL)

/-! ## Forks -/

/-- The cells after the `1110` of a fork begin with `0`, `1100` or `10100`. -/
def Safe (R : Tape) : Prop :=
  R 0 = false ∨ (R 0 = true ∧ R 1 = true ∧ R 2 = false ∧ R 3 = false) ∨
    (R 0 = true ∧ R 1 = false ∧ R 2 = true ∧ R 3 = false ∧ R 4 = false)

/-- State C, with `011` stored nearest to the head and `1110` from the head's cell on. -/
def forkAt (L R : Tape) : Config := view .C (app [false, true, true] L) (app [true, true, true, false] R)

/-- A fork that is not safe. -/
def BadFork (c : Config) : Prop := ∃ L R, c = forkAt L R ∧ ¬ Safe R

/-- What the known cells after the `1110` say: `some true` safe, `some false` not safe, `none` not known yet. -/
def safe? : List Bool → Option Bool
  | false :: _ => some true
  | true :: true :: true :: _ => some false
  | true :: true :: false :: a :: _ => some (!a)
  | true :: false :: false :: _ => some false
  | true :: false :: true :: true :: _ => some false
  | true :: false :: true :: false :: a :: _ => some (!a)
  | _ => none

theorem not_safe {r : List Bool} (h : safe? r = some false) (R : Tape) : ¬ Safe (app r R) := by
  unfold safe? at h
  split at h <;> simp_all [Safe]

/-! ## The classes and the check -/

/-- A class: the state, the nearest stored cells, and the cells from the head's cell on. -/
abbrev Cls := St × List Bool × List Bool

/-- The three marks of the model (`k`, `K`, `P`), then the ways the head can stand while it moves out into the stored side. -/
def classes : List Cls :=
  [(.C, [], [false, true, true, false]),
   (.C, [], [true, true, true, false]),
   (.C, [false, false, false], []),
   (.E, [false, false], [false, true, false, false, false, false]),
   (.E, [false, true, false], [false, true, false, false, false, false]),
   (.E, [true, false], [false, true, false, false, false, false]),
   (.E, [false], [true, true, false, false, false, false]),
   (.E, [true, false], [true, true, false, false, false, false]),
   (.E, [false, false], [false, true, false, false, false, true]),
   (.E, [false, true, false], [false, true, false, false, false, true]),
   (.E, [true, false], [false, true, false, false, false, true]),
   (.E, [false], [true, true, false, false, false, true]),
   (.E, [true, false], [true, true, false, false, false, true]),
   (.E, [false, false], [false, true, false, false, true, false]),
   (.E, [false, true, false], [false, true, false, false, true, false]),
   (.E, [true, false], [false, true, false, false, true, false]),
   (.E, [false], [true, true, false, false, true, false]),
   (.B, [false, false], [false, true, false, false, false, true]),
   (.B, [false, true, false], [false, true, false, false, false, true]),
   (.B, [true], [false, true, false, false, false, true]),
   (.B, [false, false], [false, true, false, false, true, false]),
   (.B, [false, true, false], [false, true, false, false, true, false]),
   (.B, [true], [false, true, false, false, true, false]),
   (.B, [false], [true, true, false, false, true, false]),
   (.B, [false, false], [false, true, false, true, false, false]),
   (.B, [false, true, false], [false, true, false, true, false, false]),
   (.B, [true, false], [false, true, false, true, false, false]),
   (.B, [false], [true, true, false, true, false, false]),
   (.B, [true, false], [true, true, false, true, false, false]),
   (.C, [false, false], [false, true, false, false, true, false]),
   (.C, [false, true, false], [false, true, false, false, true, false]),
   (.C, [true, false], [false, true, false, false, true, false]),
   (.C, [false], [true, true, false, false, true, false]),
   (.C, [true, false], [true, true, false, false, true, false]),
   (.D, [false, false], [false, false, false, false, false, false]),
   (.D, [false, true, false], [false, false, false, false, false, false]),
   (.D, [true], [false, false, false, false, false, false]),
   (.D, [false, false], [false, false, false, false, false, true]),
   (.D, [false, true, false], [false, false, false, false, false, true]),
   (.D, [false], [true, false, false, false, false, true]),
   (.D, [true], [false, false, false, false, false, true]),
   (.D, [false, false], [false, false, false, false, true, false]),
   (.D, [false, true, false], [false, false, false, false, true, false]),
   (.D, [true], [false, false, false, false, true, false]),
   (.D, [false], [true, false, false, false, true, false]),
   (.D, [false, false], [false, false, false, true, false]),
   (.D, [false, true, false], [false, false, false, true, false]),
   (.D, [true, false], [false, false, false, true, false]),
   (.D, [false], [true, false, false, true, false]),
   (.D, [true, false], [true, false, false, true, false]),
   (.A, [false, false], [false, false, true, false, false, false]),
   (.A, [false, true, false], [false, false, true, false, false, false]),
   (.A, [true], [false, false, true, false, false, false]),
   (.A, [false], [true, false, true, false, false, false]),
   (.A, [false, false], [false, false, true, false, false, true]),
   (.A, [false, true, false], [false, false, true, false, false, true]),
   (.A, [true], [false, false, true, false, false, true]),
   (.F, [false, false], [false, false, false, true, false, false]),
   (.F, [false, true, false], [false, false, false, true, false, false]),
   (.F, [true], [false, false, false, true, false, false])]

def isPre : List Bool → List Bool → Bool
  | [], _ => true
  | a :: p, b :: l => a == b && isPre p l
  | _ :: _, [] => false

theorem isPre_spec : ∀ {p l : List Bool}, isPre p l = true → ∃ q, l = p ++ q
  | [], l, _ => ⟨l, rfl⟩
  | a :: p, b :: l, h => by
    simp only [isPre, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨q, rfl⟩ := isPre_spec h.2
    exact ⟨q, by rw [h.1]; rfl⟩
  | _ :: _, [], h => by cases h

def inClass (s : St) (l r : List Bool) : Bool :=
  classes.any fun q => q.1 == s && isPre q.2.1 l && isPre q.2.2 r

/-- The last three known cells. -/
def low (l : List Bool) : List Bool := l.drop (l.length - 3)

/-- `l` lies in a class, is clean, and still has the last three known cells of `l₀`. -/
def arrived (s : St) (l₀ l r : List Bool) : Bool :=
  inClass s l r && ((low l).length == 3 && low l == low l₀ && clean l)

def isBad (s : St) (l r : List Bool) : Bool :=
  s == .C && isPre [false, true, true] l && isPre [true, true, true, false] r && safe? (r.drop 4) == some false

/-- Which unknown cell to look at next, if any (`true` for the stored side).  This is only a guide: nothing about it has
to be proved. -/
def ask (first : Bool) (s : St) (l₀ l r : List Bool) : Option Bool :=
  if !first && inClass s l r && !((low l).length == 3 && low l == low l₀) then some true
  else if s == .C && isPre [true, true, true, false] r then
    if decide (l.length < 3) && isPre l [false, true, true] then some true
    else if isPre [false, true, true] l && safe? (r.drop 4) == none then some false
    else none
  else none

/-- Follow the machine from the known cells `l` (stored) and `r`, looking at further cells when they are needed, until it
arrives in a class or at an unsafe fork.  `l₀` is what the known stored cells were at the start. -/
def follow : Nat → Bool → St → List Bool → List Bool → List Bool → Bool
  | 0, _, _, _, _, _ => false
  | n + 1, first, s, l₀, l, r =>
    let left := fun (_ : Unit) => [false, true].all fun b => !clean (l₀ ++ [b]) || follow n first s (l₀ ++ [b]) (l ++ [b]) r
    let right := fun (_ : Unit) => [false, true].all fun b => follow n first s l₀ l (r ++ [b])
    if !first && arrived s l₀ l r then true
    else if isBad s l r then true
    else match ask first s l₀ l r with
    | some true => left ()
    | some false => right ()
    | none =>
      match r with
      | [] => right ()
      | a :: r' =>
        match tr s a with
        | none => false
        | some (w, true, t) => follow n false t l₀ (w :: l) r'
        | some (w, false, t) =>
          match l with
          | [] => left ()
          | b :: l' => follow n false t l₀ l' (b :: w :: r')

/-- In a class, with a clean stored side. -/
def Inv (c : Config) : Prop :=
  ∃ q ∈ classes, ∃ L R, c = view q.1 (app q.2.1 L) (app q.2.2 R) ∧ Clean (app q.2.1 L)

/-- From `c` the machine comes to an unsafe fork, or to a class (after a step, if `first`). -/
def Goes (first : Bool) (c : Config) : Prop :=
  (∃ n c', steps n c = some c' ∧ BadFork c') ∨ ∃ n c', steps n c = some c' ∧ Inv c' ∧ (first = true → 0 < n)

theorem Goes.step {first : Bool} {c c' : Config} (h : step c = some c') (g : Goes false c') : Goes first c := by
  have h1 : steps 1 c = some c' := steps_succ_of_step trans 0 h
  rcases g with ⟨n, d, e, b⟩ | ⟨n, d, e, i, _⟩
  · exact .inl ⟨1 + n, d, steps_seq trans h1 e, b⟩
  · exact .inr ⟨1 + n, d, steps_seq trans h1 e, i, fun _ => by omega⟩

theorem app_snoc (l : List Bool) (L : Tape) : app (l ++ [L 0]) (tail L) = app l L := by
  rw [← app_app]
  congr 1
  funext i
  cases i <;> rfl

theorem arrived_inv {s : St} {l₀ l r : List Bool} (h : arrived s l₀ l r = true) (L R : Tape)
    (hL : Clean (app l₀ L)) : Inv (view s (app l L) (app r R)) := by
  simp only [arrived, inClass, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at h
  obtain ⟨⟨q, hq, ⟨hs, h1⟩, h2⟩, ⟨h3, h4⟩, h5⟩ := h
  have e : l = l.take (l.length - 3) ++ low l := (List.take_append_drop _ _).symm
  have e₀ : l₀ = l₀.take (l₀.length - 3) ++ low l₀ := (List.take_append_drop _ _).symm
  have hc : Clean (app l L) := by
    rw [e₀, ← app_app, ← h4] at hL
    have hd := hL.drop
    generalize low l = t at e h3 hd
    match t, h3 with
    | [x, y, z], _ =>
      rw [e] at h5 ⊢
      exact clean_app _ h5 hd
  obtain ⟨p, hp⟩ := isPre_spec h1
  obtain ⟨p', hp'⟩ := isPre_spec h2
  refine ⟨q, hq, app p L, app p' R, ?_, ?_⟩
  · rw [app_app, app_app, ← hp, ← hp', hs]
  · rw [app_app, ← hp]; exact hc

theorem isBad_spec {s : St} {l r : List Bool} (h : isBad s l r = true) (L R : Tape) :
    BadFork (view s (app l L) (app r R)) := by
  simp only [isBad, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨rfl, h1⟩, h2⟩, h3⟩ := h
  obtain ⟨p, rfl⟩ := isPre_spec h1
  obtain ⟨p', rfl⟩ := isPre_spec h2
  exact ⟨app p L, app p' R, by rw [forkAt, app_app, app_app], not_safe h3 R⟩

theorem follow_sound : ∀ (n : Nat) (first : Bool) (s : St) (l₀ l r : List Bool), follow n first s l₀ l r = true →
    ∀ L R, Clean (app l₀ L) → Goes first (view s (app l L) (app r R))
  | 0, _, _, _, _, _, h => by cases h
  | n + 1, first, s, l₀, l, r, h => by
    intro L R hL
    have left : ([false, true].all fun b => !clean (l₀ ++ [b]) || follow n first s (l₀ ++ [b]) (l ++ [b]) r) = true →
        Goes first (view s (app l L) (app r R)) := by
      intro h
      have hb := List.all_eq_true.1 h (L 0) (by cases L 0 <;> simp)
      rw [← app_snoc l₀ L] at hL
      rw [hL.clean, Bool.not_true, Bool.false_or] at hb
      have g := follow_sound n _ _ _ _ _ hb (tail L) R hL
      rwa [app_snoc] at g
    have right : ([false, true].all fun b => follow n first s l₀ l (r ++ [b])) = true →
        Goes first (view s (app l L) (app r R)) := by
      intro h
      have hb := List.all_eq_true.1 h (R 0) (by cases R 0 <;> simp)
      have g := follow_sound n _ _ _ _ _ hb L (tail R) hL
      rwa [app_snoc] at g
    simp only [follow] at h
    split at h
    · rename_i ha
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at ha
      exact .inr ⟨0, _, rfl, arrived_inv ha.2 L R hL, fun hf => by rw [ha.1] at hf; cases hf⟩
    · split at h
      · rename_i hb
        exact .inl ⟨0, _, rfl, isBad_spec hb L R⟩
      · split at h
        · exact left h
        · exact right h
        · cases r with
          | nil => exact right h
          | cons a r' =>
            cases ht : tr s a with
            | none => simp [ht] at h
            | some x =>
              obtain ⟨w, d, t⟩ := x
              cases d with
              | true =>
                simp only [ht] at h
                exact .step (step_push ht (app l L) (app r' R)) (follow_sound n _ _ _ _ _ h L R hL)
              | false =>
                cases l with
                | nil => simp only [ht] at h; exact left h
                | cons b l' =>
                  simp only [ht] at h
                  exact .step (step_pop ht b (app l' L) (app r' R)) (follow_sound n _ _ _ _ _ h L R hL)

/-- The check of all classes, by the kernel. -/
theorem classes_ok : (classes.all fun q => follow 100 true q.1 q.2.1 q.2.1 q.2.2) = true := by decide +kernel

/-! ## The theorems -/

/-- **One round.**  From a class with a clean stored side the machine comes to an unsafe fork, or, after at least one
step, to a class with a clean stored side again. -/
theorem round {c : Config} (h : Inv c) : Goes true c := by
  obtain ⟨q, hq, L, R, rfl, hL⟩ := h
  exact follow_sound _ _ _ _ _ _ (List.all_eq_true.1 classes_ok q hq) L R hL

/-- From a class with a clean stored side, the machine never halts if it never comes to an unsafe fork.  Both sides of
the tape are arbitrary otherwise. -/
theorem never_halts_of_inv {c : Config} (h : Inv c) (hf : ∀ n c', steps n c = some c' → ¬ BadFork c') :
    ¬ Halts trans c := by
  refine not_halts_of_forall trans (forall_of_unbounded trans (fun m => ∃ d, steps m c = some d) (fun k => ?_)
    (fun _ hm => hm))
  have : ∃ m, k ≤ m ∧ ∃ d, steps m c = some d ∧ Inv d := by
    induction k with
    | zero => exact ⟨0, Nat.le_refl _, c, rfl, h⟩
    | succ k ih =>
      obtain ⟨m, hm, d, e, i⟩ := ih
      rcases round i with ⟨n, d', e', b⟩ | ⟨n, d', e', i', hn⟩
      · exact absurd b (hf _ _ (steps_seq trans e e'))
      · exact ⟨m + n, by have := hn rfl; omega, d', steps_seq trans e e', i'⟩
  obtain ⟨m, hm, d, e, _⟩ := this
  exact ⟨m, hm, d, e⟩

theorem clean_blank : Clean blank := fun _ => rfl

/-- After two steps from blank tape the machine is in a class. -/
theorem init_inv : ∃ m c, steps m init = some c ∧ Inv c := by
  refine ⟨2, view .C blank (app [false, true, true] blank), ?_, (.C, [false, false, false], []), by decide, blank, app [false, true, true] blank, ?_, ?_⟩
  · change some _ = some _
    congr 1
    simp only [view, Cfg.mk.injEq, and_true]
    constructor <;> funext i <;> rcases i with _ | _ | _ | i <;> rfl
  · exact congrArg (fun X => view .C X (app [false, true, true] blank))
      (show blank = app [false, false, false] blank by simp [cons_false_blank])
  · rw [show app [false, false, false] blank = blank by simp [cons_false_blank]]; exact clean_blank

/-- **If every fork of the run from blank tape is safe, the machine never halts.** -/
theorem never_halts_of_safe (h : ∀ n L R, steps n init = some (forkAt L R) → Safe R) : ¬ HaltsFromBlank := by
  obtain ⟨m, c, e, i⟩ := init_inv
  intro hh
  refine never_halts_of_inv i (fun n c' e' ⟨L, R, hc, hs⟩ => hs (h (m + n) L R ?_)) ((halts_iff_of_steps' trans e).1 hh)
  rw [← hc]
  exact steps_seq trans e e'

/-- **A halt needs an unsafe fork**: if the machine halts from blank tape, it is at an unsafe fork at some time. -/
theorem halt_needs_fork (h : HaltsFromBlank) : ∃ n c, steps n init = some c ∧ BadFork c := by
  refine Classical.byContradiction fun hn => never_halts_of_safe (fun n L R e => ?_) h
  exact Classical.byContradiction fun hs => hn ⟨n, _, e, L, R, rfl, hs⟩

end H112382.Fork
