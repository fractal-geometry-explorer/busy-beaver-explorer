import Machine
import TM.MapOrbit
import TM.RLE

/-!
# 1RB0LE_1LC0RD_0RA1LD_0LC1RA_1LF1LA_---1LA: the exact round map, for every m and every tail

A round starts at `S m T = 0^inf E> 1 00 1^m T 0^inf` (m the main run, T a finite word).  The way out turns the main
run into blocks `(011)^k`, k = m/3, and from there the round is a run of the machine on two finite words, `run`, over a
stack of k blocks:

* E or F entering the blocks runs through all of them, turns at the left end and comes back as `0 D>` (`bounce`);
* any other state only takes the nearest block off the stack;
* once `A> 1 0` has only blocks on its left, each block becomes four ones (`drain`) and the next round starts.

`round` is the resulting map `(m, T) -> (m', T')`, a program with no measured table in it.  Proved here:

* `round_spec`: the map says what the machine does, for every m and every T;
* `halts_iff`: the machine halts from blank tape if and only if the orbit of the map from (11, `0 1 1`) halts;
* `rounds_shift`, `fast_sound`: as long as the blocks last, the map sees only m mod 3, so 2^t rounds can be done on the
  low base-3 digits of m (`fast`);
* `no_halt_of_fast`: the running time that passing 2^t rounds gives.
-/

namespace H30875

open TM

/-! ## The map -/

/-- What the part of the round over the blocks comes to: a halt; no result in the given number of steps; the blocks have
run out and the tape is `L q> R`; or only `J` blocks are left of `A> 1 0 R`. -/
inductive Res where
  | halt | out
  | short (L R : List Bool) (q : St)
  | done (J : Nat) (R : List Bool)
  deriving DecidableEq, Repr

/-- The number of blocks a word (nearest cell first) consists of, if it consists of blocks. -/
def blk : List Bool → Option Nat
  | [] => some 0
  | true :: true :: false :: L => (blk L).map (· + 1)
  | _ => none

/-- The machine on two finite words over a stack of `k` blocks `011`: `L` the cells between the blocks and the head
(nearest first), `R` the cells from the head on. -/
def run : Nat → Nat → List Bool → List Bool → St → Res
  | 0, _, _, _, _ => .out
  | f + 1, k, L, R, q =>
    let b := R.headD false
    let R' := R.tail
    match q, b with
    | .A, false => run f k (true :: L) R' .B
    | .B, true => run f k (false :: L) R' .D
    | .C, false => run f k (false :: L) R' .A
    | .D, true => run f k (true :: L) R' .A
    | .F, false => .halt
    | .A, true =>
      if !R'.headD false && (blk L).isSome then .done (k + (blk L).getD 0) R'.tail else
      match L with
      | c :: L' => run f k L' (c :: false :: R') .E
      | [] => run f k [false] (false :: R') .D
    | .E, false => match L with
      | c :: L' => run f k L' (c :: true :: R') .F
      | [] => run f k [false] (true :: R') .D
    | .B, false => match L, k with
      | c :: L', k => run f k L' (c :: true :: R') .C
      | [], k + 1 => run f k [true, false] (true :: true :: R') .C
      | [], 0 => .short [] (true :: true :: R') .C
    | .C, true => match L, k with
      | c :: L', k => run f k L' (c :: true :: R') .D
      | [], k + 1 => run f k [true, false] (true :: true :: R') .D
      | [], 0 => .short [] (true :: true :: R') .D
    | .D, false => match L, k with
      | c :: L', k => run f k L' (c :: false :: R') .C
      | [], k + 1 => run f k [true, false] (true :: false :: R') .C
      | [], 0 => .short [] (true :: false :: R') .C
    | .E, true => match L, k with
      | c :: L', k => run f k L' (c :: true :: R') .A
      | [], k + 1 => run f k [true, false] (true :: true :: R') .A
      | [], 0 => .short [] (true :: true :: R') .A
    | .F, true => match L, k with
      | c :: L', k => run f k L' (c :: true :: R') .A
      | [], k + 1 => run f k [true, false] (true :: true :: R') .A
      | [], 0 => .short [] (true :: true :: R') .A

/-- `n` ones in front of a word. -/
def ones : Nat → List Bool → List Bool
  | 0, T => T
  | n + 1, T => true :: ones n T

/-- Split off the leading ones. -/
def strip : Nat → List Bool → Nat × List Bool
  | a, true :: R => strip (a + 1) R
  | a, R => (a, R)

/-- The outcome of one round or of several. -/
inductive Out where
  | halt | out
  | ok (m : Nat) (T : List Bool)
  deriving DecidableEq, Repr

/-- The start of a round with main run `m + a`, where `a` is the number of ones that lead `R`. -/
def okAt (m : Nat) (R : List Bool) : Out := .ok (m + (strip 0 R).1) (strip 0 R).2

/-- When the blocks have run out: the machine on a finite tape, until a round starts. -/
def lit : Nat → List Bool → List Bool → St → Out
  | 0, _, _, _ => .out
  | f + 1, L, R, q =>
    if q = .E ∧ L.all (!·) ∧ R.take 3 = [true, false, false] then okAt 0 (R.drop 3) else
    match trans q (R.headD false) with
    | none => .halt
    | some (w, .R, s) => lit f (w :: L) R.tail s
    | some (w, .L, s) => lit f L.tail (L.headD false :: w :: R.tail) s

/-- The part of a round over the blocks. -/
def middle (f m : Nat) (T : List Bool) : Res := run f (m / 3) [true, false, true, false] (ones (m % 3) T) .A

/-- **The round map**, with at most `f` steps in the middle part (and in the exceptional one). -/
def round (f m : Nat) (T : List Bool) : Out :=
  match middle f m T with
  | .halt => .halt
  | .out => .out
  | .done J R => okAt (4 * J) R
  | .short L R q => lit f L R q

/-- Go on from an outcome. -/
def Out.andThen : Out → (Nat → List Bool → Out) → Out
  | .ok m T, g => g m T
  | .halt, _ => .halt
  | .out, _ => .out

/-- `n` rounds, one after the other. -/
def rounds (f : Nat) : Nat → Nat → List Bool → Out
  | 0, m, T => .ok m T
  | n + 1, m, T => (round f m T).andThen (rounds f n)

/-! ## The map is what the machine does -/

/-- The start of a round: `0^inf E> 1 00 1^m T 0^inf`. -/
def S (m : Nat) (T : List Bool) : Config :=
  ⟨blank, cons true (cons false (cons false (rep m [true] (app T blank)))), .E⟩

/-- The blocks: `0^inf 1 (011)^k`, nearest cell first. -/
def B (k : Nat) : Tape := rep k [true, true, false] (cons true blank)

/-- The configurations `run` works on. -/
def I (k : Nat) (L R : List Bool) (q : St) : Config := ⟨app L (B k), app R blank, q⟩

theorem app_eta (R : List Bool) : app R blank = cons (R.headD false) (app R.tail blank) := by
  cases R with
  | nil => exact cons_false_blank.symm
  | cons a R => rfl

theorem B_rot (k : Nat) : B k = cons true (rep k [true, false, true] blank) :=
  (rep_rotate k [true] [true, false, true] [true, true, false] rfl blank).symm

theorem crossF (k : Nat) (L R : Tape) :
    steps (k * 3) ⟨rep k [true, false, true] L, cons true R, .F⟩ =
      some ⟨L, cons true (rep k [true, false, true] R), .F⟩ :=
  cross_l trans (u := [true]) (w := [true, false, true]) (v := [true, false, true]) (fun _ _ => rfl) k L R

theorem crossB (k : Nat) (L R : Tape) :
    steps (k * 3) ⟨L, rep k [true, true, false] R, .B⟩ = some ⟨rep k [true, true, false] L, R, .B⟩ :=
  cross_r trans (u := []) (w := [true, true, false]) (v := [true, true, false]) (fun _ _ => rfl) k L R

theorem bounceF (k : Nat) (R : Tape) :
    steps (k * 3 + (2 + (k * 3 + 1))) ⟨rep k [true, false, true] blank, cons true R, .F⟩ =
      some ⟨cons false (B k), R, .D⟩ := by
  have h2 : steps 2 ⟨blank, cons true (rep k [true, false, true] R), .F⟩ =
      some ⟨cons true blank, cons true (rep k [true, false, true] R), .B⟩ := rfl
  have e : cons true (rep k [true, false, true] R) = rep k [true, true, false] (cons true R) :=
    rep_rotate k [true] [true, false, true] [true, true, false] rfl R
  have h3 := crossB k (cons true blank) (cons true R)
  rw [← e] at h3
  exact steps_seq trans (crossF k blank R) (steps_seq trans h2 (steps_seq trans h3 rfl))

/-- E or F runs into the blocks from the right: it comes back as `0 D>`. -/
theorem bounce (k : Nat) (R : Tape) (q : St) (hq : q = .E ∨ q = .F) :
    ReachGe trans ⟨rep k [true, false, true] blank, cons true R, q⟩ ⟨cons false (B k), R, .D⟩ (6 * k + 1) := by
  refine ⟨k * 3 + (2 + (k * 3 + 1)), by omega, ?_⟩
  rcases hq with rfl | rfl
  · rw [← bounceF k R, show k * 3 + (2 + (k * 3 + 1)) = (k * 3 + (k * 3 + 2)) + 1 by omega]; rfl
  · exact bounceF k R

/-- One block becomes four ones. -/
theorem drain1 (k : Nat) (R : Tape) :
    ReachGe trans ⟨B (k + 1), cons true (cons false R), .A⟩ ⟨B k, cons true (cons false (rep 4 [true] R)), .A⟩ (6 * k + 6) := by
  have h1 : steps 1 ⟨B (k + 1), cons true (cons false R), .A⟩ =
      some ⟨rep (k + 1) [true, false, true] blank, cons true (cons false (cons false R)), .E⟩ := by rw [B_rot]; rfl
  have h2 := bounce (k + 1) (cons false (cons false R)) .E (Or.inl rfl)
  have h3 : steps 20 ⟨cons false (B (k + 1)), cons false (cons false R), .D⟩ =
      some ⟨B k, cons true (cons false (rep 4 [true] R)), .A⟩ := by
    rw [show B (k + 1) = app [true, true, false] (B k) from rfl, B_rot k]; rfl
  exact ((((ReachGe.of_steps trans h1).trans trans h2).trans trans (ReachGe.of_steps trans h3)).mono trans (by omega))

theorem drain (J : Nat) : ∀ R : Tape,
    ReachGe trans ⟨B J, cons true (cons false R), .A⟩ ⟨B 0, cons true (cons false (rep (4 * J) [true] R)), .A⟩ (3 * J ^ 2) := by
  induction J with
  | zero => intro R; exact ReachGe.refl trans _
  | succ J ih =>
    intro R
    have h := (drain1 J R).trans trans (ih (rep 4 [true] R))
    rw [← rep_add, show 4 * J + 4 = 4 * (J + 1) by omega] at h
    refine h.mono trans ?_
    have a : (J + 1) ^ 2 = J ^ 2 + 2 * J + 1 := by
      rw [Nat.pow_two, Nat.pow_two, Nat.add_mul, Nat.mul_add]; omega
    omega

/-- From `A> 1 0` at the blocks to the start of the next round. -/
theorem finish (J : Nat) (R : List Bool) :
    ReachGe trans (I J [] (true :: false :: R) .A)
      ⟨blank, cons true (cons false (cons false (rep (4 * J) [true] (app R blank)))), .E⟩ (3 * J ^ 2 + 1) :=
  (drain J (app R blank)).trans trans (ReachGe.of_steps trans (n := 1) rfl)

theorem Halts.of_reach {c c' : Config} {k : Nat} (h : ReachGe trans c c' k) (h' : TM.Halts trans c') :
    TM.Halts trans c := by
  obtain ⟨m, _, hm⟩ := h
  obtain ⟨n, d, hn, hd⟩ := h'
  exact ⟨m + n, d, steps_seq trans hm hn, hd⟩

/-- What a result of `run` started with `f` steps left says about the machine at `c`. -/
def Says (f : Nat) (c : Config) : Res → Prop
  | .halt => TM.Halts trans c
  | .out => ∃ d, steps f c = some d
  | .short L R q => ReachGe trans c ⟨app L blank, app R blank, q⟩ 1
  | .done J R => ReachGe trans c (I J [] (true :: false :: R) .A) 0

theorem Says.pre {f : Nat} {c c' : Config} {o : Res} (h : ReachGe trans c c' 1) (hs : Says f c' o) :
    Says (f + 1) c o := by
  cases o with
  | halt => exact Halts.of_reach h hs
  | out =>
    obtain ⟨d, hd⟩ := hs
    have := ReachGe.runs trans (h.trans trans (ReachGe.of_steps trans hd))
    rwa [Nat.add_comm] at this
  | short L R q => exact (h.trans trans hs).mono trans (by omega)
  | done J R => exact (h.trans trans hs).mono trans (by omega)

theorem blk_spec : ∀ (L : List Bool) (j k : Nat), blk L = some j → app L (B k) = B (k + j)
  | [], j, k, h => by cases h; rfl
  | true :: true :: false :: L, j, k, h => by
    rw [blk] at h
    cases hL : blk L with
    | none => rw [hL] at h; cases h
    | some i =>
      rw [hL] at h; cases h
      show app [true, true, false] (app L (B k)) = _
      rw [blk_spec L i k hL]; rfl
  | false :: _, _, _, h => by cases h
  | [true], _, _, h => by cases h
  | true :: false :: _, _, _, h => by cases h
  | [true, true], _, _, h => by cases h
  | true :: true :: true :: _, _, _, h => by cases h

theorem stop_spec {L R' : List Bool} (k : Nat) (h : (!R'.headD false && (blk L).isSome) = true) :
    (⟨app L (B k), cons true (app R' blank), .A⟩ : Config) =
      I (k + (blk L).getD 0) [] (true :: false :: R'.tail) .A := by
  rw [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 h.2
  rw [hj, blk_spec L j k hj, app_eta R', h.1]; rfl

theorem run_spec : ∀ f k L R q, Says f (I k L R q) (run f k L R q) := by
  intro f
  induction f with
  | zero => intro k L R q; exact ⟨_, rfl⟩
  | succ f ih =>
    intro k L R q
    have eI : I k L R q = ⟨app L (B k), cons (R.headD false) (app R.tail blank), q⟩ := by rw [I, app_eta]
    have one : ∀ {c c' : Config}, steps 1 c = some c' → ReachGe trans c c' 1 := fun h => ReachGe.of_steps trans h
    -- the head runs back into the blocks as E or F
    have bn : ∀ (w : Bool) (Q : List Bool) (q' : St) (c : Config), (q' = .E ∨ q' = .F) →
        steps 1 c = some ⟨rep k [true, false, true] blank, cons true (cons w (app Q blank)), q'⟩ →
        Says (f + 1) c (run f k [false] (w :: Q) .D) := by
      intro w Q q' c hq hc
      exact Says.pre (((one hc).trans trans (bounce k (cons w (app Q blank)) q' hq)).mono trans (by omega)) (ih k [false] (w :: Q) .D)
    rw [eI]
    unfold run
    generalize R.headD false = b
    generalize R.tail = R'
    cases q <;> cases b <;> simp only [] <;>
      first
        | exact Says.pre (one rfl) (ih k _ _ _)
        | exact ⟨0, _, rfl, rfl⟩
        | (cases L with
            | cons c L' => exact Says.pre (one rfl) (ih k L' _ _)
            | nil =>
              first
                | (cases k with
                    | zero => exact one rfl
                    | succ k => exact Says.pre (one rfl) (ih k _ _ _))
                | (rw [B_rot]; exact bn _ _ .F _ (Or.inr rfl) rfl))
        | (by_cases h : (!R'.headD false && (blk L).isSome) = true
           · rw [ite_eq_left h]
             exact ⟨0, Nat.le_refl _, congrArg some (stop_spec k h)⟩
           · rw [ite_eq_right h]
             cases L with
             | cons c L' => exact Says.pre (one rfl) (ih k L' _ _)
             | nil => rw [B_rot]; exact bn _ _ .E _ (Or.inl rfl) rfl)

theorem strip_spec : ∀ (R : List Bool) (a : Nat),
    rep a [true] (app R blank) = rep (strip a R).1 [true] (app (strip a R).2 blank)
  | [], _ => rfl
  | false :: _, _ => rfl
  | true :: R, a => by
    have := strip_spec R (a + 1)
    rw [strip, ← this]
    exact rep_app_comm a [true] _

theorem ones_app (r : Nat) (T : List Bool) : app (ones r T) blank = rep r [true] (app T blank) := by
  induction r with
  | zero => rfl
  | succ r ih => show cons true _ = _; rw [ih]; rfl

/-- What the outcome of a round says about the machine at `c`. -/
def SaysR (f : Nat) (c : Config) : Out → Prop
  | .halt => TM.Halts trans c
  | .out => ∃ d, steps f c = some d
  | .ok m T => ReachGe trans c (S m T) 0

theorem SaysR.pre {f k : Nat} {c c' : Config} {o : Out} (h : ReachGe trans c c' k) (hs : SaysR f c' o) :
    SaysR (f + k) c o := by
  cases o with
  | halt => exact Halts.of_reach h hs
  | out =>
    obtain ⟨d, hd⟩ := hs
    have := ReachGe.runs trans (h.trans trans (ReachGe.of_steps trans hd))
    rwa [Nat.add_comm] at this
  | ok m T => exact (h.trans trans hs).mono trans (by omega)

theorem okAt_spec (f m : Nat) (R : List Bool) :
    SaysR f ⟨blank, cons true (cons false (cons false (rep m [true] (app R blank)))), .E⟩ (okAt m R) := by
  have e := strip_spec R 0
  refine ⟨0, Nat.le_refl _, ?_⟩
  rw [S, rep_add, ← e]; rfl

theorem all_false {L : List Bool} (h : L.all (!·) = true) : app L blank = blank := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨ha, hL⟩ := h
    cases a with
    | true => cases ha
    | false => rw [app_cons, ih hL]; exact cons_false_blank

theorem lit_spec : ∀ f L R q, SaysR f ⟨app L blank, app R blank, q⟩ (lit f L R q) := by
  intro f
  induction f with
  | zero => intro L R q; exact ⟨_, rfl⟩
  | succ f ih =>
    intro L R q
    rw [lit]
    split
    · rename_i h
      obtain ⟨rfl, hL, hR⟩ := h
      rw [all_false hL]
      have e : R = true :: false :: false :: R.drop 3 := by
        have := List.take_append_drop 3 R
        rw [hR] at this
        exact this.symm
      have h := okAt_spec (f + 1) 0 (R.drop 3)
      rw [show app R blank = app (true :: false :: false :: R.drop 3) blank from congrArg (app · blank) e]
      exact h
    · rw [app_eta R]
      generalize R.headD false = b
      generalize R.tail = R'
      split
      · rename_i h
        exact ⟨0, _, rfl, by simp only [TM.step, cons_zero]; rw [h]⟩
      · rename_i w s h
        exact SaysR.pre (ReachGe.of_steps trans (n := 1) (by
          simp only [TM.steps, TM.step, cons_zero]; rw [h]; rfl)) (ih (w :: L) R' s)
      · rename_i w s h
        refine SaysR.pre (ReachGe.of_steps trans (n := 1) ?_) (ih L.tail (L.headD false :: w :: R') s)
        rw [app_eta L]
        simp only [TM.steps, TM.step, cons_zero]; rw [h]; rfl

/-- The way out: the main run becomes blocks. -/
theorem to_middle (m : Nat) (T : List Bool) :
    ReachGe trans (S m T) (I (m / 3) [true, false, true, false] (ones (m % 3) T) .A) 1 := by
  have h1 : steps 19 (S m T) = some ⟨app [true, false, true, false] (cons true blank), rep m [true] (app T blank), .A⟩ := by
    rw [show (cons true blank : Tape) = cons true (cons false blank) by rw [cons_false_blank]]; rfl
  have e : rep m [true] (app T blank) = rep (m / 3) [true, true, true] (rep (m % 3) [true] (app T blank)) := by
    rw [ones_three, ← rep_add, Nat.div_add_mod]
  rw [e] at h1
  have h2 := cross_r trans (s := 9) (q := .A) (u := [true, false, true, false]) (w := [true, true, true])
    (v := [true, true, false]) (fun _ _ => rfl) (m / 3) (cons true blank) (rep (m % 3) [true] (app T blank))
  rw [I, ones_app]
  exact ⟨_, by omega, steps_seq trans h1 h2⟩

/-- **One round.**  For every main run `m` and every tail `T` the map says what the machine does: it halts, or it
reaches the start of the next round, with the main run and the tail the map gives. -/
theorem round_spec (f m : Nat) (T : List Bool) : SaysR (f + 1) (S m T) (round f m T) := by
  refine SaysR.pre (to_middle m T) ?_
  have h := run_spec f (m / 3) [true, false, true, false] (ones (m % 3) T) .A
  rw [round, middle]
  revert h
  cases run f (m / 3) [true, false, true, false] (ones (m % 3) T) .A with
  | halt => exact id
  | out => exact id
  | short L R q => exact fun h => SaysR.pre (h.mono trans (Nat.zero_le _)) (lit_spec f L R q)
  | done J R => exact fun h => SaysR.pre ((h.trans trans (finish J R)).mono trans (Nat.zero_le _)) (okAt_spec f (4 * J) R)

theorem round_pos {f m m' : Nat} {T T' : List Bool} (h : round f m T = .ok m' T') :
    ReachGe trans (S m T) (S m' T') 1 := by
  have h1 := run_spec f (m / 3) [true, false, true, false] (ones (m % 3) T) .A
  rw [round, middle] at h
  revert h1 h
  cases run f (m / 3) [true, false, true, false] (ones (m % 3) T) .A with
  | halt => intro h h1; cases h
  | out => intro h h1; cases h
  | short L R q =>
    intro h h1
    have h2 := lit_spec f L R q
    change lit f L R q = _ at h; rw [h] at h2
    exact (((to_middle m T).trans trans h1).trans trans h2).mono trans (by omega)
  | done J R =>
    intro h h1
    have h2 := okAt_spec f (4 * J) R
    change okAt (4 * J) R = _ at h; rw [h] at h2
    exact (((to_middle m T).trans trans (h1.trans trans (finish J R))).trans trans h2).mono trans (by omega)

theorem rounds_spec (f : Nat) : ∀ n m T, match rounds f n m T with
    | .halt => TM.Halts trans (S m T)
    | .out => True
    | .ok m' T' => ReachGe trans (S m T) (S m' T') n := by
  intro n
  induction n with
  | zero => intro m T; exact ReachGe.refl trans _
  | succ n ih =>
    intro m T
    have h := round_spec f m T
    rw [rounds]
    cases hr : round f m T with
    | halt => rw [hr] at h; exact h
    | out => exact trivial
    | ok m₁ T₁ =>
      have h₁ := round_pos hr
      have h₂ := ih m₁ T₁
      show match rounds f n m₁ T₁ with
        | .halt => TM.Halts trans (S m T)
        | .out => True
        | .ok m' T' => ReachGe trans (S m T) (S m' T') (n + 1)
      revert h₂
      cases rounds f n m₁ T₁ with
      | halt => exact fun h₂ => Halts.of_reach h₁ h₂
      | out => exact id
      | ok m' T' => exact fun h₂ => (h₁.trans trans h₂).mono trans (by omega)

/-! ## The exact halting condition -/

/-- The tail of the first round of the run from blank tape (its main run is 11). -/
def T₀ : List Bool := [false, true, true]

theorem blank_start : steps 213 init = some (S 11 T₀) :=
  blank_reaches trans (n := 213)
    (c := ⟨[], true :: false :: false :: (List.replicate 11 true ++ T₀), .E⟩) (by decide +kernel)

/-- A configuration that halts within `N` steps halts in the map as well, in at most `N + 1` rounds. -/
theorem halts_rounds : ∀ N m T, (∀ d, steps N (S m T) ≠ some d) → ∃ n, rounds N n m T = .halt := by
  intro N
  suffices h : ∀ M, M ≤ N → ∀ m T, (∀ d, steps M (S m T) ≠ some d) → ∃ n, rounds N n m T = .halt from
    h N (Nat.le_refl _)
  intro M
  induction M with
  | zero => intro _ m T h; exact absurd rfl (h _)
  | succ M ih =>
    intro hM m T h
    have hs := round_spec N m T
    cases hp : round N m T with
    | halt => exact ⟨1, by rw [rounds, hp]; rfl⟩
    | out =>
      rw [hp] at hs
      obtain ⟨d, hd⟩ := hs
      obtain ⟨d', hd'⟩ := steps_le trans (show steps (M + 1 + (N - M)) (S m T) = some d by
        rw [show M + 1 + (N - M) = N + 1 by omega]; exact hd)
      exact absurd hd' (h d')
    | ok m₁ T₁ =>
      have h₁ := round_pos hp
      obtain ⟨n, hn⟩ := ih (by omega) m₁ T₁ (by
        intro d hd
        obtain ⟨d', hd'⟩ := ReachGe.runs trans (h₁.trans trans (ReachGe.of_steps trans hd))
        exact h d' (by rw [Nat.add_comm]; exact hd'))
      exact ⟨n + 1, by rw [rounds, hp]; exact hn⟩

/-- **Exact halting condition.**  The machine halts from blank tape if and only if some number of rounds of the map,
from main run 11 and tail `0 1 1`, ends in a halt. -/
theorem halts_iff : HaltsFromBlank ↔ ∃ f n, rounds f n 11 T₀ = .halt := by
  constructor
  · rintro ⟨N, c, hN, hc⟩
    refine ⟨N + 1, halts_rounds (N + 1) 11 T₀ ?_⟩
    intro d hd
    have h1 : steps (N + (213 + 1)) init = none := steps_halt trans hN hc 213
    rw [show N + (213 + 1) = 213 + (N + 1) by omega] at h1
    cases h1.symm.trans (steps_seq trans blank_start hd)
  · rintro ⟨f, n, h⟩
    have hs := rounds_spec f n 11 T₀
    rw [h] at hs
    exact Halts.of_reach (ReachGe.of_steps trans blank_start) hs

/-! ## Many rounds at once -/

/-- As long as the blocks last, more blocks change nothing. -/
theorem run_shift (H : Nat) : ∀ f k L R q J R', run f k L R q = .done J R' → run f (k + H) L R q = .done (J + H) R' := by
  intro f
  induction f with
  | zero => intro k L R q J R' h; cases h
  | succ f ih =>
    intro k L R q J R'
    unfold run
    generalize R.headD false = b
    generalize R.tail = Q
    cases q <;> cases b <;> simp only [] <;>
      first
        | exact ih k _ _ _ J R'
        | (intro h; cases h; done)
        | (cases L with
            | cons c L' => exact ih k L' _ _ J R'
            | nil =>
              first
                | (cases k with
                    | zero => intro h; cases h; done
                    | succ k => rw [Nat.succ_add]; exact ih k _ _ _ J R')
                | exact ih k _ _ _ J R')
        | (by_cases h : (!Q.headD false && (blk L).isSome) = true
           · rw [ite_eq_left h, ite_eq_left h]
             intro e; cases e; congr 1; omega
           · rw [ite_eq_right h, ite_eq_right h]
             cases L with
             | cons c L' => exact ih k L' _ _ J R'
             | nil => exact ih k _ _ _ J R')

/-- A round in which the blocks last; `.out` if they do not. -/
def core (f m : Nat) (T : List Bool) : Out :=
  match middle f m T with
  | .done J R => okAt (4 * J) R
  | _ => .out

theorem core_round {f m : Nat} {T : List Bool} {m' T'} (h : core f m T = .ok m' T') : round f m T = .ok m' T' := by
  rw [core] at h; rw [round]
  revert h
  cases middle f m T with
  | done J R => exact id
  | halt => intro h; cases h
  | out => intro h; cases h
  | short L R q => intro h; cases h

theorem core_shift {f m : Nat} {T : List Bool} {m' T'} (H : Nat) (h : core f m T = .ok m' T') :
    core f (m + 3 * H) T = .ok (m' + 4 * H) T' := by
  rw [core, middle] at h
  rw [core, middle, show (m + 3 * H) % 3 = m % 3 by omega, show (m + 3 * H) / 3 = m / 3 + H by omega]
  cases hr : run f (m / 3) [true, false, true, false] (ones (m % 3) T) .A with
  | done J R =>
    rw [run_shift H _ _ _ _ _ _ _ hr]
    rw [hr] at h
    show okAt (4 * (J + H)) R = _
    change okAt (4 * J) R = _ at h
    rw [okAt] at h ⊢
    injection h with h1 h2
    rw [h2, ← h1]; congr 1; omega
  | halt => rw [hr] at h; cases h
  | out => rw [hr] at h; cases h
  | short L R q => rw [hr] at h; cases h

/-- `n` rounds in all of which the blocks last. -/
def cores (f : Nat) : Nat → Nat → List Bool → Out
  | 0, m, T => .ok m T
  | n + 1, m, T => (core f m T).andThen (cores f n)

theorem Out.andThen_ok {o : Out} {g : Nat → List Bool → Out} {m' T'} (h : o.andThen g = .ok m' T') :
    ∃ m T, o = .ok m T ∧ g m T = .ok m' T' := by
  cases o with
  | ok m T => exact ⟨m, T, rfl, h⟩
  | halt => cases h
  | out => cases h

theorem cores_rounds (f : Nat) : ∀ n m T m' T', cores f n m T = .ok m' T' → rounds f n m T = .ok m' T' := by
  intro n
  induction n with
  | zero => intro m T m' T' h; exact h
  | succ n ih =>
    intro m T m' T' h
    obtain ⟨m₁, T₁, h₁, h₂⟩ := Out.andThen_ok h
    rw [rounds, core_round h₁]
    exact ih _ _ _ _ h₂

/-- **`s` rounds see only m mod 3^s**, as long as the blocks last. -/
theorem cores_shift (f : Nat) : ∀ s m H T m' T', cores f s m T = .ok m' T' →
    cores f s (m + 3 ^ s * H) T = .ok (m' + 4 ^ s * H) T' := by
  intro s
  induction s with
  | zero =>
    intro m H T m' T' h
    injection h with h1 h2
    subst h1; subst h2; rfl
  | succ s ih =>
    intro m H T m' T' h
    obtain ⟨m₁, T₁, h₁, h₂⟩ := Out.andThen_ok h
    have h3 := core_shift (3 ^ s * H) h₁
    have h4 := ih m₁ (4 * H) T₁ m' T' h₂
    rw [cores, show 3 ^ (s + 1) * H = 3 * (3 ^ s * H) by rw [Nat.pow_succ, Nat.mul_comm (3 ^ s) 3, Nat.mul_assoc], h3]
    show cores f s (m₁ + 4 * (3 ^ s * H)) T₁ = _
    rw [show 4 * (3 ^ s * H) = 3 ^ s * (4 * H) from Nat.mul_left_comm _ _ _, h4, Nat.pow_succ, Nat.mul_assoc]

theorem cores_add {f a b m : Nat} {T : List Bool} {m₁ T₁ m' T'} (h₁ : cores f a m T = .ok m₁ T₁)
    (h₂ : cores f b m₁ T₁ = .ok m' T') : cores f (a + b) m T = .ok m' T' := by
  induction a generalizing m T with
  | zero => injection h₁ with e1 e2; subst e1; subst e2; rw [Nat.zero_add]; exact h₂
  | succ a ih =>
    obtain ⟨m₂, T₂, h3, h4⟩ := Out.andThen_ok h₁
    rw [show a + 1 + b = (a + b) + 1 by omega, cores, h3]
    exact ih h4

/-- Do `g` (which makes `s` rounds) on the low base-3 digits of the main run, and put the high digits back on. -/
def low (g : Nat → List Bool → Out) (s m : Nat) (T : List Bool) : Out :=
  let p := 3 ^ (s + 9)
  if m < 2 * p then g m T else
    let h := m / p - 1
    match g (m - p * h) T with
    | .ok m' T' => .ok (m' + 4 ^ s * (19683 * h)) T'
    | o => o

/-- `2^t` rounds, by halving. -/
def fast (f : Nat) : Nat → Nat → List Bool → Out
  | 0, m, T => core f m T
  | t + 1, m, T => (low (fast f t) (2 ^ t) m T).andThen (low (fast f t) (2 ^ t))

theorem low_sound {f s : Nat} {g : Nat → List Bool → Out}
    (hg : ∀ m T m' T', g m T = .ok m' T' → cores f s m T = .ok m' T') {m : Nat} {T : List Bool} {m' T'}
    (h : low g s m T = .ok m' T') : cores f s m T = .ok m' T' := by
  simp only [low] at h
  split at h
  · exact hg _ _ _ _ h
  · rename_i hm
    have hle : 3 ^ (s + 9) * (m / 3 ^ (s + 9) - 1) ≤ m :=
      Nat.le_trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) (Nat.mul_div_le _ _)
    generalize hh : m / 3 ^ (s + 9) - 1 = u at h hle
    split at h
    · rename_i m₁ T₁ h₁
      injection h with e1 e2
      subst e1; subst e2
      have k := cores_shift f s _ (19683 * u) _ _ _ (hg _ _ _ _ h₁)
      rw [← Nat.mul_assoc, show 3 ^ s * 19683 = 3 ^ (s + 9) by rw [Nat.pow_add], Nat.sub_add_cancel hle] at k
      exact k
    · rename_i o hne
      exact absurd h (hne _ _)

/-- **The fast form makes `2^t` rounds.** -/
theorem fast_sound (f t : Nat) : ∀ m T m' T', fast f t m T = .ok m' T' → cores f (2 ^ t) m T = .ok m' T' := by
  induction t with
  | zero =>
    intro m T m' T' h
    show (core f m T).andThen (cores f 0) = _
    rw [show core f m T = .ok m' T' from h]; rfl
  | succ t ih =>
    intro m T m' T' h
    obtain ⟨m₁, T₁, h₁, h₂⟩ := Out.andThen_ok h
    rw [show 2 ^ (t + 1) = 2 ^ t + 2 ^ t by rw [Nat.pow_succ]; omega]
    exact cores_add (low_sound ih h₁) (low_sound ih h₂)

/-- Passing `2^t` rounds gives a floor on the running time: the last part of the round after them, with `J` blocks,
takes `3 J^2` steps. -/
def passes (f t N : Nat) : Bool :=
  match fast f t 11 T₀ with
  | .ok m T => match middle f m T with
    | .done J _ => decide (N ≤ 3 * J ^ 2)
    | _ => false
  | _ => false

theorem no_halt_of_fast {f t N : Nat} (h : passes f t N = true) : ∃ c, steps N init = some c := by
  rw [passes] at h
  cases hf : fast f t 11 T₀ with
  | halt => rw [hf] at h; cases h
  | out => rw [hf] at h; cases h
  | ok m T =>
    rw [hf] at h
    simp only [] at h
    have h₁ := rounds_spec f (2 ^ t) 11 T₀
    rw [cores_rounds f _ _ _ _ _ (fast_sound f t _ _ _ _ hf)] at h₁
    have h₂ := run_spec f (m / 3) [true, false, true, false] (ones (m % 3) T) .A
    rw [middle] at h
    revert h h₂
    cases run f (m / 3) [true, false, true, false] (ones (m % 3) T) .A with
    | halt => intro h; cases h
    | out => intro h; cases h
    | short L R q => intro h; cases h
    | done J R =>
      intro h h₂
      have hN : N ≤ 3 * J ^ 2 := of_decide_eq_true h
      exact ReachGe.runs trans ((((ReachGe.of_steps trans blank_start).trans trans h₁).trans trans
        (((to_middle m T).trans trans h₂).trans trans (finish J R))).mono trans (by generalize 2 ^ t = u; omega))

/-- 256 rounds of the run from blank tape, by Lean's kernel alone. -/
theorem no_halt_256_rounds : ∃ c, steps (10 ^ 60) init = some c :=
  no_halt_of_fast (f := 10000) (t := 8) (by decide +kernel)


end H30875
