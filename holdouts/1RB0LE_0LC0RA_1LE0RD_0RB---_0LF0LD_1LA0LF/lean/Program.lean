import Total

/-! # The rounds as a program on words

`Tokens.lean` gives the token rules `TV`, one visit at a time.  Here a round is worked out in one pass over the tape, with the
number `n` of visits that arrive at a word carried along: a doubler `L` turns it into `2 n`, a digit into `n / 2` or
`(n + 1) / 2`, and the defect has a few rules of its own.

* `TVc k c w w'`: the visit `TV k w w'`, with a number `c` of steps that it takes at least (one per rule).
* `run`: the program.  The tape is a list of blocks (`B`): `k` doublers, or `l` digits as one number, so that one shift or one
  addition handles a whole block.  It fails where a defect gets no visit; that does not happen from round 9 on in the rounds
  followed.  It also gives the largest number of visits that it has seen.
* `run_sound`: what it returns is right, and at least that many steps are needed.
* `rounds`: `k` rounds in a row.

Nothing here is about one machine: the twin 1RB0LF_1LC1RC_0RA0LD_0LE1RE_0RF0LC_1RC--- uses it too.
-/

namespace P36869

open Z36869

/-- The token rules with a lower bound for the steps. -/
inductive TVc : TK → Nat → List T → List T → Prop
  | aL {w a b c d} : TVc .A c w a → TVc .A d a b → TVc .A (c + d) (.L :: w) (.L :: b)
  | aO (w) : TVc .A 1 (.O :: w) (.I :: w)
  | aI {w a c} : TVc .A c w a → TVc .A c (.I :: w) (.O :: a)
  | aNil : TVc .A 1 [] [.I]
  | axO (w) : TVc .A 1 (.x :: .O :: w) (.O :: .x :: w)
  | axI {w e c} : TVc .Eh c w e → TVc .A c (.x :: .I :: w) (.L :: .O :: e)
  | axL {w a b c d} : TVc .A c (.x :: w) a → TVc .A d a b → TVc .A (c + d) (.x :: .L :: w) (.L :: b)
  | a1 {w e c} : TVc .Eh c w e → TVc .A c (.one :: w) (.O :: e)
  | axEnd {r c} : TVc .A c [.I] r → TVc .A c [.x] r
  | hL {w e c} : TVc .Eh c w e → TVc .Eh c (.L :: w) (.L :: e)
  | hO (w) : TVc .Eh 1 (.O :: w) (.one :: w)
  | hI {w e c} : TVc .E0 c w e → TVc .Eh c (.I :: w) e
  | hNil : TVc .Eh 1 [] [.I]
  | oO (w) : TVc .E0 1 (.O :: w) (.L :: w)
  | oL {w a c} : TVc .A c (.x :: w) a → TVc .E0 c (.L :: w) (.O :: a)
  | oI (w) : TVc .E0 1 (.I :: w) (.O :: .one :: w)
  | oNil : TVc .E0 1 [] [.L]

theorem TVc.pos {k c w w'} (h : TVc k c w w') : 1 ≤ c := by induction h <;> omega

/-- `n` visits of A in a row, in at least `c` steps. -/
inductive Vs : Nat → Nat → List T → List T → Prop
  | zero (w) : Vs 0 0 w w
  | succ {n c d w a r} : TVc .A c w a → Vs n d a r → Vs (n + 1) (c + d) w r

theorem Vs.one {c w a} (h : TVc .A c w a) : Vs 1 c w a := .succ h (.zero a)

theorem Vs.inv {n c w r} (h : Vs (n + 1) c w r) : ∃ a d e, TVc .A d w a ∧ Vs n e a r ∧ c = d + e := by
  cases h with | succ h1 h2 => exact ⟨_, _, _, h1, h2, rfl⟩

theorem Vs.ge {n c w r} (h : Vs n c w r) : n ≤ c := by
  induction h with
  | zero => omega
  | succ h _ ih => have := h.pos; omega

/-- Two times `n` visits behind an `L` are `n` visits in front of it. -/
theorem Vs.L : ∀ n {r q c}, Vs (2 * n) c r q → Vs n c (.L :: r) (.L :: q)
  | 0, _, _, _, h => by cases h; exact .zero _
  | n + 1, r, q, c, h => by
    obtain ⟨a, d, e, h1, g, rfl⟩ := Vs.inv (show Vs (2 * n + 1 + 1) c r q from h)
    obtain ⟨b, d', e', h2, g', rfl⟩ := g.inv
    exact Nat.add_assoc .. ▸ .succ (.aL h1 h2) (Vs.L n g')

def dig (n : Nat) : T := match n with | 0 => .O | _ => .I

theorem Vs.O : ∀ j {r q c}, Vs j c r q →
    (∃ d, c ≤ d ∧ Vs (2 * j) d (.O :: r) (.O :: q)) ∧ (∃ d, c ≤ d ∧ Vs (2 * j + 1) d (.O :: r) (.I :: q))
  | 0, _, _, _, h => by cases h; exact ⟨⟨_, Nat.le_refl _, .zero _⟩, ⟨_, Nat.zero_le _, .one (.aO _)⟩⟩
  | j + 1, r, q, c, h => by
    obtain ⟨a, d, e, h1, g, rfl⟩ := h.inv
    obtain ⟨⟨x, hx, h2⟩, ⟨y, hy, h3⟩⟩ := Vs.O j g
    exact ⟨⟨_, by omega, .succ (.aO r) (.succ (.aI h1) h2)⟩, ⟨_, by omega, .succ (.aO r) (.succ (.aI h1) h3)⟩⟩

theorem Vs.d {n r q c} (h : Vs (n / 2) c r q) : ∃ d, c ≤ d ∧ Vs n d (.O :: r) (dig (n % 2) :: q) := by
  obtain ⟨h1, h2⟩ := Vs.O (n / 2) h
  rcases Nat.mod_two_eq_zero_or_one n with e | e
  · rw [show 2 * (n / 2) = n by omega] at h1; rw [e]; exact h1
  · rw [show 2 * (n / 2) + 1 = n by omega] at h2; rw [e]; exact h2

theorem Vs.i {n r q c} (h : Vs ((n + 1) / 2) c r q) : ∃ d, c ≤ d ∧ Vs n d (.I :: r) (dig ((n + 1) % 2) :: q) := by
  cases n with
  | zero => cases h; exact ⟨0, Nat.le_refl _, .zero _⟩
  | succ n =>
    rw [show (n + 1 + 1) / 2 = n / 2 + 1 by omega] at h
    obtain ⟨a, d, e, h1, g, rfl⟩ := h.inv
    obtain ⟨x, hx, h2⟩ := Vs.d g
    exact ⟨d + x, by omega, by rw [show (n + 1 + 1) % 2 = n % 2 by omega]; exact .succ (.aI h1) h2⟩

/-- The blank end is an endless row of digits 0. -/
theorem Vs.nil {n q c} (hn : 1 ≤ n) (h : Vs (n / 2) c [] q) : ∃ d, c ≤ d ∧ Vs n d [] (dig (n % 2) :: q) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨d, l, g⟩ := Vs.i h
  exact ⟨1 + d, by omega, .succ .aNil g⟩

/-! ## Blocks -/

/-- `k` doublers, or the `l` lowest binary digits of `v`, lowest first. -/
inductive B | L (k : Nat) | D (l v : Nat)
  deriving Repr

def digs : Nat → Nat → List T
  | 0, _ => []
  | l + 1, v => dig (v % 2) :: digs l (v / 2)

def fl : B → List T
  | .L k => List.replicate k .L
  | .D l v => digs l v

def flat (w : List B) : List T := w.flatMap fl

/-- The words of a list of blocks that is kept backwards. -/
def back (acc : List B) : List T := flat acc.reverse

theorem back_cons (b acc) : back (b :: acc) = back acc ++ fl b := by simp [back, flat]

theorem digs_app : ∀ l m u v, u < 2 ^ l → digs l u ++ digs m v = digs (l + m) (u + v * 2 ^ l)
  | 0, m, u, v, h => by simp at h; simp [h, digs]
  | l + 1, m, u, v, h => by
    have e : u + v * 2 ^ (l + 1) = u + 2 * (v * 2 ^ l) := by rw [Nat.pow_succ]; grind
    rw [show l + 1 + m = l + m + 1 by omega, digs, digs, e, List.cons_append,
      digs_app l m (u / 2) v (by rw [Nat.pow_succ] at h; omega)]
    congr 2 <;> omega

/-- Put a block behind the others; it is joined to the last one if that is of the same kind. -/
def push : B → List B → List B
  | .L k, .L j :: acc => .L (j + k) :: acc
  | .D m v, .D l u :: acc => if u >>> l = 0 then .D (l + m) (u + v <<< l) :: acc else .D m v :: .D l u :: acc
  | b, acc => b :: acc

theorem lt_of_shift {u l : Nat} (h : u >>> l = 0) : u < 2 ^ l := by
  rw [Nat.shiftRight_eq_div_pow] at h
  exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos l)).1 h

theorem back_push (b acc) : back (push b acc) = back acc ++ fl b := by
  unfold push
  split
  · simp only [back_cons, fl, List.append_assoc, List.replicate_append_replicate]
  · split
    · rename_i h
      simp only [back_cons, fl, List.append_assoc]
      rw [digs_app _ _ _ _ (lt_of_shift h), Nat.shiftLeft_eq]
    · exact back_cons ..
  · exact back_cons ..

/-- Put the rest of the tape behind the blocks `acc`. -/
def close (acc : List B) : List B → List B
  | [] => acc.reverse
  | b :: w => (push b acc).reverseAux w

theorem flat_close (acc w) : flat (close acc w) = back acc ++ flat w := by
  cases w with
  | nil => simp [close, back, flat]
  | cons b w =>
    have h := back_push b acc
    simp only [back, flat] at h ⊢
    simp [close, List.reverseAux_eq, h]

/-- The first word of the tape, and the rest. -/
def pop : List B → Option (T × List B)
  | [] => none
  | .L 0 :: w => pop w
  | .L (k + 1) :: w => some (.L, .L k :: w)
  | .D 0 _ :: w => pop w
  | .D (l + 1) v :: w => some (dig (v % 2), .D l (v / 2) :: w)

theorem pop_none : ∀ {w}, pop w = none → flat w = []
  | [], _ => rfl
  | .L 0 :: w, h => pop_none (w := w) h
  | .D 0 _ :: w, h => pop_none (w := w) h

theorem pop_some : ∀ {w t r}, pop w = some (t, r) → flat w = t :: flat r
  | .L 0 :: w, _, _, h => pop_some (w := w) h
  | .L (k + 1) :: w, _, _, h => by cases h; simp [flat, fl, List.replicate_succ]
  | .D 0 _ :: w, _, _, h => pop_some (w := w) h
  | .D (l + 1) v :: w, _, _, h => by cases h; simp [flat, fl, digs]

/-! ## Visits through a block -/

theorem Vs.Lk : ∀ k {n c r q}, Vs (n * 2 ^ k) c r q → Vs n c (List.replicate k .L ++ r) (List.replicate k .L ++ q)
  | 0, _, _, _, _, h => by simpa using h
  | k + 1, n, _, _, _, h => by
    refine Vs.L n (Vs.Lk k ?_)
    rwa [show 2 * n * 2 ^ k = n * 2 ^ (k + 1) by rw [Nat.pow_succ]; grind]

theorem Vs.D : ∀ l {v n c r q}, v < 2 ^ l → Vs ((v + n) / 2 ^ l) c r q →
    ∃ d, c ≤ d ∧ Vs n d (digs l v ++ r) (digs l ((v + n) % 2 ^ l) ++ q)
  | 0, v, n, c, r, q, hv, h => by
    simp at hv; subst hv
    exact ⟨c, Nat.le_refl _, by simpa [digs] using h⟩
  | l + 1, v, n, c, r, q, hv, h => by
    rw [Nat.pow_succ] at hv
    have e1 : (v + n) / 2 ^ (l + 1) = (v + n) / 2 / 2 ^ l := by
      rw [Nat.pow_succ, Nat.mul_comm, Nat.div_div_eq_div_mul]
    have e2 : (v + n) % 2 ^ (l + 1) % 2 = (v + n) % 2 := by
      rw [Nat.pow_succ, Nat.mul_comm]; exact Nat.mod_mul_right_mod ..
    have e3 : (v + n) % 2 ^ (l + 1) / 2 = (v + n) / 2 % 2 ^ l := by
      rw [Nat.pow_succ, Nat.mul_comm]; exact Nat.mod_mul_right_div_self ..
    simp only [digs, e2, e3, List.cons_append]
    rw [e1] at h
    rcases Nat.mod_two_eq_zero_or_one v with e | e
    · rw [show (v + n) / 2 = v / 2 + n / 2 by omega] at h ⊢
      obtain ⟨d, l1, g⟩ := Vs.D l (by omega) h
      obtain ⟨d', l2, g⟩ := Vs.d g
      exact ⟨d', by omega, by rw [e, show (v + n) % 2 = n % 2 by omega]; exact g⟩
    · rw [show (v + n) / 2 = v / 2 + (n + 1) / 2 by omega] at h ⊢
      obtain ⟨d, l1, g⟩ := Vs.D l (by omega) h
      obtain ⟨d', l2, g⟩ := Vs.i g
      exact ⟨d', by omega, by rw [e, show (v + n) % 2 = (n + 1) % 2 by omega]; exact g⟩

/-- The defect `x` goes through `k` doublers if visits arrive. -/
theorem Vs.xL {n c r q} (h : Vs (2 * (n + 1)) c (.x :: r) q) : Vs (n + 1) c (.x :: .L :: r) (.L :: q) := by
  obtain ⟨a, d1, d2, h1, g1, rfl⟩ := Vs.inv (show Vs (2 * n + 1 + 1) c _ q from h)
  obtain ⟨b, d3, d4, h2, g2, rfl⟩ := g1.inv
  exact Nat.add_assoc .. ▸ .succ (.axL h1 h2) (Vs.L n g2)

theorem Vs.xLk : ∀ k {n c r q}, 1 ≤ n → Vs (n * 2 ^ k) c (.x :: r) q →
    Vs n c (.x :: (List.replicate k .L ++ r)) (List.replicate k .L ++ q)
  | 0, _, _, _, _, _, h => by simpa using h
  | k + 1, n, _, _, _, hn, h => by
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    refine Vs.xL (Vs.xLk k (by omega) ?_)
    rwa [show 2 * (n + 1) * 2 ^ k = (n + 1) * 2 ^ (k + 1) by rw [Nat.pow_succ]; grind]

/-! ## The program -/

/-- What stands in front of the rest `w` of the tape: `w` the plain tape, `x` and `o` a defect `x` or `1`; `h` and `z` a visit
of `Eh` or `E0`, before the `n` visits of A. -/
inductive M | w | x | o | h | z

/-- `n` visits (after one of `Eh` or `E0`, in the modes `h` and `z`) on the rest of the tape. -/
def Does (m : M) (n c : Nat) (w r : List T) : Prop := match m with
  | .w => Vs n c w r
  | .x => Vs n c (.x :: w) r
  | .o => Vs n c (.one :: w) r
  | .h => ∃ e d d', TVc .Eh d w e ∧ Vs n d' e r ∧ c ≤ d + d'
  | .z => ∃ e d d', TVc .E0 d w e ∧ Vs n d' e r ∧ c ≤ d + d'

/-- One pass over the tape.  `acc` is what has been left behind, backwards; `c` the largest number of visits so far. -/
def run : Nat → List B → Nat → M → Nat → List B → Option (List B × Nat)
  | 0, _, _, _, _, _ => none
  | f + 1, acc, c, .w, n, w =>
    if n = 0 then some (close acc w, c) else match w with
      | [] => run f (push (.D 1 (n % 2)) acc) (max c n) .w (n / 2) []
      | .L k :: w => run f (push (.L k) acc) c .w (n <<< k) w
      | .D l v :: w =>
        if v >>> l = 0 then
          let s := v + n
          let m := s >>> l
          run f (push (.D l (if m = 0 then s else s - m <<< l)) acc) (max c n) .w m w
        else none
  | f + 1, acc, c, .x, n, w =>
    if n = 0 then none else match w with
      | .L k :: w => run f (push (.L k) acc) c .x (n <<< k) w
      | w => match pop w with
        | none => run f acc c .w n [.D 1 1]
        | some (.L, w) => run f (push (.L 1) acc) c .x (2 * n) w
        | some (.O, w) => run f (push (.D 1 ((n - 1) % 2)) acc) c .x ((n - 1) / 2) w
        | some (.I, w) => run f (push (.D 1 0) (push (.L 1) acc)) c .h (n - 1) w
        | _ => none
  | f + 1, acc, c, .o, n, w =>
    if n = 0 then none else run f (push (.D 1 ((n - 1) % 2)) acc) c .h ((n - 1) / 2) w
  | f + 1, acc, c, .h, n, w => match pop w with
    | none => run f acc c .w n [.D 1 1]
    | some (.L, w) => run f (push (.L 1) acc) c .h (2 * n) w
    | some (.O, w) => run f acc c .o n w
    | some (.I, w) => run f acc c .z n w
    | _ => none
  | f + 1, acc, c, .z, n, w => match pop w with
    | none => run f acc c .w n [.L 1]
    | some (.O, w) => run f acc c .w n (.L 1 :: w)
    | some (.L, w) => run f (push (.D 1 (n % 2)) acc) c .x (n / 2 + 1) w
    | some (.I, w) => run f (push (.D 1 (n % 2)) acc) c .o (n / 2) w
    | _ => none

theorem fl_one (n : Nat) : fl (.D 1 (n % 2)) = [dig (n % 2)] := by simp [fl, digs]

theorem run_sound (f : Nat) : ∀ {acc c m n w r c'}, run f acc c m n w = some (r, c') →
    ∃ y d, flat r = back acc ++ y ∧ Does m n d (flat w) y ∧ c' ≤ max c d := by
  induction f with
  | zero => intro _ _ _ _ _ _ _ h; cases h
  | succ f ih =>
    intro acc c m n w r c' h
    cases m <;> unfold run at h
    · split at h
      · rename_i e; subst e; cases h
        exact ⟨flat w, 0, flat_close .., .zero _, by omega⟩
      · split at h
        · obtain ⟨y, d, e, g, l⟩ := ih h
          obtain ⟨d', he, g⟩ := Vs.nil (n := n) (by omega) g
          exact ⟨_, d', by rw [e, back_push, fl_one, List.append_assoc]; rfl, g, by have := Vs.ge g; omega⟩
        · obtain ⟨y, d, e, g, l⟩ := ih h
          exact ⟨_, d, by rw [e, back_push, List.append_assoc]; rfl, Vs.Lk _ (by rwa [Nat.shiftLeft_eq] at g), l⟩
        · split at h
          · rename_i hv
            obtain ⟨y, d, e, g, l⟩ := ih h
            obtain ⟨d', he, g'⟩ := Vs.D _ (lt_of_shift hv) (by rwa [Nat.shiftRight_eq_div_pow] at g)
            have ge : n ≤ d' := Vs.ge g'
            have l' : c' ≤ max c d' := by omega
            refine ⟨_, d', ?_, g', l'⟩
            rw [e, back_push, List.append_assoc]
            congr 3
            rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.mod_eq_sub_div_mul]
            split
            · rename_i z; rw [z, Nat.zero_mul, Nat.sub_zero]; rfl
            · rfl
          · cases h
    · split at h
      · cases h
      · split at h
        · obtain ⟨y, d, e, g, l⟩ := ih h
          exact ⟨_, d, by rw [e, back_push, List.append_assoc]; rfl, Vs.xLk _ (by omega) (by rwa [Nat.shiftLeft_eq] at g), l⟩
        · obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
          simp only [Nat.add_sub_cancel] at h
          split at h
          · rename_i p
            obtain ⟨y, d, e, g, l⟩ := ih h
            obtain ⟨a, d1, d2, h1, g1, rfl⟩ := Vs.inv g
            rw [pop_none p]
            exact ⟨y, _, e, .succ (.axEnd h1) g1, l⟩
          · rename_i p
            obtain ⟨y, d, e, g, l⟩ := ih h
            rw [pop_some p]
            exact ⟨.L :: y, _, by simp [e, back_push, fl], Vs.xL g, l⟩
          · rename_i p
            obtain ⟨y, d, e, g, l⟩ := ih h
            obtain ⟨d', he, g⟩ := Vs.d g
            rw [pop_some p]
            exact ⟨_, _, by rw [e, back_push, fl_one, List.append_assoc]; rfl, .succ (.axO _) g, by omega⟩
          · rename_i p
            obtain ⟨y, d, e, ⟨e1, d1, d2, h1, g, l'⟩, l⟩ := ih h
            obtain ⟨⟨d3, l3, g3⟩, _⟩ := Vs.O n g
            rw [pop_some p]
            exact ⟨.L :: .O :: y, _, by simp [e, back_push, fl, digs, dig], .succ (.axI h1) (Vs.L n g3), by omega⟩
          · cases h
    · split at h
      · cases h
      · obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        simp only [Nat.add_sub_cancel] at h
        obtain ⟨y, d, e, ⟨e1, d1, d2, h1, g, l'⟩, l⟩ := ih h
        obtain ⟨d3, l3, g3⟩ := Vs.d g
        exact ⟨_, _, by rw [e, back_push, fl_one, List.append_assoc]; rfl, .succ (.a1 h1) g3, by omega⟩
    · split at h
      · rename_i p
        obtain ⟨y, d, e, g, l⟩ := ih h
        rw [pop_none p]
        exact ⟨y, _, e, ⟨_, _, _, .hNil, g, Nat.le_refl _⟩, by omega⟩
      · rename_i p
        obtain ⟨y, d, e, ⟨e1, d1, d2, h1, g, l'⟩, l⟩ := ih h
        rw [pop_some p]
        exact ⟨.L :: y, _, by simp [e, back_push, fl], ⟨_, _, _, .hL h1, Vs.L n g, Nat.le_refl _⟩, by omega⟩
      · rename_i p
        obtain ⟨y, d, e, g, l⟩ := ih h
        rw [pop_some p]
        exact ⟨y, _, e, ⟨_, _, _, .hO _, g, Nat.le_refl _⟩, by omega⟩
      · rename_i p
        obtain ⟨y, d, e, ⟨e1, d1, d2, h1, g, l'⟩, l⟩ := ih h
        rw [pop_some p]
        exact ⟨y, _, e, ⟨_, _, _, .hI h1, g, Nat.le_refl _⟩, by omega⟩
      · cases h
    · split at h
      · rename_i p
        obtain ⟨y, d, e, g, l⟩ := ih h
        rw [pop_none p]
        exact ⟨y, _, e, ⟨_, _, _, .oNil, g, Nat.le_refl _⟩, by omega⟩
      · rename_i p
        obtain ⟨y, d, e, g, l⟩ := ih h
        rw [pop_some p]
        exact ⟨y, _, e, ⟨_, _, _, .oO _, g, Nat.le_refl _⟩, by omega⟩
      · rename_i p
        obtain ⟨y, d, e, g, l⟩ := ih h
        obtain ⟨a, d1, d2, h1, g1, rfl⟩ := Vs.inv g
        obtain ⟨d3, l3, g3⟩ := Vs.d g1
        rw [pop_some p]
        exact ⟨_, _, by rw [e, back_push, fl_one, List.append_assoc]; rfl, ⟨_, _, _, .oL h1, g3, Nat.le_refl _⟩, by omega⟩
      · rename_i p
        obtain ⟨y, d, e, g, l⟩ := ih h
        obtain ⟨d3, l3, g3⟩ := Vs.d g
        rw [pop_some p]
        exact ⟨_, _, by rw [e, back_push, fl_one, List.append_assoc]; rfl, ⟨_, _, _, .oI _, g3, Nat.le_refl _⟩, by omega⟩
      · cases h

/-- One round: `x W` becomes `x W'` with `W' = A(x W)`. -/
def round (f : Nat) (w : List B) : Option (List B × Nat) := run f [] 0 .x 1 w

theorem round_sound {f w r c} (h : round f w = some (r, c)) : ∃ d, c ≤ d ∧ TVc .A d (.x :: flat w) (flat r) := by
  obtain ⟨y, d, e, g, l⟩ := run_sound f h
  obtain rfl : flat r = y := by simpa [back, flat] using e
  obtain ⟨a, d1, d2, h1, g1, rfl⟩ := Vs.inv g
  cases g1
  exact ⟨d1, by omega, h1⟩

/-- `k` rounds; `t` is the sum of the bounds. -/
def rounds (f : Nat) : Nat → List B → Nat → Option (List B × Nat)
  | 0, w, t => some (w, t)
  | k + 1, w, t => match round f w with
    | none => none
    | some (r, c) => rounds f k r (t + c)

/-- `k` rounds from `x w` take at least `N` steps. -/
def far (f k N : Nat) (w : List B) : Bool := match rounds f k w 0 with
  | none => false | some (_, t) => Nat.ble N t

/-- If a machine does every visit of A in front of a round tape in at least the steps that `TVc` counts, then it is still
running after `N` steps. `At n w`: after `n` steps the machine is at the start of a round with the tape `x w`. -/
theorem far_sound {At : Nat → List T → Prop} (H : ∀ {n w a c}, At n w → TVc .A c (.x :: w) a → ∃ m, n + c ≤ m ∧ At m a)
    {f k N n : Nat} {w : List B} (h0 : At n (flat w)) (h : far f k N w = true) : ∃ m r, N ≤ m ∧ At m r := by
  have go : ∀ k {w t n r t'}, At n (flat w) → rounds f k w t = some (r, t') → ∃ m, n + t' ≤ m + t ∧ At m (flat r) := by
    intro k
    induction k with
    | zero => intro w t n r t' h0 h; cases h; exact ⟨n, Nat.le_refl _, h0⟩
    | succ k ih =>
      intro w t n r t' h0 h
      unfold rounds at h
      split at h
      · cases h
      · rename_i a c e
        obtain ⟨d, l, g⟩ := round_sound e
        obtain ⟨m, l', h1⟩ := H h0 g
        obtain ⟨m', l2, h2⟩ := ih h1 h
        exact ⟨m', by omega, h2⟩
  unfold far at h
  split at h
  · cases h
  · rename_i r t e
    obtain ⟨m, l, h1⟩ := go k h0 e
    exact ⟨m, _, by have := Nat.le_of_ble_eq_true h; omega, h1⟩

/-- The tape of round 9 in blocks (`F36869.a9`). -/
def b9 : List B := [.L 4, .D 1 0, .L 3, .D 1 1, .L 1, .D 1 1, .L 1, .D 1 1, .L 1, .D 6 0b110100]

end P36869
