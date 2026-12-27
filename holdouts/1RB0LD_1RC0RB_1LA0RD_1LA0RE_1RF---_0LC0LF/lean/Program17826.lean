import Defect
import Program

/-! # The rounds as a program on words

Machine: 1RB0LD_1RC0RB_1LA0RD_1LA0RE_1RF---_0LC0LF, read on the mirrored tape.  `Defect.lean` gives the rules `TV`, one visit
at a time.  Here a round is worked out in one pass over the tape, with the number `n` of visits that arrive at a word carried
along: a doubler `L` turns it into `2 n`, a digit into `n / 2` or `(n + 1) / 2`, and the defects `x` and `1` have a few rules
of their own.  The blocks (`B`) and the lemmas about them are those of the machine 1RB0LE_0LC0RA_1LE0RD_0RB---_0LF0LD_1LA0LF.

* `TVc c w w'`: the visit `TV w w'`, with a number `c` of steps that it takes at least.
* `run`: the program.  It fails where a defect gets no visit; that does not happen in the rounds followed.  It also gives the
  largest number of visits that it has seen.
* `run_sound`: what it returns is right, and at least that many steps are needed.

`LaneRounds.lean` uses it for the end of the tape and skips the settled front.
-/

namespace P17826

open Z36869 (T enc bits pre enc_x_nil enc_one_nil)
open P36869 (B dig digs fl flat back push close pop back_push flat_close pop_none pop_some lt_of_shift fl_one)

/-- The rules with a lower bound for the steps. -/
inductive TVc : Nat → List T → List T → Prop
  | aL {w a b c d} : TVc c w a → TVc d a b → TVc (c + d) (.L :: w) (.L :: b)
  | aO (w) : TVc 1 (.O :: w) (.I :: w)
  | aI {w a c} : TVc c w a → TVc c (.I :: w) (.O :: a)
  | aNil : TVc 1 [] [.I]
  | xO (w) : TVc 1 (.x :: .O :: w) (.O :: .x :: w)
  | xI {w a c} : TVc c (.one :: w) a → TVc c (.x :: .I :: w) (.L :: a)
  | axL {w a b c d} : TVc c (.x :: w) a → TVc d a b → TVc (c + d) (.x :: .L :: w) (.L :: b)
  | xEnd {r c} : TVc c [.I] r → TVc c [.x] r
  | oO (w) : TVc 1 (.one :: .O :: w) (.O :: .one :: w)
  | oL (w) : TVc 1 (.one :: .L :: w) (.x :: .O :: w)
  | oIO {w a b c d} : TVc c w a → TVc d a b → TVc (c + d) (.one :: .I :: .O :: w) (.O :: .L :: b)
  | oII {w a c} : TVc c (.one :: w) a → TVc c (.one :: .I :: .I :: w) (.O :: .I :: a)
  | oIL {w a b c d} : TVc c (.x :: w) a → TVc d a b → TVc (c + d) (.one :: .I :: .L :: w) (.O :: .I :: b)
  | oIEnd {a b c d} : TVc c [] a → TVc d a b → TVc (c + d) [.one, .I] (.O :: .L :: b)
  | oEnd {r c} : TVc c [.I] r → TVc c [.one] r

theorem TVc.pos {c w w'} (h : TVc c w w') : 1 ≤ c := by induction h <;> omega

/-- `n` visits in a row, in at least `c` steps.  The tape that is left may be read as other words with the same cells: next to
blank tape `x` and `1` are `I`, and `x I` is `L`. -/
inductive Vs : Nat → Nat → List T → List T → Prop
  | zero {w r} : enc w = enc r → Vs 0 0 w r
  | succ {n c d w a r} : TVc c w a → Vs n d a r → Vs (n + 1) (c + d) w r

theorem Vs.one {c w a} (h : TVc c w a) : Vs 1 c w a := .succ h (.zero rfl)

theorem Vs.inv {n c w r} (h : Vs (n + 1) c w r) : ∃ a d e, TVc d w a ∧ Vs n e a r ∧ c = d + e := by
  cases h with | succ h1 h2 => exact ⟨_, _, _, h1, h2, rfl⟩

theorem Vs.ge {n c w r} (h : Vs n c w r) : n ≤ c := by
  induction h with
  | zero => omega
  | succ h _ ih => have := h.pos; omega

theorem Vs.zero_c {r q c} (h : Vs 0 c r q) : c = 0 := by cases h; rfl

theorem Vs.nul {t : T} {r q c} (h : Vs 0 c r q) : enc (t :: r) = enc (t :: q) := by
  cases h with | zero h => rw [enc, enc, h]

/-- Two times `n` visits behind an `L` are `n` visits in front of it. -/
theorem Vs.L : ∀ n {r q c}, Vs (2 * n) c r q → Vs n c (.L :: r) (.L :: q)
  | 0, _, _, _, h => by cases Vs.zero_c h; exact .zero h.nul
  | n + 1, r, q, c, h => by
    obtain ⟨a, d, e, h1, g, rfl⟩ := Vs.inv (show Vs (2 * n + 1 + 1) c r q from h)
    obtain ⟨b, d', e', h2, g', rfl⟩ := g.inv
    exact Nat.add_assoc .. ▸ .succ (.aL h1 h2) (Vs.L n g')

theorem Vs.O : ∀ j {r q c}, Vs j c r q →
    (∃ d, c ≤ d ∧ Vs (2 * j) d (.O :: r) (.O :: q)) ∧ (∃ d, c ≤ d ∧ Vs (2 * j + 1) d (.O :: r) (.I :: q))
  | 0, _, _, _, h => by cases Vs.zero_c h; exact ⟨⟨_, Nat.le_refl _, .zero h.nul⟩, ⟨_, Nat.zero_le _, .succ (.aO _) (.zero h.nul)⟩⟩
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
  | zero => cases Vs.zero_c h; exact ⟨0, Nat.le_refl _, .zero h.nul⟩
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

/-- What stands in front of the rest `w` of the tape: nothing (`w`), or a defect `x` or `1` (`o`). -/
inductive M | w | x | o

/-- `n` visits on the rest of the tape, in at least `c` steps. -/
def Does (m : M) (n c : Nat) (w r : List T) : Prop := match m with
  | .w => Vs n c w r
  | .x => Vs n c (.x :: w) r
  | .o => Vs n c (.one :: w) r

/-- Blocks that are blank tape. -/
def blanks : List B → Bool
  | [] => true
  | .L 0 :: w => blanks w
  | .D _ 0 :: w => blanks w
  | _ => false

theorem enc_O {w : List T} (h : enc w = TM.blank) : enc (.O :: w) = TM.blank := by
  show Z36869.cons false (Z36869.cons false (Z36869.cons false (enc w))) = _
  rw [h, D17826.zc]; exact D17826.blank3

theorem blanks_enc : ∀ {w}, blanks w = true → enc (flat w) = TM.blank
  | [], _ => rfl
  | .L 0 :: w, h => blanks_enc (w := w) h
  | .D l 0 :: w, h => by
    have go : ∀ l, enc (digs l 0 ++ flat w) = TM.blank := by
      intro l; induction l with
      | zero => exact blanks_enc h
      | succ l ih => exact enc_O ih
    exact go l

/-- A defect that no visit reaches any more, read as plain words next to blank tape. -/
def still : M → List B → Option (List B)
  | .w, w => some w
  | m, w => if blanks w then some [.D 1 1] else match m, pop w with
    | .x, some (.I, w) => if blanks w then some [.L 1] else none
    | _, _ => none

/-- One pass over the tape.  `acc` is what has been left behind, backwards; `c` the largest number of visits so far. -/
def run : Nat → List B → Nat → M → Nat → List B → Option (List B × Nat)
  | 0, _, _, _, _, _ => none
  | f + 1, acc, c, .w, n, w =>
    if n = 0 then some (close acc w, c) else match w with
      | [] => run f (push (.D 1 (n &&& 1)) acc) (max c n) .w (n >>> 1) []
      | .L k :: w => run f (push (.L k) acc) c .w (n <<< k) w
      | .D l v :: w =>
        if v >>> l = 0 then
          let s := v + (n &&& (1 <<< l - 1))
          let q := s >>> l
          let m := n >>> l
          run f (push (.D l (if q = 0 then s else s - q <<< l)) acc) (max c n) .w (if q = 0 then m else m + q) w
        else none
  | f + 1, acc, c, .x, n, w =>
    if n = 0 then (still .x w).map fun w => (close acc w, c) else match w with
      | .L k :: w => run f (push (.L k) acc) c .x (n <<< k) w
      | w =>
        let m := n - 1
        match pop w with
        | none => run f acc c .w n [.D 1 1]
        | some (.L, w) => run f (push (.L 1) acc) c .x (n <<< 1) w
        | some (.O, w) => run f (push (.D 1 (m &&& 1)) acc) c .x (m >>> 1) w
        | some (.I, w) => run f (push (.L 1) acc) c .o (m <<< 1 + 1) w
        | _ => none
  | f + 1, acc, c, .o, n, w =>
    if n = 0 then (still .o w).map fun w => (close acc w, c) else
      let m := n - 1
      match pop w with
      | none => run f acc c .w n [.D 1 1]
      | some (.O, w) => run f (push (.D 1 (m &&& 1)) acc) c .o (m >>> 1) w
      | some (.L, w) => run f acc c .x m (.D 1 0 :: w)
      | some (.I, w) =>
        let k := m >>> 1
        let a := push (.D 1 (m &&& 1)) acc
        let j := k + 1
        let b := push (.D 1 (j &&& 1)) a
        match pop w with
        | none => run f (push (.L 1) a) c .w (j <<< 1) []
        | some (.O, w) => run f (push (.L 1) a) c .w (j <<< 1) w
        | some (.I, w) => run f b c .o (j >>> 1 + 1) w
        | some (.L, w) => run f b c .x (j >>> 1 + 2) w
        | _ => none
      | _ => none

/-- `1 I ..` has turned into `O L b`, and `n` more visits come. -/
theorem Vs.OL {n c b q} (h : Vs (2 * (n / 2)) c b q) :
    ∃ d, c ≤ d ∧ Vs n d (.O :: .L :: b) (dig (n % 2) :: .L :: q) := Vs.d (Vs.L _ h)

/-- `1 I ..` has turned into `O I b`, and `n` more visits come. -/
theorem Vs.OI {n c b q} (h : Vs ((n / 2 + 1) / 2) c b q) :
    ∃ d, c ≤ d ∧ Vs n d (.O :: .I :: b) (dig (n % 2) :: dig ((n / 2 + 1) % 2) :: q) := by
  obtain ⟨d, l, g⟩ := Vs.i h
  obtain ⟨e, l', g⟩ := Vs.d g
  exact ⟨e, by omega, g⟩

theorem enc_cell {a b : List T} (t : T) (h : enc a = enc b) : enc (t :: a) = enc (t :: b) := by rw [enc, enc, h]

theorem still_x {w r} (h : still .x w = some r) : enc (.x :: flat w) = enc (flat r) := by
  simp only [still] at h
  split at h
  · rename_i b; cases h
    rw [enc_cell .x (b := []) (blanks_enc b)]; exact enc_x_nil
  · split at h
    · rename_i p
      split at h
      · rename_i b; cases h
        rw [pop_some (by assumption), enc_cell .x (enc_cell .I (b := []) (blanks_enc b))]
        simp only [flat, enc, bits, pre, D17826.zc]
        show TM.cons true (TM.cons false (TM.cons true (TM.cons false (TM.cons false TM.blank)))) =
          TM.cons true (TM.cons false (TM.cons true (TM.cons false TM.blank)))
        rw [TM.cons_false_blank, TM.cons_false_blank]
      · cases h
    · cases h

theorem still_o {w r} (h : still .o w = some r) : enc (.one :: flat w) = enc (flat r) := by
  simp only [still] at h
  split at h
  · rename_i b; cases h
    rw [enc_cell .one (b := []) (blanks_enc b)]; exact enc_one_nil
  · cases h

/-- Adding `n` to an `l`-digit block needs only the low digits of `n`. -/
theorem split_add (v n l : Nat) :
    let s := v + (n &&& (1 <<< l - 1))
    (if s >>> l = 0 then n >>> l else n >>> l + s >>> l) = (v + n) / 2 ^ l ∧
      (if s >>> l = 0 then s else s - s >>> l <<< l) = (v + n) % 2 ^ l := by
  intro s
  have hs : s = v + n % 2 ^ l := by simp only [s, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]
  have e : v + n = s + 2 ^ l * (n / 2 ^ l) := by rw [hs]; have := Nat.mod_add_div n (2 ^ l); omega
  rw [e, Nat.add_mul_div_left _ _ (Nat.two_pow_pos l), Nat.add_mul_mod_self_left, Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.mod_eq_sub_div_mul]
  split
  · rename_i z; rw [z]; simp
  · exact ⟨Nat.add_comm .., rfl⟩

theorem and_one (n : Nat) : n &&& 1 = n % 2 := Nat.and_two_pow_sub_one_eq_mod n 1
theorem shr_one (n : Nat) : n >>> 1 = n / 2 := Nat.shiftRight_eq_div_pow n 1
theorem shl_one (n : Nat) : n <<< 1 = 2 * n := by rw [Nat.shiftLeft_eq]; omega
theorem two_mul_succ (n : Nat) : 2 * (n + 1) = 2 * n + 2 := rfl

theorem run_sound (f : Nat) : ∀ {acc c m n w r c'}, run f acc c m n w = some (r, c') →
    ∃ y d, flat r = back acc ++ y ∧ Does m n d (flat w) y ∧ c' ≤ max c d := by
  induction f with
  | zero => intro _ _ _ _ _ _ _ h; cases h
  | succ f ih =>
    intro acc c m n w r c' h
    cases m <;> unfold run at h <;> simp only [and_one, shr_one, shl_one, two_mul_succ] at h
    · split at h
      · rename_i e; subst e; cases h
        exact ⟨flat w, 0, flat_close .., .zero rfl, by omega⟩
      · split at h
        · obtain ⟨y, d, e, g, l⟩ := ih h
          obtain ⟨d', he, g⟩ := Vs.nil (n := n) (by omega) g
          exact ⟨_, d', by rw [e, back_push, fl_one, List.append_assoc]; rfl, g, by have := Vs.ge g; omega⟩
        · obtain ⟨y, d, e, g, l⟩ := ih h
          exact ⟨_, d, by rw [e, back_push, List.append_assoc]; rfl, Vs.Lk _ (by rwa [Nat.shiftLeft_eq] at g), l⟩
        · split at h
          · rename_i l v w hv
            obtain ⟨y, d, e, g, l0⟩ := ih h
            obtain ⟨hm, hs⟩ := split_add v n l
            rw [hm] at g; rw [hs] at e
            obtain ⟨d', he, g'⟩ := Vs.D _ (lt_of_shift hv) g
            exact ⟨_, d', by rw [e, back_push, List.append_assoc]; rfl, g', by have := Vs.ge g'; omega⟩
          · cases h
    · split at h
      · rename_i e; subst e
        obtain ⟨w', hs, h⟩ := Option.map_eq_some_iff.1 h; cases h
        exact ⟨flat w', 0, flat_close .., .zero (still_x hs), by omega⟩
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
            exact ⟨y, _, e, .succ (.xEnd h1) g1, l⟩
          · rename_i p
            obtain ⟨y, d, e, g, l⟩ := ih h
            rw [pop_some p]
            exact ⟨.L :: y, _, by simp [e, back_push, fl], Vs.xL g, l⟩
          · rename_i p
            obtain ⟨y, d, e, g, l⟩ := ih h
            obtain ⟨d', he, g⟩ := Vs.d g
            rw [pop_some p]
            exact ⟨_, _, by rw [e, back_push, fl_one, List.append_assoc]; rfl, .succ (.xO _) g, by omega⟩
          · rename_i p
            obtain ⟨y, d, e, g, l⟩ := ih h
            obtain ⟨a, d1, d2, h1, g1, rfl⟩ := Vs.inv g
            rw [pop_some p]
            exact ⟨.L :: y, _, by simp [e, back_push, fl], .succ (.xI h1) (Vs.L n g1), l⟩
          · cases h
    · split at h
      · rename_i e; subst e
        obtain ⟨w', hs, h⟩ := Option.map_eq_some_iff.1 h; cases h
        exact ⟨flat w', 0, flat_close .., .zero (still_o hs), by omega⟩
      · obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        simp only [Nat.add_sub_cancel] at h
        split at h
        · rename_i p
          obtain ⟨y, d, e, g, l⟩ := ih h
          obtain ⟨a, d1, d2, h1, g1, rfl⟩ := Vs.inv g
          rw [pop_none p]
          exact ⟨y, _, e, .succ (.oEnd h1) g1, l⟩
        · rename_i p
          obtain ⟨y, d, e, g, l⟩ := ih h
          obtain ⟨d', he, g⟩ := Vs.d g
          rw [pop_some p]
          exact ⟨_, _, by rw [e, back_push, fl_one, List.append_assoc]; rfl, .succ (.oO _) g, by omega⟩
        · rename_i p
          obtain ⟨y, d, e, g, l⟩ := ih h
          rw [pop_some p]
          exact ⟨y, _, e, .succ (.oL _) g, by omega⟩
        · rename_i p
          rw [pop_some p]
          split at h
          · rename_i p
            obtain ⟨y, d, e, g, l⟩ := ih h
            obtain ⟨a, d1, d2, h1, g1, rfl⟩ := Vs.inv g
            obtain ⟨b, d3, d4, h2, g2, rfl⟩ := g1.inv
            obtain ⟨d5, l5, g3⟩ := Vs.OL g2
            rw [pop_none p]
            exact ⟨dig (n % 2) :: .L :: y, _, by simp [e, back_push, fl, digs], .succ (.oIEnd h1 h2) g3, by omega⟩
          · rename_i p
            obtain ⟨y, d, e, g, l⟩ := ih h
            obtain ⟨a, d1, d2, h1, g1, rfl⟩ := Vs.inv g
            obtain ⟨b, d3, d4, h2, g2, rfl⟩ := g1.inv
            obtain ⟨d5, l5, g3⟩ := Vs.OL g2
            rw [pop_some p]
            exact ⟨dig (n % 2) :: .L :: y, _, by simp [e, back_push, fl, digs], .succ (.oIO h1 h2) g3, by omega⟩
          · rename_i p
            obtain ⟨y, d, e, g, l⟩ := ih h
            obtain ⟨a, d1, d2, h1, g1, rfl⟩ := Vs.inv g
            obtain ⟨d5, l5, g3⟩ := Vs.OI g1
            rw [pop_some p]
            exact ⟨dig (n % 2) :: dig ((n / 2 + 1) % 2) :: y, _, by simp [e, back_push, fl_one], .succ (.oII h1) g3, by omega⟩
          · rename_i p
            obtain ⟨y, d, e, g, l⟩ := ih h
            obtain ⟨a, d1, d2, h1, g1, rfl⟩ := Vs.inv g
            obtain ⟨b, d3, d4, h2, g2, rfl⟩ := g1.inv
            obtain ⟨d5, l5, g3⟩ := Vs.OI g2
            rw [pop_some p]
            exact ⟨dig (n % 2) :: dig ((n / 2 + 1) % 2) :: y, _, by simp [e, back_push, fl_one], .succ (.oIL h1 h2) g3, by omega⟩
          · cases h
        · cases h

/-- The tape of round 13 in blocks (`D17826.a13`). -/
def b13 : List B := [.L 10, .D 3 0b110, .L 1, .D 5 0b11011, .L 2, .D 5 0b01000, .L 1]

end P17826
