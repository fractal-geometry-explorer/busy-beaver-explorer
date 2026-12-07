import Counter

/-!
# 1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE: visits of a pure counter

`inc n w` is the token word left by `n` visits of the pure counter `w` (then blank tape): a doubler passes `2n`
visits on, a digit passes `n / 2` (digit 0) or `(n + 1) / 2` (digit 1) and keeps the parity, and blank tape
receiving `n` visits writes `n` in binary, one digit token per bit. `inc_sound` proves it. The visits never turn a
digit into a doubler or back (`inc_shape`), so the excess of every prefix is unchanged.
-/

namespace H130321

open TM

/-- `n` visits of blank tape. -/
def incNil : Nat → List Tok
  | 0 => []
  | n + 1 => (if n % 2 = 1 then Tok.i else Tok.o) :: incNil (n / 2)
decreasing_by omega

/-- `n` visits of the pure counter `w`. -/
def inc : Nat → List Tok → List Tok
  | n, [] => incNil n
  | n, .D :: w => .D :: inc (2 * n) w
  | n, .o :: w => (if n % 2 = 1 then Tok.i else Tok.o) :: inc (n / 2) w
  | n, .i :: w => (if n % 2 = 1 then Tok.o else Tok.i) :: inc ((n + 1) / 2) w

theorem app_enc_cons (t : Tok) (w : List Tok) (S : Tape) : app (enc (t :: w)) S = app t.bits (app (enc w) S) := by
  simp only [enc, app_app]

theorem blank_eq3 : blank = app [false, false, false] blank := by
  simp only [app_cons, app_nil, cons_false_blank]

theorem incNil_sound : ∀ n, VisitN n blank (app (enc (incNil n)) blank)
  | 0 => by simpa [incNil, enc] using VisitN.zero blank
  | n + 1 => by
    have h1 : Visit blank (app Tok.o.bits blank) := by
      have := r2 blank
      rw [← blank_eq3] at this
      simpa [Tok.bits, app_cons, app_nil, cons_false_blank] using this
    have h2 := VisitN.dig0 n (incNil_sound (n / 2))
    have e : app (enc (incNil (n + 1))) blank =
        app (if n % 2 = 1 then [false, false, true, false] else [false, true, true, false])
          (app (enc (incNil (n / 2))) blank) := by
      rw [incNil, app_enc_cons]
      split <;> rfl
    rw [e]
    exact VisitN.succ h1 h2
decreasing_by omega

theorem inc_sound : ∀ (w : List Tok) (n : Nat), VisitN n (app (enc w) blank) (app (enc (inc n w)) blank)
  | [], n => by simpa [inc, enc] using incNil_sound n
  | .D :: w, n => by
    rw [inc, app_enc_cons, app_enc_cons]
    exact VisitN.dbl n (inc_sound w (2 * n))
  | .o :: w, n => by
    rw [inc, app_enc_cons, app_enc_cons]
    have h := VisitN.dig0 n (inc_sound w (n / 2))
    split at h <;> rename_i hn <;> simp only [hn, ite_true, ite_false] <;> exact h
  | .i :: w, n => by
    rw [inc, app_enc_cons, app_enc_cons]
    have h := VisitN.dig1 n (inc_sound w ((n + 1) / 2))
    split at h <;> rename_i hn <;> simp only [hn, ite_true, ite_false] <;> exact h

def Tok.isD : Tok → Bool
  | .D => true
  | _ => false

/-- The visits keep the doubler/digit pattern of the word (and may lengthen it at the end). -/
theorem inc_shape : ∀ (w : List Tok) (n : Nat), (w.map Tok.isD).isPrefixOf ((inc n w).map Tok.isD) = true
  | [], _ => by simp
  | .D :: w, n => by simp [inc, Tok.isD, inc_shape w]
  | .o :: w, n => by
    simp only [inc, List.map_cons, List.isPrefixOf_cons_cons]
    split <;> simp [Tok.isD, inc_shape w]
  | .i :: w, n => by
    simp only [inc, List.map_cons, List.isPrefixOf_cons_cons]
    split <;> simp [Tok.isD, inc_shape w]

/-! ## Visits passing through a word -/

/-- The visits that `n` visits of `u` pass on past its end. -/
def carry : Nat → List Tok → Nat
  | n, [] => n
  | n, .D :: u => carry (2 * n) u
  | n, .o :: u => carry (n / 2) u
  | n, .i :: u => carry ((n + 1) / 2) u

/-- What `n` visits leave of `u` itself. -/
def incW : Nat → List Tok → List Tok
  | _, [] => []
  | n, .D :: u => .D :: incW (2 * n) u
  | n, .o :: u => (if n % 2 = 1 then Tok.i else Tok.o) :: incW (n / 2) u
  | n, .i :: u => (if n % 2 = 1 then Tok.o else Tok.i) :: incW ((n + 1) / 2) u

theorem inc_append : ∀ (u v : List Tok) (n : Nat), inc n (u ++ v) = incW n u ++ inc (carry n u) v
  | [], v, n => by simp [incW, carry]
  | .D :: u, v, n => by simp [inc, incW, carry, inc_append u v]
  | .o :: u, v, n => by simp [inc, incW, carry, inc_append u v]
  | .i :: u, v, n => by simp [inc, incW, carry, inc_append u v]

/-- `roomOK r u`: starting with room `r`, a digit needs room at least 1 and uses one, a doubler adds one. -/
def roomOK : Nat → List Tok → Bool
  | _, [] => true
  | r, .D :: u => roomOK (r + 1) u
  | r, _ :: u => decide (1 ≤ r) && roomOK (r - 1) u

def roomEnd : Nat → List Tok → Nat
  | r, [] => r
  | r, .D :: u => roomEnd (r + 1) u
  | r, _ :: u => roomEnd (r - 1) u

theorem two_mul_pow (m r : Nat) : 2 * (m * 2 ^ r) = m * 2 ^ (r + 1) := by
  rw [Nat.pow_succ, Nat.mul_comm (2 ^ r) 2, Nat.mul_left_comm]

/-- A count that is a multiple of `2^r` passes through a word with room `r` without changing it: halving never
meets an odd count. -/
theorem pass : ∀ (u : List Tok) (r m : Nat), roomOK r u = true →
    incW (m * 2 ^ r) u = u ∧ carry (m * 2 ^ r) u = m * 2 ^ roomEnd r u
  | [], r, m, _ => by simp [incW, carry, roomEnd]
  | .D :: u, r, m, h => by
    simp only [roomOK] at h
    have e := two_mul_pow m r
    obtain ⟨h1, h2⟩ := pass u (r + 1) m h
    simp only [incW, carry, roomEnd, e, h1, h2, and_self]
  | .o :: u, r, m, h => by
    simp only [roomOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hr, h⟩ := h
    obtain ⟨h1, h2⟩ := pass u (r - 1) m h
    have e : m * 2 ^ r = 2 * (m * 2 ^ (r - 1)) := by
      rw [two_mul_pow, show r - 1 + 1 = r by omega]
    have e2 : m * 2 ^ r % 2 = 0 := by rw [e]; simp
    have e3 : m * 2 ^ r / 2 = m * 2 ^ (r - 1) := by rw [e]; simp
    simp [incW, carry, roomEnd, e2, e3, h1, h2]
  | .i :: u, r, m, h => by
    simp only [roomOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hr, h⟩ := h
    obtain ⟨h1, h2⟩ := pass u (r - 1) m h
    have e : m * 2 ^ r = 2 * (m * 2 ^ (r - 1)) := by
      rw [two_mul_pow, show r - 1 + 1 = r by omega]
    have e2 : m * 2 ^ r % 2 = 0 := by rw [e]; simp
    have e3 : (m * 2 ^ r + 1) / 2 = m * 2 ^ (r - 1) := by rw [e]; omega
    simp [incW, carry, roomEnd, e2, e3, h1, h2]

def excess : List Tok → Int
  | [] => 0
  | t :: u => t.weight + excess u

theorem fracOK_append : ∀ (u v : List Tok) (e : Int), fracOK e (u ++ v) = true → fracOK (e + excess u) v = true
  | [], v, e, h => by simpa [excess] using h
  | t :: u, v, e, h => by
    simp only [List.cons_append, fracOK, Bool.and_eq_true] at h
    have := fracOK_append u v _ h.2
    simp only [excess]
    rwa [Int.add_assoc] at this

theorem fracOK_le : ∀ (e : Int) (w : List Tok), fracOK e w = true → e ≤ 1
  | e, [], h => by simp [fracOK] at h; omega
  | e, t :: w, h => by simp only [fracOK, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1

/-- A fraction part has room `1 - e`, and room 1 at its end. -/
theorem room_of_frac : ∀ (w : List Tok) (e : Int), fracOK e w = true →
    roomOK (1 - e).toNat w = true ∧ roomEnd (1 - e).toNat w = 1
  | [], e, h => by
    simp [fracOK] at h; subst h; simp [roomOK, roomEnd]
  | t :: w, e, h => by
    have h' : fracOK (e + t.weight) w = true := by
      simp only [fracOK, Bool.and_eq_true] at h; exact h.2
    obtain ⟨h1, h2⟩ := room_of_frac w _ h'
    have hle := fracOK_le _ _ h'
    have he := fracOK_le _ _ h
    cases t with
    | D =>
      simp only [Tok.weight] at h1 h2 hle
      simp only [roomOK, roomEnd]
      rw [show (1 - e).toNat + 1 = (1 - (e + -1)).toNat by omega]
      exact ⟨h1, h2⟩
    | o =>
      simp only [Tok.weight] at h1 h2 hle
      simp only [roomOK, roomEnd, Bool.and_eq_true, decide_eq_true_eq]
      rw [show (1 - e).toNat - 1 = (1 - (e + 1)).toNat by omega]
      exact ⟨⟨by omega, h1⟩, h2⟩
    | i =>
      simp only [Tok.weight] at h1 h2 hle
      simp only [roomOK, roomEnd, Bool.and_eq_true, decide_eq_true_eq]
      rw [show (1 - e).toNat - 1 = (1 - (e + 1)).toNat by omega]
      exact ⟨⟨by omega, h1⟩, h2⟩

/-- The first part of the epoch: 2047 visits of `Pre f I` turn the first token of `Pre` into `i`, leave `f`
unchanged and pass 2046 visits to the integer part. -/
theorem phase1 (f I : List Tok) (hf : fracOK 0 (Pre ++ f) = true) :
    inc 2047 (Pre ++ f ++ I) = incW 2047 Pre ++ f ++ inc 2046 I := by
  have h1 : carry 2047 Pre = 1023 * 2 ^ 9 := by decide
  have hx : excess Pre = -8 := by decide
  have hf' := fracOK_append Pre f 0 hf
  rw [hx] at hf'
  obtain ⟨r1, r2⟩ := room_of_frac f _ hf'
  simp only [show (1 - (0 + -8 : Int)).toNat = 9 by decide] at r1 r2
  obtain ⟨p1, p2⟩ := pass f 9 1023 r1
  rw [List.append_assoc, inc_append, inc_append, h1, p1, p2, r2, List.append_assoc]


end H130321
