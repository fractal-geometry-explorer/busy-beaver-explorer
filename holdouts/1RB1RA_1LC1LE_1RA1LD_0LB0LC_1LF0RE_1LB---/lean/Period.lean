import Macro

/-!
# 1RB1RA_1LC1LE_1RA1LD_0LB0LC_1LF0RE_1LB---: from one overflow to the next

`Macro.lean` proves one tick for given words.  Here the two counters get their values: `L` is a list of bits
(least significant first, `0001` = 1, `0000` = 0) and `W` a list of items (digits `1111` = 1, `1010` = 0, and the
obstacle `<>`, which carries no value).  `tick2` is one tick as `L + 1`, `W + 1`; `ticks` chains any number of them;
`period` is the macro step of the run: from a tick start with `L` = `n` zero digits (right after an overflow) to the
tick start after the next overflow, `L` = `n + 1` zero digits, while `W` gains exactly `2^n`, provided `W` has room
(`valW W + 2^n < 2^(digits of W)`).  Kernel only.
-/

namespace H9074

open TM

/-! ## The left counter as bits -/

def ldig (b : Bool) : List Bool := if b then [true, false, false, false] else [false, false, false, false]

def ltape : List Bool → Tape → Tape
  | [], X => X
  | b :: bs, X => app (ldig b) (ltape bs X)

def incL : List Bool → List Bool
  | [] => []
  | true :: bs => false :: incL bs
  | false :: bs => true :: bs

def tones : List Bool → Nat
  | true :: bs => tones bs + 1
  | _ => 0

def hz : List Bool → Bool
  | [] => false
  | false :: _ => true
  | true :: bs => hz bs

def valL : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * valL bs

theorem ltape_ones (c : Nat) (xs : List Bool) (X : Tape) :
    ltape (List.replicate c true ++ xs) X = rep c [true, false, false, false] (ltape xs X) := by
  induction c with
  | zero => rfl
  | succ c ih => simp only [List.replicate_succ, List.cons_append, ltape, ih, ldig]; rfl

theorem ltape_zeros (c : Nat) (xs : List Bool) (X : Tape) :
    ltape (List.replicate c false ++ xs) X = rep c [false, false, false, false] (ltape xs X) := by
  induction c with
  | zero => rfl
  | succ c ih => simp only [List.replicate_succ, List.cons_append, ltape, ih, ldig]; rfl

theorem l_dec (bs : List Bool) (h : hz bs = true) :
    ∃ c rest, bs = List.replicate c true ++ false :: rest ∧ tones bs = c ∧
      incL bs = List.replicate c false ++ true :: rest := by
  induction bs with
  | nil => simp [hz] at h
  | cons b bs ih =>
    cases b with
    | false => exact ⟨0, bs, rfl, rfl, rfl⟩
    | true =>
      obtain ⟨c, rest, h1, h2, h3⟩ := ih (by simpa [hz] using h)
      refine ⟨c + 1, rest, ?_, ?_, ?_⟩
      · rw [h1]; rfl
      · simp [tones, h2]
      · simp [incL, h3, List.replicate_succ]

theorem valL_inc (bs : List Bool) (h : hz bs = true) : valL (incL bs) = valL bs + 1 := by
  induction bs with
  | nil => simp [hz] at h
  | cons b bs ih =>
    cases b with
    | false => simp [incL, valL]; omega
    | true =>
      have := ih (by simpa [hz] using h)
      simp [incL, valL, this]; omega

theorem len_incL (bs : List Bool) : (incL bs).length = bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [incL, ih]

theorem valL_lt (bs : List Bool) : valL bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [valL]
  | cons b bs ih => cases b <;> simp [valL, Nat.pow_succ] <;> omega

/-- A list of bits without a zero is all ones; with value below its maximum it has a zero. -/
theorem hz_of_lt (bs : List Bool) (h : valL bs + 1 < 2 ^ bs.length) : hz bs = true := by
  induction bs with
  | nil => simp at h
  | cons b bs ih =>
    cases b with
    | false => rfl
    | true =>
      simp only [hz]
      apply ih
      simp [valL, Nat.pow_succ] at h
      omega

theorem ones_of_not_hz (bs : List Bool) (h : hz bs = false) : bs = List.replicate bs.length true := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | false => simp [hz] at h
    | true => simp [hz] at h; simp [List.replicate_succ]; exact ih h

/-! ## The right counter as items -/

inductive WI where
  | d (b : Bool)
  | t
  deriving DecidableEq, Repr

def wi : WI → List Bool
  | .d true => [true, true, true, true]
  | .d false => [true, false, true, false]
  | .t => [true, false, true, true, true, true, true, false]

def wtape2 : List WI → Tape → Tape
  | [], R => R
  | a :: ws, R => app (wi a) (wtape2 ws R)

def incW : List WI → List WI
  | [] => []
  | .d true :: ws => .d false :: incW ws
  | .d false :: ws => .d true :: ws
  | .t :: ws => .t :: incW ws

def wc : List WI → Nat
  | .d true :: ws => 8 + wc ws
  | .t :: ws => 34 + wc ws
  | _ => 0

def hzW : List WI → Bool
  | [] => false
  | .d false :: _ => true
  | .d true :: ws => hzW ws
  | .t :: ws => hzW ws

def valW : List WI → Nat
  | [] => 0
  | .d b :: ws => (if b then 1 else 0) + 2 * valW ws
  | .t :: ws => valW ws

def ndig : List WI → Nat
  | [] => 0
  | .d _ :: ws => ndig ws + 1
  | .t :: ws => ndig ws

theorem w_dec (ws : List WI) (h : hzW ws = true) (R : Tape) :
    ∃ ts rest, wtape2 ws R = wtape ts (app [true, false, true, false] (wtape2 rest R)) ∧
      wtape2 (incW ws) R = ztape ts (app [true, true, true, true] (wtape2 rest R)) ∧ wc ws + 9 = wcost ts := by
  induction ws with
  | nil => simp [hzW] at h
  | cons a ws ih =>
    match a with
    | .d false => exact ⟨[], ws, rfl, rfl, rfl⟩
    | .d true =>
      obtain ⟨ts, rest, h1, h2, h3⟩ := ih (by simpa [hzW] using h)
      refine ⟨.o :: ts, rest, ?_, ?_, ?_⟩
      · simp only [wtape2, wtape, h1]; rfl
      · simp only [incW, wtape2, ztape, h2]; rfl
      · simp only [wc, wcost, tcost]; omega
    | .t =>
      obtain ⟨ts, rest, h1, h2, h3⟩ := ih (by simpa [hzW] using h)
      refine ⟨.t :: ts, rest, ?_, ?_, ?_⟩
      · simp only [wtape2, wtape, h1]; rfl
      · simp only [incW, wtape2, ztape, h2]; rfl
      · simp only [wc, wcost, tcost]; omega

theorem valW_inc (ws : List WI) (h : hzW ws = true) : valW (incW ws) = valW ws + 1 := by
  induction ws with
  | nil => simp [hzW] at h
  | cons a ws ih =>
    match a with
    | .d false => simp [incW, valW]; omega
    | .d true =>
      have := ih (by simpa [hzW] using h)
      simp [incW, valW, this]; omega
    | .t =>
      have := ih (by simpa [hzW] using h)
      simp [incW, valW, this]

theorem ndig_inc (ws : List WI) : ndig (incW ws) = ndig ws := by
  induction ws with
  | nil => rfl
  | cons a ws ih =>
    match a with
    | .d false => rfl
    | .d true => simp [incW, ndig, ih]
    | .t => simp [incW, ndig, ih]

theorem hzW_of_lt (ws : List WI) (h : valW ws + 1 < 2 ^ ndig ws) : hzW ws = true := by
  induction ws with
  | nil => simp [valW, ndig] at h
  | cons a ws ih =>
    match a with
    | .d false => rfl
    | .d true =>
      simp only [hzW]
      apply ih
      simp [valW, ndig, Nat.pow_succ] at h
      omega
    | .t =>
      simp only [hzW]
      exact ih (by simpa [valW, ndig] using h)

/-! ## Ticks -/

/-- The configuration at a tick start. -/
def tcfg (bs : List Bool) (Lf : Tape) (ws : List WI) (R : Tape) : Config :=
  ⟨app [true, true, true, false, false, false] (ltape bs Lf), cons true (wtape2 ws R), .A⟩

/-- One tick, as `L + 1` and `W + 1`, in `42 + 18 (trailing ones of L) + 8 (trailing ones of W) + 34 (obstacles
passed)` steps. -/
theorem tick2 (bs : List Bool) (ws : List WI) (Lf R : Tape) (hb : hz bs = true) (hw : hzW ws = true) :
    steps (42 + 18 * tones bs + wc ws) (tcfg bs Lf ws R) = some (tcfg (incL bs) Lf (incW ws) R) := by
  obtain ⟨c, rest, h1, h2, h3⟩ := l_dec bs hb
  obtain ⟨ts, wrest, g1, g2, g3⟩ := w_dec ws hw R
  have t := tick c ts (ltape rest Lf) (wtape2 wrest R)
  unfold tcfg
  rw [h3, h2, h1, g1, g2, ltape_ones, ltape_zeros]
  exact steps_congr trans (by omega) t

def itr {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => itr f n (f x)

theorem itr_succ' {α : Type} (f : α → α) (n : Nat) (x : α) : itr f (n + 1) x = f (itr f n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => show itr f (n + 1) (f x) = f (itr f (n + 1) x); rw [ih]; rfl

/-- `m` ticks, as long as each finds a zero digit in both counters. -/
theorem ticks (m : Nat) : ∀ (bs : List Bool) (ws : List WI) (Lf R : Tape),
    (∀ i, i < m → hz (itr incL i bs) = true ∧ hzW (itr incW i ws) = true) →
    ∃ k, steps k (tcfg bs Lf ws R) = some (tcfg (itr incL m bs) Lf (itr incW m ws) R) := by
  induction m with
  | zero => intro bs ws Lf R _; exact ⟨0, rfl⟩
  | succ m ih =>
    intro bs ws Lf R h
    obtain ⟨hb, hw⟩ := h 0 (by omega)
    have t := tick2 bs ws Lf R hb hw
    obtain ⟨k, hk⟩ := ih (incL bs) (incW ws) Lf R (fun i hi => h (i + 1) (by omega))
    exact ⟨_, steps_seq trans t hk⟩

theorem valL_zeros (n : Nat) : valL (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, valL, ih]

theorem valL_itr (n i : Nat) (hi : i < 2 ^ n) : valL (itr incL i (List.replicate n false)) = i ∧
    (itr incL i (List.replicate n false)).length = n := by
  induction i with
  | zero =>
    exact ⟨valL_zeros n, by simp [itr]⟩
  | succ i ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    rw [itr_succ']
    have hz' : hz (itr incL i (List.replicate n false)) = true := hz_of_lt _ (by rw [h1, h2]; omega)
    exact ⟨by rw [valL_inc _ hz', h1], by rw [len_incL, h2]⟩

theorem valW_itr (ws : List WI) (i : Nat) (hi : valW ws + i < 2 ^ ndig ws) :
    valW (itr incW i ws) = valW ws + i ∧ ndig (itr incW i ws) = ndig ws := by
  induction i with
  | zero => exact ⟨rfl, rfl⟩
  | succ i ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    rw [itr_succ']
    have hz' : hzW (itr incW i ws) = true := hzW_of_lt _ (by rw [h1, h2]; omega)
    exact ⟨by rw [valW_inc _ hz', h1]; omega, by rw [ndig_inc, h2]⟩

/-- **The macro step.**  From the tick start right after an overflow (`L` = `n` zero digits, then `11` and blank
tape) to the tick start right after the next one (`L` = `n + 1` zero digits): `2^n` ticks, `W` gains `2^n`.  The
run passes the overflow configuration `C>0 1 0 1^(4n+5) 0 W` on the way. -/
theorem period (n : Nat) (ws : List WI) (R : Tape) (h : valW ws + 2 ^ n < 2 ^ ndig ws) :
    ∃ k, steps k (tcfg (List.replicate n false) (app [true, true] blank) ws R) =
      some (tcfg (List.replicate (n + 1) false) (app [true, true] blank) (itr incW (2 ^ n) ws) R) ∧
    valW (itr incW (2 ^ n) ws) = valW ws + 2 ^ n := by
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  obtain ⟨k1, hk1⟩ := ticks (2 ^ n - 1) (List.replicate n false) ws (app [true, true] blank) R (by
    intro i hi
    obtain ⟨a1, a2⟩ := valL_itr n i (by omega)
    obtain ⟨b1, b2⟩ := valW_itr ws i (by omega)
    exact ⟨hz_of_lt _ (by rw [a1, a2]; omega), hzW_of_lt _ (by rw [b1, b2]; omega)⟩)
  obtain ⟨a1, a2⟩ := valL_itr n (2 ^ n - 1) (by omega)
  obtain ⟨b1, b2⟩ := valW_itr ws (2 ^ n - 1) (by omega)
  -- after 2^n - 1 ticks L is all ones
  have hnz : hz (itr incL (2 ^ n - 1) (List.replicate n false)) = false := by
    cases hb : hz (itr incL (2 ^ n - 1) (List.replicate n false)) with
    | false => rfl
    | true =>
      have := valL_inc _ hb
      have := valL_lt (incL (itr incL (2 ^ n - 1) (List.replicate n false)))
      rw [len_incL, a2] at this
      omega
  have hones := ones_of_not_hz _ hnz
  rw [a2] at hones
  have hwz : hzW (itr incW (2 ^ n - 1) ws) = true := hzW_of_lt _ (by rw [b1, b2]; omega)
  obtain ⟨ts, wrest, g1, g2, g3⟩ := w_dec _ hwz R
  have t := tick_overflow n ts (wtape2 wrest R)
  have e1 : tcfg (itr incL (2 ^ n - 1) (List.replicate n false)) (app [true, true] blank)
      (itr incW (2 ^ n - 1) ws) R =
      ⟨lpart n [true, true] blank, cons true (wtape ts (app [true, false, true, false] (wtape2 wrest R))), .A⟩ := by
    unfold tcfg; rw [hones, g1]
    have := ltape_ones n [] (app [true, true] blank)
    simp only [List.append_nil] at this
    rw [this]; rfl
  have e2 : itr incW (2 ^ n) ws = incW (itr incW (2 ^ n - 1) ws) := by
    have : 2 ^ n = (2 ^ n - 1) + 1 := by omega
    rw [this, itr_succ']; simp
  have e3 : tcfg (List.replicate (n + 1) false) (app [true, true] blank) (itr incW (2 ^ n) ws) R =
      ⟨app [true, true, true, false, false, false] (rep (n + 1) [false, false, false, false]
          (app [true, true] blank)), cons true (ztape ts (app [true, true, true, true] (wtape2 wrest R))), .A⟩ := by
    unfold tcfg; rw [e2, g2]
    have := ltape_zeros (n + 1) [] (app [true, true] blank)
    simp only [List.append_nil] at this
    rw [this]; rfl
  refine ⟨k1 + (42 + 18 * (n + 1) + (wcost ts - 9)), ?_, ?_⟩
  · rw [e1] at hk1; rw [e3]; exact steps_seq trans hk1 t
  · have hz2 : hzW (itr incW (2 ^ n - 1) ws) = true := hwz
    rw [e2, valW_inc _ hz2, b1]; omega

end H9074
