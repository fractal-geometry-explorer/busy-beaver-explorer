import DMMap

/-!
# The epoch game, proved from DeepMind's map

The run returns again and again to `X(n, m) = 0^∞ C>0 0^n 1^m 0 1 0^∞` (n even), and `game` is the README's table of how
`X(n, m)` goes on.  Every `X(n, m)` is one of DeepMind's states with `a = b = 0` (`E`).  Between two of them DeepMind's
map runs two kinds of loops: an inner one (`T (a+1) b ↦ T a (b+1)`, lemmas `i…`) and an outer one that takes two from
`c` and adds three to `b` (lemmas `o…`).  Chaining them (`ch…`) gives every case of `game`, so (`epoch_halts_iff`) the
machine halts from blank tape if and only if the orbit of `game` from `X(4, 5)` stops, which happens only in the case
`m = 0`, `n ≡ 2 (mod 4)`.  Kernel only.
-/

set_option autoImplicit false

namespace H24009

open TM DM

theorem nx {s s' : State} (h : next s = some s') : Plus trans (enc s) (enc s') := by
  have e := step_enc s
  rw [h] at e
  obtain ⟨c', hp, hr⟩ := e
  simp only [Rel] at hr
  subst hr
  exact hp

theorem nh {s : State} (h : next s = none) : Halts trans (enc s) := by
  have e := step_enc s
  rw [h] at e
  exact e

/-! ## Inner loops: `T a b` runs to `T 0 (a + b)` -/

theorem i7 : ∀ (a b : Nat) , Star trans (enc (.D7 a b )) (enc (.D7 0 (a + b) ))
  | 0, b  => by rw [Nat.zero_add]; exact Star.refl _
  | a + 1, b  => (nx rfl).star.trans (by rw [show a + 1 + b = a + (b + 1) by omega]; exact i7 a (b + 1) )

theorem i74 : ∀ (a b : Nat) , Star trans (enc (.D74 a b )) (enc (.D74 0 (a + b) ))
  | 0, b  => by rw [Nat.zero_add]; exact Star.refl _
  | a + 1, b  => (nx rfl).star.trans (by rw [show a + 1 + b = a + (b + 1) by omega]; exact i74 a (b + 1) )

theorem i75 : ∀ (a b : Nat) (c : Nat), Star trans (enc (.D75 a b c)) (enc (.D75 0 (a + b) c))
  | 0, b, c => by rw [Nat.zero_add]; exact Star.refl _
  | a + 1, b, c => (nx rfl).star.trans (by rw [show a + 1 + b = a + (b + 1) by omega]; exact i75 a (b + 1) c)

theorem i76 : ∀ (a b : Nat) (c : Nat), Star trans (enc (.D76 a b c)) (enc (.D76 0 (a + b) c))
  | 0, b, c => by rw [Nat.zero_add]; exact Star.refl _
  | a + 1, b, c => (nx rfl).star.trans (by rw [show a + 1 + b = a + (b + 1) by omega]; exact i76 a (b + 1) c)

theorem i77 : ∀ (a b : Nat) (c d : Nat), Star trans (enc (.D77 a b c d)) (enc (.D77 0 (a + b) c d))
  | 0, b, c, d => by rw [Nat.zero_add]; exact Star.refl _
  | a + 1, b, c, d => (nx rfl).star.trans (by rw [show a + 1 + b = a + (b + 1) by omega]; exact i77 a (b + 1) c d)

theorem i158 : ∀ (a b : Nat) (c : Nat), Star trans (enc (.D158 a b c)) (enc (.D158 0 (a + b) c))
  | 0, b, c => by rw [Nat.zero_add]; exact Star.refl _
  | a + 1, b, c => (nx rfl).star.trans (by rw [show a + 1 + b = a + (b + 1) by omega]; exact i158 a (b + 1) c)

theorem i160 : ∀ (a b : Nat) (c : Nat), Star trans (enc (.D160 a b c)) (enc (.D160 0 (a + b) c))
  | 0, b, c => by rw [Nat.zero_add]; exact Star.refl _
  | a + 1, b, c => (nx rfl).star.trans (by rw [show a + 1 + b = a + (b + 1) by omega]; exact i160 a (b + 1) c)

theorem i162 : ∀ (a b : Nat) (c d : Nat), Star trans (enc (.D162 a b c d)) (enc (.D162 0 (a + b) c d))
  | 0, b, c, d => by rw [Nat.zero_add]; exact Star.refl _
  | a + 1, b, c, d => (nx rfl).star.trans (by rw [show a + 1 + b = a + (b + 1) by omega]; exact i162 a (b + 1) c d)

theorem i230 : ∀ (a b : Nat) (c : Nat), Star trans (enc (.D230 a b c)) (enc (.D230 0 (a + b) c))
  | 0, b, c => by rw [Nat.zero_add]; exact Star.refl _
  | a + 1, b, c => (nx rfl).star.trans (by rw [show a + 1 + b = a + (b + 1) by omega]; exact i230 a (b + 1) c)

theorem i231 : ∀ (a b : Nat) (c d : Nat), Star trans (enc (.D231 a b c d)) (enc (.D231 0 (a + b) c d))
  | 0, b, c, d => by rw [Nat.zero_add]; exact Star.refl _
  | a + 1, b, c, d => (nx rfl).star.trans (by rw [show a + 1 + b = a + (b + 1) by omega]; exact i231 a (b + 1) c d)

theorem i294 : ∀ (a b : Nat) (c : Nat), Star trans (enc (.D294 a b c)) (enc (.D294 0 (a + b) c))
  | 0, b, c => by rw [Nat.zero_add]; exact Star.refl _
  | a + 1, b, c => (nx rfl).star.trans (by rw [show a + 1 + b = a + (b + 1) by omega]; exact i294 a (b + 1) c)

theorem i296 : ∀ (a b : Nat) (c d : Nat), Star trans (enc (.D296 a b c d)) (enc (.D296 0 (a + b) c d))
  | 0, b, c, d => by rw [Nat.zero_add]; exact Star.refl _
  | a + 1, b, c, d => (nx rfl).star.trans (by rw [show a + 1 + b = a + (b + 1) by omega]; exact i296 a (b + 1) c d)


/-! ## Outer loops: two from `c`, three to `b` -/

theorem o77 : ∀ (k b c d : Nat), Star trans (enc (.D77 0 b (2 * k + c) d)) (enc (.D77 0 (3 * k + b) c d))
  | 0, b, c, d => by rw [show 2 * 0 + c = c by omega, show 3 * 0 + b = b by omega]; exact Star.refl _
  | k + 1, b, c, d => by
    rw [show 2 * (k + 1) + c = (2 * k + c + 1) + 1 by omega, show 3 * (k + 1) + b = 3 * k + (b + 3) by omega]
    exact (nx rfl).star.trans ((i162 _ _ _ _).trans ((nx rfl).star.trans ((i77 _ _ _ _).trans (o77 k (b + 3) c d))))

theorem o231 : ∀ (k b c d : Nat), Star trans (enc (.D231 0 b (2 * k + c) d)) (enc (.D231 0 (3 * k + b) c d))
  | 0, b, c, d => by rw [show 2 * 0 + c = c by omega, show 3 * 0 + b = b by omega]; exact Star.refl _
  | k + 1, b, c, d => by
    rw [show 2 * (k + 1) + c = (2 * k + c + 1) + 1 by omega, show 3 * (k + 1) + b = 3 * k + (b + 3) by omega]
    exact (nx rfl).star.trans ((i296 _ _ _ _).trans ((nx rfl).star.trans ((i231 _ _ _ _).trans (o231 k (b + 3) c d))))

theorem o75 : ∀ (k b c : Nat), Star trans (enc (.D75 0 b (2 * k + c))) (enc (.D75 0 (3 * k + b) c))
  | 0, b, c => by rw [show 2 * 0 + c = c by omega, show 3 * 0 + b = b by omega]; exact Star.refl _
  | k + 1, b, c => by
    rw [show 2 * (k + 1) + c = (2 * k + c + 1) + 1 by omega, show 3 * (k + 1) + b = 3 * k + (b + 3) by omega]
    exact (nx rfl).star.trans ((i160 _ _ _).trans ((nx rfl).star.trans ((i75 _ _ _).trans (o75 k (b + 3) c))))

theorem o230 : ∀ (k b c : Nat), Star trans (enc (.D230 0 b (2 * k + c))) (enc (.D230 0 (3 * k + b) c))
  | 0, b, c => by rw [show 2 * 0 + c = c by omega, show 3 * 0 + b = b by omega]; exact Star.refl _
  | k + 1, b, c => by
    rw [show 2 * (k + 1) + c = (2 * k + c) + 2 by omega, show 3 * (k + 1) + b = 3 * k + (b + 3) by omega]
    exact (nx rfl).star.trans ((i294 _ _ _).trans ((nx rfl).star.trans ((i230 _ _ _).trans (o230 k (b + 3) c))))

/-! ## The eight cases, as runs between `X` states -/

-- m = 0
theorem ch0a (k : Nat) : Plus trans (enc (.D230 0 0 (2 * k + 1))) (enc (.D77 0 0 0 (3 * k + 4))) :=
  (o230 k 0 1).trans_plus ((nx rfl).trans_star ((i74 _ _).trans ((nx rfl).star.trans ((i7 _ _).trans (nx rfl).star))))
theorem ch0b (k : Nat) : Halts trans (enc (.D230 0 0 (2 * k + 2))) :=
  Halts.pre ((o230 (k + 1) 0 0).trans (Star.refl _)) (nh rfl)
-- m = 1
theorem ch1a (k : Nat) : Plus trans (enc (.D75 0 0 (2 * k))) (enc (.D230 0 0 (3 * k + 4))) :=
  (o75 k 0 0).trans_plus ((nx rfl).trans_star ((i158 _ _ _).trans (nx rfl).star))
theorem ch1b (k : Nat) : Plus trans (enc (.D75 0 0 (2 * k + 1))) (enc (.D77 0 0 0 (3 * k + 6))) :=
  (o75 k 0 1).trans_plus ((nx rfl).trans_star ((i160 _ _ _).trans ((nx rfl).star.trans ((i74 _ _).trans
    ((nx rfl).star.trans ((i7 _ _).trans (nx rfl).star))))))
-- m even, m = 2 j + 2
theorem ch2a (k j : Nat) : Plus trans (enc (.D231 0 0 (2 * k) j))
    (enc (match j with | 0 => .D75 0 0 (3 * k + 3) | j + 1 => .D77 0 0 (3 * k + 3) j)) := by
  refine (o231 k 0 0 j).trans_plus ((nx rfl).trans_star ((i76 _ _ _).trans ?_))
  cases j with
  | zero => exact (nx rfl).star
  | succ j => exact (nx rfl).star
theorem ch2b (k j : Nat) : Plus trans (enc (.D231 0 0 (2 * k + 1) j))
    (enc (match j with | 0 => .D230 0 0 (3 * k + 6) | j + 1 => .D231 0 0 (3 * k + 5) j)) := by
  refine (o231 k 0 1 j).trans_plus ((nx rfl).trans_star ((i296 _ _ _ _).trans ((nx rfl).star.trans
    ((i158 _ _ _).trans ?_))))
  cases j with
  | zero => exact (nx rfl).star
  | succ j => exact (nx rfl).star
-- m odd, m = 2 j + 3
theorem ch3a (k j : Nat) : Plus trans (enc (.D77 0 0 (2 * k) j)) (enc (.D231 0 0 (3 * k + 3) j)) :=
  (o77 k 0 0 j).trans_plus ((nx rfl).trans_star ((i158 _ _ _).trans (nx rfl).star))
theorem ch3b (k j : Nat) : Plus trans (enc (.D77 0 0 (2 * k + 1) j))
    (enc (match j with | 0 => .D75 0 0 (3 * k + 5) | j + 1 => .D77 0 0 (3 * k + 5) j)) := by
  refine (o77 k 0 1 j).trans_plus ((nx rfl).trans_star ((i162 _ _ _ _).trans ((nx rfl).star.trans
    ((i76 _ _ _).trans ?_))))
  cases j with
  | zero => exact (nx rfl).star
  | succ j => exact (nx rfl).star

/-! ## The game and the halts-iff statement -/

/-- The epoch game on `X(n, m)` (the README's table; `n` even, at least 4). -/
def game : Nat × Nat → Option (Nat × Nat)
  | (n, 0) => if n % 4 = 0 then some (4, 3 * n / 2 + 5) else none
  | (n, 1) => if n % 4 = 0 then some (3 * n / 2 + 4, 0) else some (4, 3 * n / 2 + 6)
  | (n, m + 2) => if n % 4 = 0 then some (3 * n / 2 + 4, m + 1) else some ((3 * n + 10) / 2, m)

/-- DeepMind's state at `X(n, m)`. -/
def E : Nat × Nat → State
  | (n, 0) => .D230 0 0 ((n - 2) / 2)
  | (n, 1) => .D75 0 0 ((n - 4) / 2)
  | (n, m + 2) => if m % 2 = 0 then .D231 0 0 ((n - 4) / 2) (m / 2) else .D77 0 0 ((n - 4) / 2) (m / 2)

macro "eq_tac" : tactic => `(tactic| first | rfl | (congr 1 <;> omega) | omega)

def XRel (s : Nat × Nat) (c : Config) : Prop := s.1 % 2 = 0 ∧ 4 ≤ s.1 ∧ c = enc (E s)

theorem E_even (n j : Nat) : E (n, 2 * j + 2) = .D231 0 0 ((n - 4) / 2) j := by
  simp only [E]; rw [if_pos (by omega)]; eq_tac
theorem E_odd (n j : Nat) : E (n, 2 * j + 3) = .D77 0 0 ((n - 4) / 2) j := by
  rw [show 2 * j + 3 = (2 * j + 1) + 2 by omega]; simp only [E]; rw [if_neg (by omega)]; eq_tac

theorem land' {c : Config} {s' : State} {t : Nat × Nat} (h : Plus trans c (enc s')) (hE : E t = s')
    (h2 : t.1 % 2 = 0) (h4 : 4 ≤ t.1) : Lands trans XRel c (some t) :=
  ⟨_, h, h2, h4, by rw [hE]⟩

theorem game_step (s : Nat × Nat) (c : Config) (h : XRel s c) : Lands trans XRel c (game s) := by
  obtain ⟨n, m⟩ := s
  obtain ⟨h2, h4, rfl⟩ := h
  simp only at h2 h4
  obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 4 * k + 4 ∨ n = 4 * k + 6 := ⟨(n - 4) / 4, by omega⟩
  · have hg : (4 * k + 4) % 4 = 0 := by omega
    match m with
    | 0 =>
      simp only [game, hg, if_true]
      refine land' (s' := .D77 0 0 0 (3 * k + 4)) ?_ ?_ (by show (4 : Nat) % 2 = 0; decide) (by show (4 : Nat) ≤ 4; decide)
      · simp only [E]; rw [show (4 * k + 4 - 2) / 2 = 2 * k + 1 by omega]; exact ch0a k
      · rw [show 3 * (4 * k + 4) / 2 + 5 = 2 * (3 * k + 4) + 3 by omega, E_odd]
    | 1 =>
      simp only [game, hg, if_true]
      refine land' (s' := .D230 0 0 (3 * k + 4)) ?_ ?_ (by dsimp only; omega) (by dsimp only; omega)
      · simp only [E]; rw [show (4 * k + 4 - 4) / 2 = 2 * k by omega]; exact ch1a k
      · simp only [E]; eq_tac
    | m + 2 =>
      simp only [game, hg, if_true]
      obtain ⟨j, rfl | rfl⟩ : ∃ j, m = 2 * j ∨ m = 2 * j + 1 := ⟨m / 2, by omega⟩
      · rw [E_even, show (4 * k + 4 - 4) / 2 = 2 * k by omega]
        cases j with
        | zero => exact land' (ch2a k 0) (by simp only [E]; eq_tac) (by dsimp only; omega) (by dsimp only; omega)
        | succ j =>
          exact land' (ch2a k (j + 1)) (by rw [show 2 * (j + 1) + 1 = 2 * j + 3 by omega, E_odd]; eq_tac)
            (by dsimp only; omega) (by dsimp only; omega)
      · rw [show 2 * j + 1 + 2 = 2 * j + 3 by omega, E_odd, show (4 * k + 4 - 4) / 2 = 2 * k by omega]
        exact land' (ch3a k j) (by rw [show 2 * j + 1 + 1 = 2 * j + 2 by omega, E_even]; eq_tac)
          (by dsimp only; omega) (by dsimp only; omega)
  · have hg : ¬ (4 * k + 6) % 4 = 0 := by omega
    match m with
    | 0 =>
      simp only [game, hg, if_false]
      simp only [E]; rw [show (4 * k + 6 - 2) / 2 = 2 * k + 2 by omega]; exact ch0b k
    | 1 =>
      simp only [game, hg, if_false]
      refine land' (s' := .D77 0 0 0 (3 * k + 6)) ?_ ?_ (by show (4 : Nat) % 2 = 0; decide) (by show (4 : Nat) ≤ 4; decide)
      · simp only [E]; rw [show (4 * k + 6 - 4) / 2 = 2 * k + 1 by omega]; exact ch1b k
      · rw [show 3 * (4 * k + 6) / 2 + 6 = 2 * (3 * k + 6) + 3 by omega, E_odd]
    | m + 2 =>
      simp only [game, hg, if_false]
      rw [show (3 * (4 * k + 6) + 10) / 2 = 6 * k + 14 by omega]
      obtain ⟨j, rfl | rfl⟩ : ∃ j, m = 2 * j ∨ m = 2 * j + 1 := ⟨m / 2, by omega⟩
      · rw [E_even, show (4 * k + 6 - 4) / 2 = 2 * k + 1 by omega]
        cases j with
        | zero => exact land' (ch2b k 0) (by simp only [E]; eq_tac) (by dsimp only; omega) (by dsimp only; omega)
        | succ j =>
          exact land' (ch2b k (j + 1)) (by rw [show 2 * (j + 1) = 2 * j + 2 by omega, E_even]; eq_tac)
            (by dsimp only; omega) (by dsimp only; omega)
      · rw [show 2 * j + 1 + 2 = 2 * j + 3 by omega, E_odd, show (4 * k + 6 - 4) / 2 = 2 * k + 1 by omega]
        cases j with
        | zero => exact land' (ch3b k 0) (by simp only [E]; eq_tac) (by dsimp only; omega) (by dsimp only; omega)
        | succ j =>
          exact land' (ch3b k (j + 1)) (by rw [show 2 * (j + 1) + 1 = 2 * j + 3 by omega, E_odd]; eq_tac)
            (by dsimp only; omega) (by dsimp only; omega)

/-- **The epoch game decides the machine.**  It halts from blank tape if and only if the orbit of `game` from
`X(4, 5)` stops; `game` stops only at `X(n, 0)` with `n ≡ 2 (mod 4)`. -/
theorem epoch_halts_iff : HaltsFromBlank ↔ ∃ t, TM.orbit game (4, 5) t = none := by
  have h0 : ∃ t c, steps t init = some c ∧ XRel (4, 5) c := by
    obtain ⟨n, hn⟩ := (nx (s := .D7 0 0) rfl)
    exact ⟨12 + (n + 1), _, steps_seq trans blank_start hn, by decide, by decide, rfl⟩
  exact halts_iff_orbit h0 game_step

end H24009
