import Present
import TM.Talk

/-!
# From the end of the present counter to the countdown of the block

After `wEnd` (`Present.lean`) a slower counter runs in the wall. In every sweep of it the block says F, D, B and hears E, F, C; `slow_wall`
follows the wall alone for 150,828,617,395,233,317 sweeps. The next sweep goes another way (`turn_wall`), and the head crosses the block twice, whatever its
length (`cross_block`): `(01101)^n` becomes `(11000)^n` and then `(10100)^n`, and the head enters the wall in state E. That is where the
rounds of `TM.Talk` begin (`start`).
-/

namespace H30773.Countdown

open TM TM.Signal TM.Cascade TM.Talk H30773.Signals

def code : St → Nat
  | .A => 0 | .B => 1 | .C => 2 | .D => 3 | .E => 4 | .F => 5

def opts : Talk.Opts St := ⟨code, 46656, 20000, 12, 2⟩

/-! ## The slower counter -/

/-- An entry into a half line on the right, as an exchange of `Signals.lean`. -/
theorem ex_of_leaves {q t : St} {R R' : Tape} (h : Leaves trans .R ⟨R, [], q⟩ t R') : Ex q t R R' := fun L => by
  obtain ⟨k, e⟩ := steps_of_leaves h (X := L)
  exact ⟨k + 1, e⟩

theorem conv_of_conv : ∀ {v : List (St × St)} {R R' : Tape}, Talk.Conv trans .R R v R' → Signals.Conv v R R'
  | [], _, _, h => h
  | (_, _) :: _, _, _, ⟨S, h1, h2⟩ => ⟨S, ex_of_leaves h1, conv_of_conv h2⟩

def slow : List (St × St) := [(.F, .E), (.D, .F), (.B, .C)]

theorem slow_sweeps (k : Nat) : ∀ (n : Nat) (R R' : Tape), Talk.Conv trans .R R (copies slow k) R' →
    ∃ m, steps m (wall n R) = some (wall (n + k) R') := by
  induction k with
  | zero => intro n R R' h; cases h; exact ⟨0, rfl⟩
  | succ k ih =>
    intro n R R' h
    obtain ⟨S, h1, h2⟩ := h.split
    obtain ⟨m1, _, e1⟩ := wall_of_talk slow rfl n R S (conv_of_conv h1)
    obtain ⟨m2, e2⟩ := ih (n + 1) S R' h2
    exact ⟨m1 + m2, by rw [show n + (k + 1) = n + 1 + k by omega]; exact steps_seq trans e1 e2⟩

/-- The wall after the slower counter. -/
def w1 : Nat × Nat := (1581, 0x163636363636363636363636363636363636363636363636363636363636363633b33332eececc6776335ddddddddaec6677633b33198cceecceccec6333bb33b3bb19d99accccccceeeecc66677767676636667676633bb33b3bb19d99acceccd66766633199dd99d9dd8cccccceeeecc67676633b3b359ddd9aceeecd677766b3bbb359ddd9aceeecd67776633b3b3199d999d8cccccceccd777665aecd77777767635dddddddd9d8ccccd66bbbbbbbbb3b1aeeeeeeeeeed76666bbbb3335dddd9d8d776bb)

theorem slow_wall : (talk (δ := trans) (a := .R) opts (Z := blank) ⟨true, fun _ => rfl⟩ (1597, enc wEnd) slow 150828617395233317 []).any
    (fun r => decide (r.1.1 = w1.1 + (r.1.1 - w1.1) ∧ r.1.2 = w1.2)) = true := by native_decide

theorem app_bits_more (w k s : Nat) (h : s < 2 ^ w) : app (bits (w + k) s) blank = app (bits w s) blank := by
  rw [Nat.add_comm, Nat.add_comm k w, bits_split, Nat.div_eq_of_lt h, ← app_app]
  congr 1
  have : ∀ k, app (bits k 0) blank = blank := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [bits, app_cons, Nat.zero_div, ih]; exact cons_false_blank
  exact this k

set_option exponentiation.threshold 2000 in
theorem w1_lt : w1.2 < 2 ^ w1.1 := of_decide_eq_true (by rfl)

set_option maxRecDepth 100000 in
theorem slow_conv : Talk.Conv trans .R (app wEnd blank) (copies slow 150828617395233317) (app (bits w1.1 w1.2) blank) := by
  have h := slow_wall
  cases e : talk (δ := trans) (a := .R) opts (Z := blank) ⟨true, fun _ => rfl⟩ (1597, enc wEnd) slow 150828617395233317 [] with
  | none => rw [e] at h; cases h
  | some r =>
    rw [e] at h
    obtain ⟨⟨u, s⟩, hr⟩ := r
    simp only [Option.any, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := h
    subst h2
    have h3 : bits 1597 (enc wEnd) = wEnd := bits_enc wEnd
    rw [List.append_nil, h3, h1, app_bits_more _ _ _ w1_lt] at hr
    exact hr

/-! ## The block turns twice -/

/-- The wall when the head is back on the last cells of the block. -/
def r4 : Nat × Nat := (1588, 0xb1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b1b19d9999977676633bb19aeeeeeeeed76333bb19d998cc667766766763199dd99d9dd8ceccd66666667777663333bbb3b3b31b333b3b319dd99d9dd8ceccd667666b33b33198cceecceceec66666677776633b3b319d9d9aceeecd677766b3bbb359ddd9aceeecd677766b3bbb319d9d98ccecccec6666766766333b3b198eeeeeeeecd7633333b33b3199d98cec66666666663b19999999998cd7766666bbb33333331d8cc6663)
/-- The wall when the countdown begins. -/
def r5 : Nat × Nat := (1581, 0x163636363636363636363636363636363636363636363636363636363636363633b33332eececc6776335ddddddddaec6677633b33198cceecceccec6333bb33b3bb19d99accccccceeeecc66677767676636667676633bb33b3bb19d99acceccd66766633199dd99d9dd8cccccceeeecc67676633b3b359ddd9aceeecd677766b3bbb359ddd9aceeecd67776633b3b3199d999d8cccceccecc667676331dddddddd9aec6666766766333b319d8cccccccccc76333333333319aeeccccd77666666663b198cc)

/-- A run on known cells of the wall, checked by evaluation. -/
def goes (n : Nat) (l r : List Bool) (q : St) (l' r' : List Bool) (q' : St) : Bool :=
  (plain trans n l r q).any fun c => decide (c.1 = l' ∧ c.2.1 = r' ++ List.replicate (c.2.1.length - r'.length) false ∧ c.2.2 = q')

theorem goes_ok {n : Nat} {l r l' r' : List Bool} {q q' : St} (h : goes n l r q l' r' q' = true) (X : Tape) :
    steps n ⟨app l X, app r blank, q⟩ = some ⟨app l' X, app r' blank, q'⟩ := by
  unfold goes at h
  cases e : plain trans n l r q with
  | none => rw [e] at h; cases h
  | some c =>
    rw [e] at h
    obtain ⟨l1, r1, q1⟩ := c
    simp only [Option.any, decide_eq_true_eq] at h
    obtain ⟨rfl, h2, rfl⟩ := h
    have h5 := plain_ok (δ := trans) X _ _ _ _ _ _ _ e
    rw [h2, ← app_app, falses_blank] at h5
    exact h5

theorem turn_steps (X : Tape) : steps 4642 ⟨app [false, true, false, true, true, false, true, false, true, true] X, app (bits w1.1 w1.2) blank, .F⟩ =
    some ⟨app [true, true] X, app (true :: bits r4.1 r4.2) blank, .C⟩ := goes_ok (by decide +kernel) X

theorem end_steps (X : Tape) : steps 33 ⟨app [false, false, false] X, app (false :: false :: bits r4.1 r4.2) blank, .D⟩ =
    some ⟨app [false, false, true, false, true, false, false, true, false, true, false, false] X, app (bits r5.1 r5.2) blank, .E⟩ := goes_ok (by decide +kernel) X

theorem cross_left (n : Nat) (L R : Tape) : steps (n * 7) ⟨rep n [true, true, false, true, false] L, cons true R, .C⟩ =
    some ⟨L, cons true (rep n [true, true, false, false, false] R), .C⟩ :=
  cross_l trans (w := [true, true, false, true, false]) (v := [true, true, false, false, false]) (u := [true]) (fun _ _ => rfl : ∀ L R : Tape, steps 7 ⟨app [true, true, false, true, false] L, app [true] R, .C⟩ =
    some ⟨L, app [true] (app [true, true, false, false, false] R), .C⟩) n L R

theorem cross_right (n : Nat) (L R : Tape) : steps (n * 17) ⟨app [false, false, false] L, rep n [false, false, true, true, false] R, .D⟩ =
    some ⟨app [false, false, false] (rep n [true, false, true, false, false] L), R, .D⟩ :=
  cross_r trans (fun _ _ => rfl : ∀ L R : Tape, steps 17 ⟨app [false, false, false] L, app [false, false, true, true, false] R, .D⟩ =
    some ⟨app [false, false, false] (app [true, false, true, false, false] L), R, .D⟩) n L R

/-- **From the last sweep to the countdown**, for a block of any length. -/
theorem cross_block (m : Nat) : ∃ k, steps k (wall (m + 4) (app (bits w1.1 w1.2) blank)) =
    some ⟨rep (m + 5) [false, false, true, false, true] blank, app (bits r5.1 r5.2) blank, .E⟩ := by
  have h0 := go (m + 4) (app (bits w1.1 w1.2) blank)
  have h1 := turn_steps (rep (m + 2) [false, true, false, true, true] (cons false (cons true blank)))
  have h2 := cross_left (m + 2) (app [true, true, false, true] blank) (app (bits r4.1 r4.2) blank)
  have e2 : app [true, true] (rep (m + 2) [false, true, false, true, true] (cons false (cons true blank))) =
      rep (m + 2) [true, true, false, true, false] (app [true, true, false, true] blank) :=
    rep_rotate (m + 2) [true, true] [false, true, false, true, true] [true, true, false, true, false] rfl (cons false (cons true blank))
  have h3 : ∀ X Y : Tape, steps 53 ⟨app [true, true, false, true, false, false, false, false, false] X, cons true (app [true, true, false, false, false, true, true, false, false, false] Y), .C⟩ =
      some ⟨app [false, false, false] (app [true, false, true, false, false, true, false, true, false, false, true, false, true, false, false] X), app [false, false] Y, .D⟩ := fun _ _ => rfl
  have e3 : app [false, false] (rep m [true, true, false, false, false] (app (bits r4.1 r4.2) blank)) =
      rep m [false, false, true, true, false] (app [false, false] (app (bits r4.1 r4.2) blank)) :=
    rep_rotate m [false, false] [true, true, false, false, false] [false, false, true, true, false] rfl _
  have h4 := cross_right m (app [true, false, true, false, false, true, false, true, false, false, true, false, true, false, false] blank)
    (app [false, false] (app (bits r4.1 r4.2) blank))
  have h5 := end_steps (rep m [true, false, true, false, false] (app [true, false, true, false, false, true, false, true, false, false, true, false, true, false, false] blank))
  have hb : (app [true, true, false, true, false, false, false, false, false] blank) = app [true, true, false, true] blank := by
    simp only [app_cons, app_nil, cons_false_blank]
  have h3' := h3 blank (rep m [true, true, false, false, false] (app (bits r4.1 r4.2) blank))
  rw [hb, e3] at h3'
  rw [e2] at h1
  have hf : app [false, false, true, false, true, false, false, true, false, true, false, false] (rep m [true, false, true, false, false]
      (app [true, false, true, false, false, true, false, true, false, false, true, false, true, false, false] blank)) =
      rep (m + 5) [false, false, true, false, true] blank := by
    have r1 : app [false, false] (rep m [true, false, true, false, false] (app [true, false, true, false, false, true, false, true, false, false, true, false, true, false, false] blank)) =
        rep m [false, false, true, false, true] (app [false, false] (app [true, false, true, false, false, true, false, true, false, false, true, false, true, false, false] blank)) :=
      rep_rotate m [false, false] [true, false, true, false, false] [false, false, true, false, true] rfl _
    have r2 : app [false, false] (app [true, false, true, false, false, true, false, true, false, false, true, false, true, false, false] blank) =
        rep 3 [false, false, true, false, true] blank := by
      simp only [app_cons, app_nil, cons_false_blank, rep_succ, rep_zero]
    have r3 : ∀ Y : Tape, app [false, false, true, false, true, false, false, true, false, true, false, false] Y = rep 2 [false, false, true, false, true] (app [false, false] Y) := fun _ => rfl
    rw [r3, r1, r2, ← rep_add, ← rep_add]
    exact congrArg (fun k => rep k [false, false, true, false, true] blank) (by omega)
  rw [hf] at h5
  exact ⟨_, steps_seq trans h0 (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3' (steps_seq trans h4 h5))))⟩

/-- The block at the start of the countdown: 601 words of it are known cells of the rounds, the others are `Z`. -/
def Z : Tape := rep (58019099112297856787 - 601) [false, false, true, false, true] blank

/-- The first tape of the rounds. -/
def c0 : Talk.St St := ⟨(3005, enc (List.replicate 601 [false, false, true, false, true]).flatten), r5, .E⟩

/-- **The countdown begins**: the run from blank tape comes to `c0`, after more than 6.9·10^40 steps. -/
theorem start : ∃ m, 69835472094403210643089976079194126445768 ≤ m ∧ steps m init = some (c0.cfg Z) := by
  obtain ⟨m1, h1, e1⟩ := reaches_end
  obtain ⟨m2, e2⟩ := slow_sweeps _ (1 + 57868270494902623468) _ _ slow_conv
  obtain ⟨m3, e3⟩ := cross_block 58019099112297856782
  refine ⟨m1 + (m2 + m3), by omega, ?_⟩
  have h : (c0.cfg Z) = ⟨rep (58019099112297856782 + 5) [false, false, true, false, true] blank, app (bits r5.1 r5.2) blank, .E⟩ := by
    have h1 : bits 3005 (enc (List.replicate 601 [false, false, true, false, true]).flatten) = (List.replicate 601 [false, false, true, false, true]).flatten := by
      have := bits_enc (List.replicate 601 [false, false, true, false, true]).flatten
      rwa [show (List.replicate 601 [false, false, true, false, true]).flatten.length = 3005 by decide +kernel] at this
    have h2 : ∀ (n : Nat) (s : Tape), app (List.replicate n [false, false, true, false, true]).flatten s = rep n [false, false, true, false, true] s := by
      intro n s; induction n with
      | zero => rfl
      | succ n ih => rw [List.replicate_succ, List.flatten_cons, ← app_app, ih]; rfl
    show (⟨app (bits 3005 (enc (List.replicate 601 [false, false, true, false, true]).flatten)) Z, _, _⟩ : Config) = _
    rw [h1, h2, Z, ← rep_add]; rfl
  rw [h]
  exact steps_seq trans e1 (steps_seq trans e2 e3)


/-- Round `d` leads from the tape `c` to the tape `c'`, up to blank cells at the right end. -/
def gets (c : Talk.St St) (d : Round St) (c' : Talk.St St) : Bool :=
  (round (δ := trans) Z opts opts c d).any fun x =>
    decide (x.l = c'.l ∧ x.r = (c'.r.1 + (x.r.1 - c'.r.1), c'.r.2) ∧ c'.r.2.log2 < c'.r.1 ∧ x.q = c'.q)

theorem gets_ok {c c' : Talk.St St} {d : Round St} (h : gets c d c' = true) : ∃ k, 2 * d.n ≤ k ∧ steps k (c.cfg Z) = some (c'.cfg Z) := by
  unfold gets at h
  cases e : round (δ := trans) Z opts opts c d with
  | none => rw [e] at h; cases h
  | some x =>
    rw [e] at h
    obtain ⟨l, r, q⟩ := x
    obtain ⟨l', ⟨w, s⟩, q'⟩ := c'
    simp only [Option.any, decide_eq_true_eq] at h
    obtain ⟨rfl, h1, h2, rfl⟩ := h
    obtain ⟨k, hk, hs⟩ := round_ok e
    refine ⟨k, hk, hs.trans ?_⟩
    have h3 : s < 2 ^ w := by
      rcases Nat.eq_zero_or_pos s with h0 | h0
      · subst h0; exact Nat.two_pow_pos w
      · exact (Nat.log2_lt (Nat.pos_iff_ne_zero.mp h0)).mp h2
    show some (⟨_, app (bits r.1 r.2) blank, _⟩ : Config) = some ⟨_, app (bits w s) blank, _⟩
    rw [h1, app_bits_more _ _ _ h3]

/-- The run from blank tape is at the tape `c` after at least `n` steps. -/
def At (n : Nat) (c : Talk.St St) : Prop := ∃ m, n ≤ m ∧ steps m init = some (c.cfg Z)

theorem At.round {n : Nat} {c c' : Talk.St St} (h : At n c) (d : Round St) (h' : gets c d c' = true) : At (n + 2 * d.n) c' := by
  obtain ⟨m, hm, e⟩ := h
  obtain ⟨k, hk, e'⟩ := gets_ok h'
  exact ⟨m + k, by omega, steps_seq trans e e'⟩

theorem At.no_halt {n : Nat} {c : Talk.St St} (h : At n c) (k : Nat) (hk : k ≤ n) : ∃ x, steps k init = some x := by
  obtain ⟨m, hm, e⟩ := h
  exact steps_le trans (b := m - k) (by rw [show k + (m - k) = m by omega]; exact e)

end H30773.Countdown
