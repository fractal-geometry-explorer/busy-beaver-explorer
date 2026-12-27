import Link
import Rules

/-!
# Jumps: the right word evolves on its own

A frame is `L | R` in state D (`Tokens.lean`).  Write the right word as `0 s`.  When the top of the left word is a
binary number, the machine adds 1 to it and replaces `s` by `σ(s)`, where `σ` does not depend on the left word:

    σ(0 1 r) = 0 0 r        σ(0 0 0 r) = 0 1 1 r        σ(0 0 1 u) = 0 1 0 σ(u)          (u starts with 0)
    σ(0 0 1^d u) = 0 1^(d+1) σ^(2^(d-2)) (u)                                            (d >= 2, u starts with 0)

`It n s t` says `t = σ^n(s)`; `It.sound` is the statement about the machine, for every register width, every left word below
the register and every tape behind the right word.  `jump` computes `σ^n(s)` with the cycles of the last two rules
taken at once, so `n` can have hundreds of digits (`jump_it`).  `exec` runs the joint machine `J` of `Link.lean` with plain
steps and jumps, and `exec_sound` turns a successful run into runs of T and U that end in linked configurations.
-/

namespace H145349.Link

open TM

/-- `d` is reached from `c` in at least `n` steps. -/
def Go (n : Nat) (c d : Config) : Prop := ∃ a, n ≤ a ∧ steps a c = some d

theorem Go.refl (c : Config) : Go 0 c c := ⟨0, Nat.le_refl _, rfl⟩
theorem Go.trans {n m : Nat} {c d e : Config} : Go n c d → Go m d e → Go (n + m) c e
  | ⟨a, ha, h1⟩, ⟨b, hb, h2⟩ => ⟨a + b, by omega, steps_seq _ h1 h2⟩
theorem Go.mono {n m : Nat} {c d : Config} (h : n ≤ m) : Go m c d → Go n c d
  | ⟨a, ha, h1⟩ => ⟨a, by omega, h1⟩

/-! ## Words -/

/-- A right word (`1` = cells `1 1`, `0` = cells `1 0`) in front of a tape. -/
def rT : List Bool → Tape → Tape
  | [], X => X
  | b :: s, X => cons true (cons b (rT s X))

theorem rT_ones (k : Nat) (s : List Bool) (X : Tape) :
    rT (List.replicate k true ++ s) X = rep k [true, true] (rT s X) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [List.replicate_succ, List.cons_append, rT, ih, rep_succ, app_cons, app_nil]

/-- The low `w` binary digits of `V` in front of a left word (`1` = `1 1`, `0` = `0 0`, lowest digit at the head). -/
def bits : Nat → Nat → Tape → Tape
  | 0, _, L => L
  | w + 1, V, L => cons (V % 2 == 1) (cons (V % 2 == 1) (bits w (V / 2) L))

theorem bits_inc : ∀ (w V : Nat) (L : Tape), V + 1 < 2 ^ w → ∃ k L',
    bits w V L = rep k [true, true] (cons false (cons false L')) ∧
    bits w (V + 1) L = rep k [false, false] (cons true (cons true L'))
  | 0, V, L, h => by simp at h
  | w + 1, V, L, h => by
    rcases Nat.mod_two_eq_zero_or_one V with h0 | h1
    · refine ⟨0, bits w (V / 2) L, ?_, ?_⟩
      · simp [bits, h0]
      · have e1 : (V + 1) % 2 = 1 := by omega
        have e2 : (V + 1) / 2 = V / 2 := by omega
        simp [bits, e1, e2]
    · have hw : V / 2 + 1 < 2 ^ w := by rw [Nat.pow_succ] at h; omega
      obtain ⟨k, L', a, b⟩ := bits_inc w (V / 2) L hw
      refine ⟨k + 1, L', ?_, ?_⟩
      · simp [bits, h1, a]
      · have e1 : (V + 1) % 2 = 0 := by omega
        have e2 : (V + 1) / 2 = V / 2 + 1 := by omega
        simp [bits, e1, e2, b]

theorem bits_pow : ∀ (e : Nat) (L : Tape), bits (e + 1) (2 ^ e) L = rep e [false, false] (cons true (cons true L))
  | 0, L => by simp [bits]
  | e + 1, L => by
    have e1 : 2 ^ (e + 1) % 2 = 0 := by rw [Nat.pow_succ]; omega
    have e2 : 2 ^ (e + 1) / 2 = 2 ^ e := by rw [Nat.pow_succ]; omega
    rw [bits, e1, e2, bits_pow e L]; rfl

theorem bits_full : ∀ (w : Nat) (L : Tape), bits w (2 ^ w - 1) L = rep w [true, true] L
  | 0, L => rfl
  | w + 1, L => by
    have hp : 0 < 2 ^ w := Nat.pow_pos (by omega)
    have e1 : (2 ^ (w + 1) - 1) % 2 = 1 := by rw [Nat.pow_succ]; omega
    have e2 : (2 ^ (w + 1) - 1) / 2 = 2 ^ w - 1 := by rw [Nat.pow_succ]; omega
    rw [bits, e1, e2, bits_full w L]; rfl

/-- The frame `L | s`, with the tape `X` behind the right word. -/
def F (L : Tape) (s : List Bool) (X : Tape) : Config := ⟨L, cons false (cons false (rT s X)), .D⟩

/-- The left word `L 0 X (1 X)^j`. -/
def marks (j : Nat) (L : Tape) : Tape :=
  rep j [true, false, true, false, true, true]
    (cons true (cons false (cons true (cons false (cons false (cons false L))))))

/-- The frame `L | 0 (0 1 0)^j t`. -/
def G (L : Tape) (j : Nat) (t : List Bool) (X : Tape) : Config :=
  ⟨L, cons false (cons false (cons true (cons false (rep j [true, false, true, true, true, false] (rT t X))))), .D⟩

/-! ## The map on right words -/

/-- `t = σ^n(s)`. -/
inductive It : Nat → List Bool → List Bool → Prop
  | zero (s) : It 0 s s
  | seq {a b s t u} : It a s t → It b t u → It (a + b) s u
  | r01 (r) : It 1 (false :: true :: r) (false :: false :: r)
  | r000 (r) : It 1 (false :: false :: false :: r) (false :: true :: true :: r)
  | one01 (q) : It 1 (false :: false :: true :: false :: true :: q) (false :: true :: false :: false :: false :: q)
  | one00 {q v} : It 1 (false :: false :: q) v →
      It 1 (false :: false :: true :: false :: false :: q) (false :: true :: false :: v)
  | block {e u v} : It (2 ^ e) u v →
      It 1 (false :: false :: (List.replicate (e + 2) true ++ u)) (false :: (List.replicate (e + 3) true ++ v))

theorem It.eq_of_zero {n : Nat} {s t : List Bool} (h : It n s t) : n = 0 → s = t := by
  induction h with
  | zero => intro _; rfl
  | seq _ _ ih1 ih2 => intro h; rw [ih1 (by omega), ih2 (by omega)]
  | _ => intro h; cases h

/-- From `L | 1^(k+2) s`: the first application leaves `L 1 0^k`, the other `n - 1` add 1 each. -/
def PA (n : Nat) (s t : List Bool) : Prop :=
  1 ≤ n → ∀ (k w V : Nat) (L L0 X : Tape), V + (n - 1) < 2 ^ w →
    bits w V L0 = rep k [false, false] (cons true (cons true L)) →
    Go n (F L (List.replicate (k + 2) true ++ s) X) (F (bits w (V + (n - 1)) L0) (false :: t) X)

/-- On `0 s` below a binary number: `n` applications add `n`. -/
def PB (n : Nat) (s t : List Bool) : Prop :=
  ∀ (w V : Nat) (L0 X : Tape), V + n < 2 ^ w →
    Go n (F (bits w V L0) (false :: s) X) (F (bits w (V + n) L0) (false :: t) X)

/-- One application that starts in the middle, at a chain of marks. -/
def PM (n : Nat) (s t : List Bool) : Prop :=
  n = 1 → ∀ (r : List Bool), s = false :: false :: r → ∀ (j : Nat) (L X : Tape),
    Go 1 (F (marks j L) r X) (G L j t X)

theorem pb_of_pa {n : Nat} {s t : List Bool} (hz : n = 0 → s = t) (h : PA n s t) : PB n s t := by
  intro w V L0 X hV
  cases n with
  | zero => rw [hz rfl]; exact Go.refl _
  | succ n =>
    obtain ⟨k, L', h1, h2⟩ := bits_inc w V L0 (by omega)
    have h3 := h (by omega) k w (V + 1) L' L0 X (by omega) h2
    have h4 : Go 0 (F (bits w V L0) (false :: s) X) (F L' (List.replicate (k + 2) true ++ s) X) := by
      refine ⟨4 * k + 10, by omega, ?_⟩
      have h := carry k L' (rT s X)
      have z := rep_app_comm k [true, true] (rT s X)
      simp only [app_cons, app_nil] at z
      unfold F
      rw [h1, rT_ones]
      rw [z] at h
      exact h
    have h5 := h4.trans h3
    have e : V + 1 + (n + 1 - 1) = V + (n + 1) := by omega
    rw [e, Nat.zero_add] at h5
    exact h5

/-- `L | 1^(k+2) 0 0 r -> L 1 0^(k+1) X | r`. -/
theorem go_push (k : Nat) (L : Tape) (r : List Bool) (X : Tape) :
    Go 0 (F L (List.replicate (k + 2) true ++ (false :: false :: r)) X)
      (F (marks 0 (rep k [false, false] (cons true (cons true L)))) r X) := by
  refine ⟨10 * k + 18, by omega, ?_⟩
  have h := push k L (rT r X)
  have z := rep_rotate k [false] [false, false] [false, false] rfl (cons false (cons true (cons true L)))
  have z2 := rep_app_comm k [false, false] (cons true (cons true L))
  simp only [app_cons, app_nil] at z z2
  unfold F marks
  rw [rT_ones]
  simp only [rT, rep_zero]
  rw [z, z2] at h
  exact h

theorem pa_of_pm {r t : List Bool} (h : PM 1 (false :: false :: r) t) : PA 1 (false :: false :: r) t := by
  intro _ k w V L L0 X _ hb
  have h2 := h rfl r rfl 0 (rep k [false, false] (cons true (cons true L))) X
  have h3 := (go_push k L r X).trans h2
  rw [Nat.zero_add] at h3
  have e : V + (1 - 1) = V := by omega
  rw [e, hb]
  exact h3

/-- `L 0 X (1 X)^j 1^k | 0 q -> L | 0 (0 1 0)^j 0 1^(k+2) q`. -/
theorem go_unwind (j k : Nat) (L : Tape) (q : List Bool) (X : Tape) :
    Go 1 (F (rep k [true, true] (marks j L)) (false :: q) X)
      (G L j (false :: (List.replicate (k + 2) true ++ q)) X) := by
  refine ⟨8 * j + 4 * k + 14, by omega, ?_⟩
  have h := unwind j k L (rT q X)
  have z := rep_rotate j [true, false, true, true] [true, false, true, false, true, true]
    [true, false, true, true, true, false] rfl (rep k [true, true] (cons true (cons true (rT q X))))
  have z2 := rep_app_comm k [true, true] (rT q X)
  simp only [app_cons, app_nil] at z z2
  unfold F G marks
  simp only [rT, rT_ones]
  rw [z, z2] at h
  exact h

theorem It.claim {n : Nat} {s t : List Bool} (h : It n s t) : PA n s t ∧ PM n s t := by
  induction h with
  | zero s => exact ⟨fun h => absurd h (by omega), fun h => by cases h⟩
  | @seq a b s t u h1 h2 ih1 ih2 =>
    refine ⟨?_, ?_⟩
    · intro hn k w V L L0 X hV hb
      rcases Nat.eq_zero_or_pos a with ha | ha
      · subst ha
        rw [h1.eq_of_zero rfl]
        have := ih2.1 (by omega) k w V L L0 X (by omega) hb
        simpa using this
      · have g1 := ih1.1 ha k w V L L0 X (by omega) hb
        have g2 := pb_of_pa h2.eq_of_zero ih2.1 w (V + (a - 1)) L0 X (by omega)
        have g3 := g1.trans g2
        have e : V + (a - 1) + b = V + (a + b - 1) := by omega
        rwa [e] at g3
    · intro hn r hr j L X
      rcases Nat.eq_zero_or_pos a with ha | ha
      · subst ha
        have e := h1.eq_of_zero rfl
        subst e
        exact ih2.2 (by omega) r hr j L X
      · have hb : b = 0 := by omega
        have e := h2.eq_of_zero hb
        subst e
        exact ih1.2 (by omega) r hr j L X
  | r01 r =>
    refine ⟨?_, fun _ r' h => by simp at h⟩
    intro _ k w V L L0 X _ hb
    have e : V + (1 - 1) = V := by omega
    rw [e, hb]
    cases k with
    | zero => exact ⟨24, by omega, load2 L (rT r X)⟩
    | succ k =>
      refine ⟨10 * k + 34, by omega, ?_⟩
      have h := load k L (rT r X)
      have z := rep_rotate k [false] [false, false] [false, false] rfl (cons false (cons true (cons true L)))
      have z2 := rep_app_comm k [false, false] (cons true (cons true L))
      simp only [app_cons, app_nil] at z z2
      unfold F
      rw [rT_ones]
      simp only [rT]
      rw [z, z2] at h
      exact h
  | r000 r =>
    have m : PM 1 (false :: false :: false :: r) (false :: true :: true :: r) := by
      intro _ r' h j L X
      simp only [List.cons.injEq, true_and] at h
      subst h
      exact go_unwind j 0 L r X
    exact ⟨pa_of_pm m, m⟩
  | one01 q =>
    have m : PM 1 (false :: false :: true :: false :: true :: q)
        (false :: true :: false :: false :: false :: q) := by
      intro _ r' h j L X
      simp only [List.cons.injEq, true_and] at h
      subst h
      refine ⟨8 * j + 22, by omega, ?_⟩
      have h := dropx j L (rT q X)
      have z := rep_app_comm j [true, false, true, true, true, false]
        (cons true (cons false (cons true (cons false (rT q X)))))
      simp only [app_cons, app_nil] at z
      unfold F G marks
      simp only [rT]
      rw [z]
      exact h
    exact ⟨pa_of_pm m, m⟩
  | @one00 q v _ ih =>
    have m : PM 1 (false :: false :: true :: false :: false :: q) (false :: true :: false :: v) := by
      intro _ r' h j L X
      simp only [List.cons.injEq, true_and] at h
      subst h
      have h1 : Go 0 (F (marks j L) (true :: false :: false :: q) X) (F (marks (j + 1) L) q X) :=
        ⟨8, by omega, push1 (marks j L) (rT q X)⟩
      have h2 := h1.trans (ih.2 rfl q rfl (j + 1) L X)
      have z := rep_app_comm j [true, false, true, true, true, false] (rT v X)
      simp only [app_cons, app_nil] at z
      unfold G at h2 ⊢
      simp only [rT]
      rw [z]
      exact h2
    exact ⟨pa_of_pm m, m⟩
  | @block e u v _ ih =>
    have m : PM 1 (false :: false :: (List.replicate (e + 2) true ++ u))
        (false :: (List.replicate (e + 3) true ++ v)) := by
      intro _ r' h j L X
      simp only [List.cons.injEq, true_and] at h
      subst h
      have hp : 0 < 2 ^ e := Nat.pow_pos (by omega)
      have h1 := ih.1 hp e (e + 1) (2 ^ e) (marks j L) (marks j L) X (by rw [Nat.pow_succ]; omega) (bits_pow e _)
      have e1 : 2 ^ e + (2 ^ e - 1) = 2 ^ (e + 1) - 1 := by rw [Nat.pow_succ]; omega
      rw [e1, bits_full] at h1
      exact (h1.trans (go_unwind j (e + 1) L v X)).mono (by omega)
    exact ⟨pa_of_pm m, m⟩

/-- `n` applications of σ on the machine: the register goes from `V` to `V + n`. -/
theorem It.sound {n : Nat} {s t : List Bool} (h : It n s t) : PB n s t := pb_of_pa h.eq_of_zero h.claim.1

/-! ## Computing `σ^n` -/

theorem It.split {n : Nat} {s u : List Bool} (h : It n s u) :
    ∀ a b, n = a + b → ∃ t, It a s t ∧ It b t u := by
  have base : ∀ {s u : List Bool}, It 1 s u → ∀ a b, 1 = a + b → ∃ t, It a s t ∧ It b t u := by
    intro s u h a b hab
    rcases Nat.eq_zero_or_pos a with ha | ha
    · subst ha; have : b = 1 := by omega
      subst this; exact ⟨s, .zero _, h⟩
    · have h1 : a = 1 := by omega
      have h2 : b = 0 := by omega
      subst h1 h2; exact ⟨u, h, .zero _⟩
  induction h with
  | zero s =>
    intro a b hab
    have h1 : a = 0 := by omega
    have h2 : b = 0 := by omega
    subst h1 h2; exact ⟨s, .zero _, .zero _⟩
  | @seq c d s t u h1 h2 ih1 ih2 =>
    intro a b hab
    rcases Nat.le_total a c with hac | hac
    · obtain ⟨m, g1, g2⟩ := ih1 a (c - a) (by omega)
      refine ⟨m, g1, ?_⟩
      have e : b = (c - a) + d := by omega
      rw [e]; exact .seq g2 h2
    · obtain ⟨m, g1, g2⟩ := ih2 (a - c) b (by omega)
      refine ⟨m, ?_, g2⟩
      have e : a = c + (a - c) := by omega
      rw [e]; exact .seq h1 g1
  | r01 r => exact base (.r01 r)
  | r000 r => exact base (.r000 r)
  | one01 q => exact base (.one01 q)
  | one00 h _ => exact base (.one00 h)
  | block h _ => exact base (.block h)

theorem It.start {n : Nat} {s t : List Bool} (h : It n s t) : n = 1 →
    (∃ q, s = false :: true :: q ∧ t = false :: false :: q) ∨ (∃ q, s = false :: false :: q) := by
  induction h with
  | zero => intro h; cases h
  | @seq a b s t u h1 h2 ih1 ih2 =>
    intro hn
    rcases Nat.eq_zero_or_pos a with ha | ha
    · subst ha; have e := h1.eq_of_zero rfl; subst e; exact ih2 (by omega)
    · have hb : b = 0 := by omega
      have e := h2.eq_of_zero hb; subst e; exact ih1 (by omega)
  | r01 r => intro _; exact .inl ⟨r, rfl, rfl⟩
  | r000 r => intro _; exact .inr ⟨_, rfl⟩
  | one01 q => intro _; exact .inr ⟨_, rfl⟩
  | one00 _ _ => intro _; exact .inr ⟨_, rfl⟩
  | block _ _ => intro _; exact .inr ⟨_, rfl⟩

theorem It.one {u v : List Bool} (h : It 1 u v) :
    It 1 (false :: false :: true :: u) (false :: true :: false :: v) := by
  rcases h.start rfl with ⟨q, rfl, rfl⟩ | ⟨q, rfl⟩
  · exact .one01 q
  · exact .one00 h

theorem It.cyc1 : ∀ (c : Nat) {u v : List Bool}, It c u v →
    It (4 * c) (false :: false :: true :: u) (false :: false :: true :: v)
  | 0, u, v, h => by rw [h.eq_of_zero rfl]; exact .zero _
  | c + 1, u, v, h => by
    obtain ⟨m, h1, h2⟩ := h.split c 1 rfl
    have g : It (4 * c + (1 + (1 + (1 + 1)))) (false :: false :: true :: u) (false :: false :: true :: v) :=
      .seq (It.cyc1 c h1) (.seq h2.one (.seq (.r01 _) (.seq (.r000 _) (.r01 _))))
    exact g

theorem It.cycB (e : Nat) : ∀ (c : Nat) {u v : List Bool}, It (c * 2 ^ e) u v →
    It (2 * c) (false :: false :: (List.replicate (e + 2) true ++ u))
      (false :: false :: (List.replicate (e + 2) true ++ v))
  | 0, u, v, h => by rw [h.eq_of_zero (by omega)]; exact .zero _
  | c + 1, u, v, h => by
    obtain ⟨m, h1, h2⟩ := h.split (c * 2 ^ e) (2 ^ e) (by rw [Nat.add_mul, Nat.one_mul])
    have g : It (2 * c + (1 + 1)) _ _ := .seq (It.cycB e c h1) (.seq (.block h2) (.r01 _))
    exact g

/-- The number of leading ones and the rest. -/
def lead : List Bool → Nat × List Bool
  | true :: r => ((lead r).1 + 1, (lead r).2)
  | r => (0, r)

theorem lead_spec : ∀ r : List Bool, r = List.replicate (lead r).1 true ++ (lead r).2
  | [] => rfl
  | false :: _ => rfl
  | true :: r => by
    show true :: r = List.replicate ((lead r).1 + 1) true ++ (lead r).2
    rw [List.replicate_succ, List.cons_append, ← lead_spec r]

def pre1 : Nat → List Bool → List Bool
  | 0, v => false :: false :: true :: v
  | 1, v => false :: true :: false :: v
  | 2, v => false :: false :: false :: v
  | _, v => false :: true :: true :: v

/-- `σ^n(s)`, or `none` when an application meets the end of the word (or the fuel is used up). -/
def jump : Nat → Nat → List Bool → Option (List Bool)
  | 0, _, _ => none
  | _ + 1, 0, s => some s
  | f + 1, n + 1, false :: true :: r => jump f n (false :: false :: r)
  | f + 1, n + 1, false :: false :: false :: r => jump f n (false :: true :: true :: r)
  | f + 1, n + 1, false :: false :: true :: r =>
    match lead r with
    | (0, u) =>
      (jump f ((n + 1) / 4 + (if (n + 1) % 4 = 0 then 0 else 1)) u).map (pre1 ((n + 1) % 4))
    | (e + 1, u) =>
      (jump f (((n + 1) / 2 + (n + 1) % 2) * 2 ^ e) u).map (fun v =>
        if (n + 1) % 2 = 0 then false :: false :: (List.replicate (e + 2) true ++ v)
        else false :: (List.replicate (e + 3) true ++ v))
  | _, _, _ => none

theorem pre1_it {n : Nat} {u v : List Bool} (h : It (n / 4 + (if n % 4 = 0 then 0 else 1)) u v) :
    It n (false :: false :: true :: u) (pre1 (n % 4) v) := by
  by_cases h0 : n % 4 = 0
  · rw [ite_eq_left h0] at h
    have g := It.cyc1 _ h
    have e : 4 * (n / 4 + 0) = n := by omega
    rw [e] at g; rw [h0]; exact g
  · rw [ite_eq_right h0] at h
    obtain ⟨m, h1, h2⟩ := h.split (n / 4) 1 rfl
    have g1 := It.cyc1 _ h1
    have hm : n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases hm with h3 | h3 | h3 <;> rw [h3]
    · have g : It (4 * (n / 4) + 1) _ _ := .seq g1 h2.one
      have e : 4 * (n / 4) + 1 = n := by omega
      rw [e] at g; exact g
    · have g : It (4 * (n / 4) + (1 + 1)) _ _ := .seq g1 (.seq h2.one (.r01 _))
      have e : 4 * (n / 4) + (1 + 1) = n := by omega
      rw [e] at g; exact g
    · have g : It (4 * (n / 4) + (1 + (1 + 1))) _ _ := .seq g1 (.seq h2.one (.seq (.r01 _) (.r000 _)))
      have e : 4 * (n / 4) + (1 + (1 + 1)) = n := by omega
      rw [e] at g; exact g

theorem jump_it : ∀ (f n : Nat) (s t : List Bool), jump f n s = some t → It n s t := by
  intro f
  induction f with
  | zero => intro n s t h; simp [jump] at h
  | succ f ih =>
    intro n s t h
    unfold jump at h
    split at h
    · cases ‹_ + 1 = 0›
    · simp only [Option.some.injEq] at h; subst h; exact .zero _
    · rename_i f' n r hf
      cases hf
      have g : It (1 + n) _ _ := .seq (.r01 r) (ih _ _ _ h)
      rwa [Nat.add_comm] at g
    · rename_i f' n r hf
      cases hf
      have g : It (1 + n) _ _ := .seq (.r000 r) (ih _ _ _ h)
      rwa [Nat.add_comm] at g
    · rename_i f' n r hf
      cases hf
      have hl := lead_spec r
      split at h
      · rename_i u hu
        rw [hu] at hl
        simp only [List.replicate_zero, List.nil_append] at hl
        subst hl
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨v, hv, rfl⟩ := h
        exact pre1_it (ih _ _ _ hv)
      · rename_i e u hu
        rw [hu] at hl
        subst hl
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨v, hv, rfl⟩ := h
        have g := ih _ _ _ hv
        show It (n + 1) (false :: false :: (List.replicate (e + 2) true ++ u)) _
        by_cases h0 : (n + 1) % 2 = 0
        · rw [ite_eq_left h0]
          rw [h0, Nat.add_zero] at g
          have g2 := It.cycB e _ g
          have e1 : 2 * ((n + 1) / 2) = n + 1 := by omega
          rwa [e1] at g2
        · rw [ite_eq_right h0]
          have h1 : (n + 1) % 2 = 1 := by omega
          rw [h1] at g
          obtain ⟨m, g1, g2⟩ := g.split ((n + 1) / 2 * 2 ^ e) (2 ^ e) (by rw [Nat.add_mul, Nat.one_mul])
          have g3 : It (2 * ((n + 1) / 2) + 1) _ _ := .seq (It.cycB e _ g1) (.block g2)
          have e1 : 2 * ((n + 1) / 2) + 1 = n + 1 := by omega
          rwa [e1] at g3
    · cases h

/-! ## The joint run with jumps -/

/-- The first `w` digits of a left word as a number, and what is below them. -/
def rdBits : Nat → List Bool → Option (Nat × List Bool)
  | 0, l => some (0, l)
  | w + 1, l =>
    if l.headD false = l.tail.headD false then
      (rdBits w l.tail.tail).map (fun p => (2 * p.1 + (l.headD false).toNat, p.2))
    else none

def wrBits : Nat → Nat → List Bool → List Bool
  | 0, _, l => l
  | w + 1, V, l => (V % 2 == 1) :: (V % 2 == 1) :: wrBits w (V / 2) l

theorem wrBits_spec : ∀ (w V : Nat) (l : List Bool), app (wrBits w V l) blank = bits w V (app l blank)
  | 0, _, _ => rfl
  | w + 1, V, l => by simp only [wrBits, bits, app_cons, wrBits_spec w]

theorem app_split (l : List Bool) : app l blank = cons (l.headD false) (app l.tail blank) := by
  cases l with
  | nil => exact cons_false_blank.symm
  | cons a l => rfl

theorem rdBits_spec : ∀ (w : Nat) (l : List Bool) (V : Nat) (l0 : List Bool), rdBits w l = some (V, l0) →
    app l blank = bits w V (app l0 blank)
  | 0, l, V, l0, h => by
    simp only [rdBits, Option.some.injEq, Prod.mk.injEq] at h
    rw [h.2]; rfl
  | w + 1, l, V, l0, h => by
    simp only [rdBits] at h
    split at h
    · rename_i he
      simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
      obtain ⟨V', l1, h1, h2, h3⟩ := h
      subst h3
      have ih := rdBits_spec w _ _ _ h1
      rw [app_split l, app_split l.tail, ← he, ih, bits]
      cases hb : l.headD false <;> rw [hb] at h2 <;> simp only [Bool.toNat_false, Bool.toNat_true] at h2
      · have e1 : V % 2 = 0 := by omega
        have e2 : V / 2 = V' := by omega
        rw [e1, e2]; rfl
      · have e1 : V % 2 = 1 := by omega
        have e2 : V / 2 = V' := by omega
        rw [e1, e2]; rfl
    · cases h

/-- The right word of the common part, and the cells after it. -/
def rdWord : List Bool → List Bool × List Bool
  | true :: b :: r => (b :: (rdWord r).1, (rdWord r).2)
  | r => ([], r)

def wrWord : List Bool → List Bool → List Bool
  | [], e => e
  | b :: s, e => true :: b :: wrWord s e

theorem wrWord_spec (X : Tape) : ∀ (s e : List Bool), app (wrWord s e) X = rT s (app e X)
  | [], _ => rfl
  | b :: s, e => by simp only [wrWord, app_cons, rT, wrWord_spec X s]

theorem rdWord_spec (X : Tape) : ∀ (r : List Bool), app r X = rT (rdWord r).1 (app (rdWord r).2 X)
  | [] => rfl
  | [_] => by rename_i a; cases a <;> rfl
  | false :: _ :: _ => rfl
  | true :: b :: r => by
    show cons true (cons b (app r X)) = cons true (cons b (rT (rdWord r).1 (app (rdWord r).2 X)))
    rw [← rdWord_spec X r]

/-- `n` applications of σ at once, on a register of `w` digits. -/
def jumpJ (n w : Nat) (c : JC) : Option JC :=
  match c.st, c.r with
  | .D, false :: false :: true :: false :: r =>
    match rdBits w c.l with
    | none => none
    | some (V, l0) =>
      if V + n < 2 ^ w then
        match jump (4 * r.length + 40) n (rdWord r).1 with
        | none => none
        | some t => some ⟨wrBits w (V + n) l0, false :: false :: true :: false :: wrWord t (rdWord r).2, .D⟩
      else none
  | _, _ => none

theorem jumpJ_sound {n w : Nat} {c d : JC} (h : jumpJ n w c = some d) (X : Tape) :
    Go n (cfg X c) (cfg X d) := by
  obtain ⟨l, r, s⟩ := c
  unfold jumpJ at h
  split at h
  · rename_i r' hs hr
    simp only at hs hr
    subst hs hr
    split at h
    · cases h
    · rename_i V l0 hV
      split at h
      · rename_i hlt
        split at h
        · cases h
        · rename_i t ht
          simp only [Option.some.injEq] at h
          subst h
          have g := (jump_it _ _ _ _ ht).sound w V (app l0 blank) (app (rdWord r').2 X) hlt
          simp only [cfg, app_cons, wrBits_spec, wrWord_spec, rdBits_spec w l V l0 hV]
          rw [rdWord_spec X r']
          exact g
      · cases h
  · cases h

/-- An instruction: `k` steps of J, or a jump of `n` applications on `w` digits. -/
inductive Op where
  | run (k : Nat)
  | jmp (n w : Nat)

def exec : List Op → JC → Nat → Option (JC × Nat)
  | [], c, N => some (c, N)
  | .run k :: p, c, N =>
    match jsteps k c with
    | none => none
    | some d => exec p d (N + k)
  | .jmp n w :: p, c, N =>
    match jumpJ n w c with
    | none => none
    | some d => exec p d (N + n)

theorem exec_sound : ∀ (p : List Op) (c : JC) (N : Nat) (d : JC) (M : Nat), exec p c N = some (d, M) →
    ∃ m, M = N + m ∧ Go m (cfgT c) (cfgT d) ∧ Go m (cfgU c) (cfgU d)
  | [], c, N, d, M, h => by
    simp only [exec, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨0, rfl, Go.refl _, Go.refl _⟩
  | .run k :: p, c, N, d, M, h => by
    simp only [exec] at h
    split at h
    · cases h
    · rename_i e he
      obtain ⟨m, h1, h2, h3⟩ := exec_sound p e _ d M h
      obtain ⟨gT, gU⟩ := jsteps_sound k he
      exact ⟨k + m, by omega, Go.trans gT h2, Go.trans gU h3⟩
  | .jmp n w :: p, c, N, d, M, h => by
    simp only [exec] at h
    split at h
    · cases h
    · rename_i e he
      obtain ⟨m, h1, h2, h3⟩ := exec_sound p e _ d M h
      exact ⟨n + m, by omega, (jumpJ_sound he _).trans h2, (jumpJ_sound he _).trans h3⟩

/-- The program runs from `j0` and accounts for at least `N` steps. -/
def reaches (p : List Op) (N : Nat) : Bool :=
  match exec p j0 0 with
  | none => false
  | some (_, M) => decide (N ≤ M)

/-- Then T and U both run for at least `N` steps, to configurations that are linked (equal up to T's extra `1 1`). -/
theorem linked_after {p : List Op} {N : Nat} (h : reaches p N = true) :
    ∃ c : JC, ∃ a b : Nat, N ≤ a ∧ N ≤ b ∧ steps a init = some (cfgT c) ∧
      H158007.steps b H158007.init = some ⟨app c.l blank, app c.r blank, unren c.st⟩ := by
  unfold reaches at h
  split at h
  · cases h
  · rename_i d M he
    simp only [decide_eq_true_eq] at h
    obtain ⟨m, h1, ⟨a, ha, hT⟩, ⟨b, hb, hU⟩⟩ := exec_sound p j0 0 d M he
    refine ⟨d, 177 + a, 160 + b, by omega, by omega, steps_seq trans startT hT, ?_⟩
    have hU' := steps_seq trans startU hU
    have e : initU = renC H158007.init := rfl
    have hr := ren_steps (160 + b) H158007.init
    simp only [steps] at hr
    rw [e, hr] at hU'
    cases hd : H158007.steps (160 + b) H158007.init with
    | none => rw [hd] at hU'; cases hU'
    | some x =>
      rw [hd] at hU'
      simp only [Option.map_some, Option.some.injEq] at hU'
      obtain ⟨l, r, s⟩ := x
      simp only [renC, cfgU, cfg, Cfg.mk.injEq] at hU'
      obtain ⟨h2, h3, h4⟩ := hU'
      rw [h2, h3, ← h4, unren_ren]

/-- So neither machine halts within the first `N` steps. -/
theorem no_halt_within {p : List Op} {N : Nat} (h : reaches p N = true) :
    (∃ c, steps N init = some c) ∧ (∃ c, H158007.steps N H158007.init = some c) := by
  obtain ⟨c, a, b, ha, hb, hT, hU⟩ := linked_after h
  constructor
  · have e : a = N + (a - N) := by omega
    rw [e] at hT; exact steps_le trans hT
  · have e : b = N + (b - N) := by omega
    rw [e] at hU; exact steps_le H158007.trans hU

end H145349.Link
