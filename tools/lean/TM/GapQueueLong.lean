import TM.GapQueue

/-!
# `TM/GapQueue.lean` for maps that now and then read very many digits

The queue of `TM/GapQueue.lean` takes the ones above the window one at a time, and leaves in the window whatever a step
leaves there.  If a step may read millions of digits, both are slow, because every operation on a window costs time in
its length.  Here

* `take d` takes 2^d gaps at once and adds them up by halves, and a step whose window is too short tries again with
  twice as many;
* `put` writes the high part of a long window back to the front of the queue, also by halves (`trim`), so that the
  steps after a long one work on a short window again.

`step2`, `run2`, `seek2` are `step`, `run`, `seek` with these two, with the same soundness statements.
-/

namespace TM.GapQueue

variable {F : Type}

/-! ## Taking many gaps -/

/-- Take 2^d gaps: their number, how many digits it has, and the rest. -/
def take : Nat → List Nat → Nat × Nat × List Nat
  | 0, [] => (0, 0, [])
  | 0, g :: q => (1 <<< g, g + 1, q)
  | d + 1, q => match take d q with
    | (a, l, q1) => match q1 with
      | [] => (a, l, [])
      | g :: q1 => match take d (g :: q1) with
        | (b, m, q2) => (a + b <<< l, l + m, q2)

theorem take_spec : ∀ (d : Nat) (q : List Nat),
    (take d q).1 < 2 ^ (take d q).2.1 ∧ hi q = (take d q).1 + 2 ^ (take d q).2.1 * hi (take d q).2.2 ∧
      len q = (take d q).2.1 + len (take d q).2.2 ∧ ∀ b, hi (q ++ b) = (take d q).1 + 2 ^ (take d q).2.1 * hi ((take d q).2.2 ++ b) := by
  intro d
  induction d with
  | zero =>
    intro q
    cases q with
    | nil => simp [take, hi, len]
    | cons g q =>
      have := Nat.two_pow_pos g
      simp only [take, hi, len, Nat.one_shiftLeft, Nat.pow_succ, List.cons_append]
      refine ⟨by omega, by grind, trivial, fun b => by grind⟩
  | succ d ih =>
    intro q
    obtain ⟨h1, h2, h3, h4⟩ := ih q
    rw [take]
    generalize take d q = r at *
    obtain ⟨a, l, q1⟩ := r
    simp only at *
    cases q1 with
    | nil => exact ⟨h1, h2, h3, h4⟩
    | cons g q1 =>
      obtain ⟨k1, k2, k3, k4⟩ := ih (g :: q1)
      simp only
      generalize take d (g :: q1) = r at *
      obtain ⟨b, m, q2⟩ := r
      simp only [Nat.shiftLeft_eq] at *
      have hle : 2 ^ l * (b + 1) ≤ 2 ^ l * 2 ^ m := Nat.mul_le_mul_left _ k1
      refine ⟨by rw [Nat.pow_add]; grind, by rw [h2, k2, Nat.pow_add]; grind, by omega, fun c => ?_⟩
      rw [h4, k4, Nat.pow_add]; grind

/-- Take 2^d gaps into the window. -/
def grow (d : Nat) (s : St F) : St F :=
  let (f, b) := match s.front with
    | [] => (s.back.reverse, [])
    | g :: f => (g :: f, s.back)
  match take d f with
  | (a, l, f) => ⟨s.fl, s.n, s.w + a <<< s.L, s.L + l, f, b⟩

theorem grow_sound (d : Nat) (s : St F) (h : s.Ok) :
    (grow d s).Ok ∧ (grow d s).fl = s.fl ∧ (grow d s).n = s.n ∧ (grow d s).N = s.N := by
  obtain ⟨fl, n, w, L, f, b⟩ := s
  obtain ⟨h1, h2⟩ := h
  have key : ∀ f' b' : List Nat, f' ++ b'.reverse = f ++ b.reverse →
      let s' : St F := ⟨fl, n, w + (take d f').1 <<< L, L + (take d f').2.1, (take d f').2.2, b'⟩
      s'.Ok ∧ s'.fl = fl ∧ s'.n = n ∧ s'.N = w + 2 ^ L * hi (f ++ b.reverse) := by
    intro f' b' e
    obtain ⟨k1, k2, k3, k4⟩ := take_spec d f'
    have k4 := k4 b'.reverse
    simp only [St.Ok, St.N, St.q] at *
    rw [← e, len_append] at h2
    rw [← e, k4]
    generalize take d f' = r at *
    obtain ⟨a, l, q⟩ := r
    simp only [Nat.shiftLeft_eq, len_append] at *
    have hle : 2 ^ L * (a + 1) ≤ 2 ^ L * 2 ^ l := Nat.mul_le_mul_left _ k1
    refine ⟨⟨by rw [Nat.pow_add]; grind, by omega⟩, trivial, trivial, by rw [Nat.pow_add]; grind⟩
  cases f with
  | nil => exact key b.reverse [] (by simp)
  | cons g f => exact key (g :: f) b rfl

/-! ## Writing digits back -/

/-- A digit 0 below the queue. -/
def bump : List Nat → List Nat
  | [] => []
  | g :: q => (g + 1) :: q

/-- The `l` digits of `x` below the queue, one at a time. -/
def put1 : Nat → Nat → List Nat → List Nat
  | 0, _, q => q
  | l + 1, x, q => if x % 2 = 1 then 0 :: put1 l (x / 2) q else bump (put1 l (x / 2) q)

/-- The same by halves, at most `d` times. -/
def put : Nat → Nat → Nat → List Nat → List Nat
  | 0, l, x, q => put1 l x q
  | d + 1, l, x, q =>
    if l ≤ 60 then put1 l x q else
      let m := l / 2
      let y := x >>> m
      put d m (x - y <<< m) (put d (l - m) y q)

/-- `q'` is `q` with the `l` digits of `x` below it. -/
def Below (l x : Nat) (q q' : List Nat) : Prop :=
  q' ≠ [] ∧ len q' = l + len q ∧ ∀ b, hi (q' ++ b) = x + 2 ^ l * hi (q ++ b)

theorem put1_spec : ∀ (l x : Nat) (q : List Nat), q ≠ [] → x < 2 ^ l → Below l x q (put1 l x q)
  | 0, x, q, hq, hx => by
    obtain rfl : x = 0 := by simpa using hx
    exact ⟨hq, by simp [put1], by simp [put1]⟩
  | l + 1, x, q, hq, hx => by
    rw [Nat.pow_succ] at hx
    obtain ⟨h1, h2, h3⟩ := put1_spec l (x / 2) q hq (by omega)
    rw [put1]
    split
    · refine ⟨by simp, by simp only [len]; omega, fun b => ?_⟩
      simp only [List.cons_append, hi, h3 b, Nat.pow_succ, Nat.pow_zero]
      have : x = 2 * (x / 2) + 1 := by omega
      grind
    · generalize put1 l (x / 2) q = r at *
      cases r with
      | nil => exact absurd rfl h1
      | cons g r =>
        refine ⟨by simp [bump], by simp only [bump, len] at *; omega, fun b => ?_⟩
        have h3 := h3 b
        simp only [bump, List.cons_append, hi, Nat.pow_succ] at *
        have : x = 2 * (x / 2) := by omega
        grind

theorem put_spec : ∀ (d l x : Nat) (q : List Nat), q ≠ [] → x < 2 ^ l → Below l x q (put d l x q)
  | 0, l, x, q, hq, hx => put1_spec l x q hq hx
  | d + 1, l, x, q, hq, hx => by
    rw [put]
    split
    · exact put1_spec l x q hq hx
    · have hp := Nat.two_pow_pos (l / 2)
      have e : 2 ^ l = 2 ^ (l / 2) * 2 ^ (l - l / 2) := by rw [← Nat.pow_add]; congr 1; omega
      simp only [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
      have h0 : x - x / 2 ^ (l / 2) * 2 ^ (l / 2) = x % 2 ^ (l / 2) := by
        have := Nat.div_add_mod x (2 ^ (l / 2)); rw [Nat.mul_comm] at this; omega
      rw [h0]
      obtain ⟨a1, a2, a3⟩ := put_spec d (l - l / 2) (x / 2 ^ (l / 2)) q hq
        (by rw [Nat.div_lt_iff_lt_mul hp, Nat.mul_comm]; omega)
      obtain ⟨b1, b2, b3⟩ := put_spec d (l / 2) (x % 2 ^ (l / 2)) _ a1 (Nat.mod_lt _ hp)
      refine ⟨b1, by omega, fun b => ?_⟩
      rw [b3 b, a3 b, e]
      have := Nat.div_add_mod x (2 ^ (l / 2))
      grind

/-- Move the back of the queue to the front if the front is empty. -/
def refill (s : St F) : St F :=
  match s.front with
  | [] => ⟨s.fl, s.n, s.w, s.L, s.back.reverse, []⟩
  | g :: f => ⟨s.fl, s.n, s.w, s.L, g :: f, s.back⟩

theorem refill_q (s : St F) : (refill s).q = s.q := by
  obtain ⟨fl, n, w, L, f, b⟩ := s
  cases f <;> simp [refill, St.q]

theorem refill_eq (s : St F) :
    (refill s).fl = s.fl ∧ (refill s).n = s.n ∧ (refill s).w = s.w ∧ (refill s).L = s.L := by
  obtain ⟨fl, n, w, L, f, b⟩ := s
  cases f <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- Keep only 60 digits in a window whose queue has a first gap. -/
def trim1 (s : St F) : St F :=
  match s.front with
  | [] => s
  | g :: f =>
    let y := s.w >>> 60
    ⟨s.fl, s.n, s.w - y <<< 60, 60, put 64 (s.L - 60) y (g :: f), s.back⟩

/-- Keep only 60 digits in a window of more than 120. -/
def trim (s : St F) : St F := if s.L ≤ 120 then s else trim1 (refill s)

theorem trim1_sound (s : St F) (h : s.Ok) (hL : ¬ s.L ≤ 120) :
    (trim1 s).Ok ∧ (trim1 s).fl = s.fl ∧ (trim1 s).n = s.n ∧ (trim1 s).N = s.N := by
  unfold trim1
  split
  · exact ⟨h, rfl, rfl, rfl⟩
  · rename_i g f hf
    obtain ⟨h1, h2⟩ := h
    have hp := Nat.two_pow_pos 60
    have e : 2 ^ s.L = 2 ^ 60 * 2 ^ (s.L - 60) := by rw [← Nat.pow_add]; congr 1; omega
    simp only [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    have h0 : s.w - s.w / 2 ^ 60 * 2 ^ 60 = s.w % 2 ^ 60 := by omega
    rw [h0]
    obtain ⟨-, a2, a3⟩ := put_spec 64 (s.L - 60) (s.w / 2 ^ 60) (g :: f) (by simp)
      (by rw [Nat.div_lt_iff_lt_mul hp, Nat.mul_comm]; omega)
    have a3 := a3 s.back.reverse
    simp only [St.Ok, St.N, St.q, hf, len_append] at *
    refine ⟨⟨Nat.mod_lt _ hp, by omega⟩, trivial, trivial, ?_⟩
    rw [a3, e]
    have := Nat.div_add_mod s.w (2 ^ 60)
    rw [Nat.mul_add, ← Nat.mul_assoc]; omega

theorem trim_sound (s : St F) (h : s.Ok) :
    (trim s).Ok ∧ (trim s).fl = s.fl ∧ (trim s).n = s.n ∧ (trim s).N = s.N := by
  unfold trim
  split
  · exact ⟨h, rfl, rfl, rfl⟩
  · rename_i hL
    obtain ⟨r1, r2, r3, r4⟩ := refill_eq s
    have rq := refill_q s
    obtain ⟨h1, h2, h3, h4⟩ := trim1_sound (refill s) (by unfold St.Ok; rw [rq, r2, r3, r4]; exact h) (by rw [r4]; exact hL)
    exact ⟨h1, by rw [h2, r1], by rw [h3, r2], by rw [h4]; unfold St.N; rw [rq, r3, r4]⟩

/-! ## The steps -/

/-- One step; the `d`-th try after a failure takes 2^d gaps. -/
def step2 (loc : F → Nat → Nat → Loc F) : Nat → Nat → St F → Option (St F)
  | 0, _, _ => none
  | k + 1, d, s =>
    match loc s.fl s.L s.w with
    | .ok fl P L w =>
      if L ≤ s.L ∧ 1 ≤ P ∧ w >>> L = 0 then
        some (trim ⟨fl, s.n + P, w, L, s.front, (P - 1 + (s.L - L)) :: s.back⟩)
      else step2 loc k (d + 1) (grow d s)
    | .no => step2 loc k (d + 1) (grow d s)

/-- `m` steps. -/
def run2 (loc : F → Nat → Nat → Loc F) (k : Nat) : Nat → St F → Option (St F)
  | 0, s => some s
  | m + 1, s => match step2 loc k 1 s with
    | some s' => run2 loc k m s'
    | none => none

/-- Take gaps until `good` holds, at most `m` times. -/
def seek2 (good : St F → Bool) : Nat → Nat → St F → Option (St F)
  | 0, _, _ => none
  | m + 1, d, s => if good s then some s else seek2 good m (d + 1) (grow d s)

theorem step2_sound {loc : F → Nat → Nat → Loc F} {P : F → Nat → Nat → Prop} (hl : Sound loc P) :
    ∀ (k d : Nat) (s s' : St F), s.Ok → P s.fl s.N s.n → step2 loc k d s = some s' → s'.Ok ∧ P s'.fl s'.N s'.n := by
  intro k
  induction k with
  | zero => intro d s s' _ _ h; simp [step2] at h
  | succ k ih =>
    intro d s s' hok hP h
    have next : step2 loc k (d + 1) (grow d s) = some s' → s'.Ok ∧ P s'.fl s'.N s'.n := by
      intro h
      obtain ⟨h1, h2, h3, h4⟩ := grow_sound d s hok
      exact ih _ _ s' h1 (by rw [h2, h3, h4]; exact hP) h
    rw [step2] at h
    split at h
    · rename_i fl p L w hloc
      split at h
      · rename_i hc
        simp only [Option.some.injEq] at h
        subst h
        -- the state before `trim` is what `step` gives
        have hs : step loc 1 s = some ⟨fl, s.n + p, w, L, s.front, (p - 1 + (s.L - L)) :: s.back⟩ := by
          rw [step, hloc]; simp only [hc, and_self, ite_true]
        obtain ⟨a1, a2⟩ := step_sound hl 1 s _ hok hP hs
        obtain ⟨b1, b2, b3, b4⟩ := trim_sound _ a1
        exact ⟨b1, by rw [b2, b3, b4]; exact a2⟩
      · exact next h
    · exact next h

theorem run2_sound {loc : F → Nat → Nat → Loc F} {P : F → Nat → Nat → Prop} (hl : Sound loc P) (k : Nat) :
    ∀ (m : Nat) (s s' : St F), s.Ok → P s.fl s.N s.n → run2 loc k m s = some s' → s'.Ok ∧ P s'.fl s'.N s'.n := by
  intro m
  induction m with
  | zero => intro s s' h1 h2 h; simp only [run2, Option.some.injEq] at h; subst h; exact ⟨h1, h2⟩
  | succ m ih =>
    intro s s' h1 h2 h
    rw [run2] at h
    split at h
    · rename_i s1 hs
      obtain ⟨a, b⟩ := step2_sound hl k 1 s s1 h1 h2 hs
      exact ih s1 s' a b h
    · cases h

theorem seek2_sound (good : St F → Bool) : ∀ (m d : Nat) (s s' : St F), s.Ok → seek2 good m d s = some s' →
    s'.Ok ∧ s'.fl = s.fl ∧ s'.n = s.n ∧ s'.N = s.N ∧ good s' = true := by
  intro m
  induction m with
  | zero => intro d s s' _ h; simp [seek2] at h
  | succ m ih =>
    intro d s s' h1 h
    rw [seek2] at h
    split at h
    · rename_i hg
      simp only [Option.some.injEq] at h; subst h; exact ⟨h1, rfl, rfl, rfl, hg⟩
    · obtain ⟨a1, a2, a3, a4⟩ := grow_sound d s h1
      obtain ⟨b1, b2, b3, b4, b5⟩ := ih _ _ s' a1 h
      exact ⟨b1, by rw [b2, a2], by rw [b3, a3], by rw [b4, a4], b5⟩

end TM.GapQueue
