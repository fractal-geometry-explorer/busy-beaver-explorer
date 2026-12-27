import TM

/-!
# Maps that read the low digits and write one digit at the top, run with a queue of blocks

A step of the map takes a number `N` of `n + 1` binary digits, replaces its low digits by fewer ones, and writes one new
digit 1 at position `n' = n + P`, the new top.  `N` is kept as a window of low digits (`w`, `L` digits) and a queue: gaps
(`0^g 1`, the digits written by earlier steps) and numbers with their lengths.

`loc fl L w` is the step on the window: `ok fl' P L' w'`, or `no` if it needs more digits.  Here a step may eat millions
of digits at once, so a window that is too short is doubled (`pull`: `gather` takes the blocks, `merge` puts them
together in rounds), and what a step leaves over goes back to the queue as one block, which `gather` halves again when
only a piece of it is wanted.

`run_sound`: a statement `P fl N n` that `loc` preserves, whatever stands above the window, holds after any run.
-/

namespace H132322.Queue

theorem pow_pos' (n : Nat) : 0 < 2 ^ n := Nat.two_pow_pos n

/-- The answer of a step on the window. -/
inductive Loc
  | no
  | ok (fl : Bool) (P L w : Nat)

/-- The digits above the window, lowest first. -/
inductive Q
  | nil
  | gap (g : Nat) (t : Q)
  | num (L w : Nat) (t : Q)

namespace Q

def val : Q → Nat
  | nil => 0
  | gap g t => 2 ^ g * (1 + 2 * t.val)
  | num L w t => w + 2 ^ L * t.val

def len : Q → Nat
  | nil => 0
  | gap g t => g + 1 + t.len
  | num L _ t => L + t.len

def Ok : Q → Prop
  | nil => True
  | gap _ t => t.Ok
  | num L w t => w < 2 ^ L ∧ t.Ok

/-- The queue followed by the gaps of a list. -/
def app : Q → List Nat → Q
  | nil, [] => nil
  | nil, g :: l => gap g (app nil l)
  | gap g t, l => gap g (t.app l)
  | num L w t, l => num L w (t.app l)
termination_by q l => (sizeOf q, l.length)

def ofBack : List Nat → Q → Q
  | [], q => q
  | g :: l, q => ofBack l (gap g q)

theorem mul_add_lt {a b x y : Nat} (hx : x < 2 ^ a) (hy : y < 2 ^ b) : x + 2 ^ a * y < 2 ^ (a + b) := by
  have := Nat.mul_le_mul_left (2 ^ a) (show y + 1 ≤ 2 ^ b from hy)
  rw [Nat.mul_add] at this
  rw [Nat.pow_add]; omega

theorem val_lt : ∀ q : Q, q.Ok → q.val < 2 ^ q.len
  | nil, _ => by simp [val, len]
  | gap g t, h => by
    have := val_lt t h
    simp only [val, len]
    rw [Nat.pow_add, Nat.pow_succ, Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (pow_pos' g)
  | num L w t, h => mul_add_lt h.1 (val_lt t h.2)

theorem app_nil (q : Q) : q.app [] = q := by induction q <;> simp_all [app]

theorem ofBack_eq : ∀ (b l : List Nat), ofBack b (nil.app l) = nil.app (b.reverse ++ l)
  | [], l => rfl
  | g :: b, l => by
    have := ofBack_eq b (g :: l)
    rw [app] at this
    simp [ofBack, this]

theorem ok_app (l : List Nat) (q : Q) (h : q.Ok) : (q.app l).Ok := by
  induction q with
  | nil => induction l with
    | nil => rw [app_nil]; exact h
    | cons g l ih => rw [app]; exact ih
  | gap g t ih => rw [app]; exact ih h
  | num L w t ih => rw [app]; exact ⟨h.1, ih h.2⟩

theorem len_snoc (g : Nat) (l : List Nat) (q : Q) : (q.app (l ++ [g])).len = (q.app l).len + g + 1 := by
  induction q with
  | nil => induction l with
    | nil => simp [app, len]
    | cons a l ih => simp only [List.cons_append, app, len, ih]; omega
  | gap a t ih => simp only [app, len, ih]; omega
  | num L w t ih => simp only [app, len, ih]; omega

theorem val_snoc (g : Nat) (l : List Nat) (q : Q) :
    (q.app (l ++ [g])).val = (q.app l).val + 2 ^ ((q.app l).len + g) := by
  have gp : ∀ (a : Nat) (t t' : Q), t'.val = t.val + 2 ^ (t.len + g) →
      (gap a t').val = (gap a t).val + 2 ^ ((gap a t).len + g) := by
    intro a t t' h
    simp only [val, len, h]
    rw [show a + 1 + t.len + g = a + 1 + (t.len + g) by omega, Nat.pow_add 2 (a + 1), Nat.pow_succ]
    grind
  induction q with
  | nil => induction l with
    | nil => simp [app, val, len]
    | cons a l ih => simp only [List.cons_append, app]; exact gp _ _ _ ih
  | gap a t ih => simp only [app]; exact gp _ _ _ ih
  | num L w t ih =>
    simp only [app, val, len, ih]
    rw [Nat.add_assoc L, Nat.pow_add 2 L]; grind

end Q

/-! ## Taking blocks -/

/-- Blocks taken from the queue, highest first. -/
def rval : List (Nat × Nat) → Nat
  | [] => 0
  | (_, w) :: t => rval t + 2 ^ (t.map (·.1)).sum * w

def rlen (l : List (Nat × Nat)) : Nat := (l.map (·.1)).sum

def ROk (l : List (Nat × Nat)) : Prop := ∀ p ∈ l, p.2 < 2 ^ p.1

/-- Take blocks until they have `need` digits; a block that is much longer is halved. -/
def gather : Nat → Nat → Q → List (Nat × Nat) → List (Nat × Nat) × Q
  | 0, _, q, acc => (acc, q)
  | _ + 1, 0, q, acc => (acc, q)
  | _ + 1, _ + 1, .nil, acc => (acc, .nil)
  | f + 1, m + 1, .gap g t, acc => gather f (m - g) t ((g + 1, 1 <<< g) :: acc)
  | f + 1, m + 1, .num L w t, acc =>
    if 2 * m < L ∧ 1000 < L then
      gather f (m + 1) (.num (L / 2) (w &&& (1 <<< (L / 2) - 1)) (.num (L - L / 2) (w >>> (L / 2)) t)) acc
    else gather f (m + 1 - L) t ((L, w) :: acc)

/-- Put neighbours together. -/
def pairs : List (Nat × Nat) → List (Nat × Nat)
  | (a, x) :: (b, y) :: t => (b + a, y + x <<< b) :: pairs t
  | l => l

/-- Put all blocks together. -/
def merge : Nat → List (Nat × Nat) → Nat × Nat
  | _, [] => (0, 0)
  | _, [p] => p
  | 0, l => (rlen l, rval l)
  | f + 1, l => merge f (pairs l)

theorem rval_lt : ∀ l, ROk l → rval l < 2 ^ rlen l
  | [], _ => by simp [rval, rlen]
  | (a, x) :: t, h => by
    have := Q.mul_add_lt (rval_lt t fun p hp => h p (by simp [hp])) (h (a, x) (by simp))
    simpa only [rval, rlen, List.map_cons, List.sum_cons, Nat.add_comm a] using this

theorem gather_ok : ∀ (f m : Nat) (q : Q) (acc : List (Nat × Nat)), q.Ok → ROk acc →
    let r := gather f m q acc
    r.2.Ok ∧ ROk r.1 ∧ rlen r.1 + r.2.len = rlen acc + q.len ∧
      rval r.1 + 2 ^ rlen r.1 * r.2.val = rval acc + 2 ^ rlen acc * q.val
  | 0, m, q, acc, h1, h2 => by simp only [gather]; exact ⟨h1, h2, trivial, trivial⟩
  | f + 1, 0, q, acc, h1, h2 => by simp only [gather]; exact ⟨h1, h2, trivial, trivial⟩
  | f + 1, m + 1, .nil, acc, h1, h2 => by simp only [gather]; exact ⟨h1, h2, trivial, trivial⟩
  | f + 1, m + 1, .gap g t, acc, h1, h2 => by
    simp only [gather]
    have h3 : ROk ((g + 1, 1 <<< g) :: acc) := by
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · simp only [Nat.one_shiftLeft]; exact Nat.pow_lt_pow_right (by omega) (by omega)
      · exact h2 p hp
    obtain ⟨a, b, c, d⟩ := gather_ok f (m - g) t _ h1 h3
    refine ⟨a, b, ?_, ?_⟩
    · rw [c]; simp only [rlen, List.map_cons, List.sum_cons, Q.len]; omega
    · rw [d]
      simp only [rlen, rval, List.map_cons, List.sum_cons, Q.val, Nat.one_shiftLeft]
      rw [Nat.pow_add, Nat.pow_succ]; grind
  | f + 1, m + 1, .num L w t, acc, h1, h2 => by
    simp only [gather]
    split
    · rename_i hc
      have hp := pow_pos' (L / 2)
      have e : 2 ^ L = 2 ^ (L / 2) * 2 ^ (L - L / 2) := by rw [← Nat.pow_add]; congr 1; omega
      have hw : w / 2 ^ (L / 2) < 2 ^ (L - L / 2) := Nat.div_lt_of_lt_mul (by rw [← e]; exact h1.1)
      have h3 : (Q.num (L / 2) (w &&& (1 <<< (L / 2) - 1)) (.num (L - L / 2) (w >>> (L / 2)) t)).Ok := by
        rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
        exact ⟨Nat.mod_lt _ hp, hw, h1.2⟩
      obtain ⟨a, b, c, d⟩ := gather_ok f (m + 1) _ acc h3 h2
      refine ⟨a, b, ?_, ?_⟩
      · rw [c]; simp only [Q.len]; omega
      · rw [d]; congr 2
        simp only [Q.val]
        rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, e]
        have := Nat.mod_add_div w (2 ^ (L / 2))
        grind
    · have h3 : ROk ((L, w) :: acc) := by
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact h1.1
        · exact h2 p hp
      obtain ⟨a, b, c, d⟩ := gather_ok f (m + 1 - L) t _ h1.2 h3
      refine ⟨a, b, ?_, ?_⟩
      · rw [c]; simp only [rlen, List.map_cons, List.sum_cons, Q.len]; omega
      · rw [d]
        simp only [rlen, rval, List.map_cons, List.sum_cons, Q.val]
        rw [Nat.pow_add]; grind

theorem pairs_ok : ∀ l, ROk l → ROk (pairs l) ∧ rlen (pairs l) = rlen l ∧ rval (pairs l) = rval l
  | [], h => ⟨h, rfl, rfl⟩
  | [p], h => ⟨h, rfl, rfl⟩
  | (a, x) :: (b, y) :: t, h => by
    obtain ⟨h1, h2, h3⟩ := pairs_ok t fun p hp => h p (by simp [hp])
    simp only [rlen] at h2
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · simp only [Nat.shiftLeft_eq]
        rw [Nat.mul_comm]
        exact Q.mul_add_lt (h (b, y) (by simp)) (h (a, x) (by simp))
      · exact h1 p hp
    · simp only [pairs, rlen, List.map_cons, List.sum_cons, h2]; omega
    · simp only [pairs, rval, List.map_cons, List.sum_cons, h2, h3, Nat.shiftLeft_eq]
      rw [Nat.pow_add]; grind

theorem merge_ok : ∀ (f : Nat) (l : List (Nat × Nat)), ROk l →
    (merge f l).1 = rlen l ∧ (merge f l).2 = rval l
  | f, [], _ => by cases f <;> exact ⟨rfl, rfl⟩
  | f, [p], _ => by cases f <;> simp [merge, rlen, rval]
  | 0, _ :: _ :: _, _ => ⟨rfl, rfl⟩
  | f + 1, p :: q :: t, h => by
    obtain ⟨h1, h2, h3⟩ := pairs_ok _ h
    have := merge_ok f _ h1
    rw [h2, h3] at this
    exact this

/-! ## The state and one step -/

/-- Flag, n, the window, and the queue: `front`, then the gaps `back` in reverse order. -/
structure St where
  fl : Bool
  n : Nat
  w : Nat
  L : Nat
  front : Q
  back : List Nat

def St.q (s : St) : Q := s.front.app s.back.reverse

/-- The number N of a state. -/
def St.N (s : St) : Nat := s.w + 2 ^ s.L * s.q.val

def St.Ok (s : St) : Prop := s.w < 2 ^ s.L ∧ s.front.Ok ∧ s.L + s.q.len = s.n + 1

/-- Make the window at least twice as long (or shorter at the end of `front`). -/
def pull : St → Option St
  | ⟨_, _, _, _, .nil, []⟩ => none
  | ⟨fl, n, w, L, .nil, g :: b⟩ => some ⟨fl, n, w, L, Q.ofBack (g :: b) .nil, []⟩
  | ⟨fl, n, w, L, f, b⟩ =>
    let r := gather (2 ^ 60) (max L 500) f []
    let m := merge 64 r.1
    some ⟨fl, n, w + m.2 <<< L, L + m.1, r.2, b⟩

/-- Leave at most 2000 digits in the window. -/
def cut (s : St) : St :=
  if 3000 < s.L then
    ⟨s.fl, s.n, s.w &&& (1 <<< 2000 - 1), 2000, .num (s.L - 2000) (s.w >>> 2000) s.front, s.back⟩
  else s

/-- One step of the map, with at most `k` pulls. -/
def step (loc : Bool → Nat → Nat → Loc) : Nat → St → Option St
  | 0, _ => none
  | k + 1, s =>
    match loc s.fl s.L s.w with
    | .ok fl P L w =>
      if L ≤ s.L ∧ 1 ≤ P ∧ w >>> L = 0 then
        some (cut ⟨fl, s.n + P, w, L, s.front, (P - 1 + (s.L - L)) :: s.back⟩)
      else none
    | .no => match pull s with
      | some s' => step loc k s'
      | none => none

/-- `m` steps. -/
def run (loc : Bool → Nat → Nat → Loc) : Nat → St → Option St
  | 0, s => some s
  | m + 1, s => match step loc 200 s with
    | some s' => run loc m s'
    | none => none

/-! ## Soundness -/

theorem app_num (L w : Nat) (q : Q) (l : List Nat) : (Q.num L w q).app l = .num L w (q.app l) := by rw [Q.app]

theorem val_app_congr {a b : Q} (l : List Nat) (x k : Nat)
    (hl : k + b.len = a.len) (hv : x + 2 ^ k * b.val = a.val) :
    k + (b.app l.reverse).len = (a.app l.reverse).len ∧ x + 2 ^ k * (b.app l.reverse).val = (a.app l.reverse).val := by
  induction l with
  | nil => simp only [List.reverse_nil, Q.app_nil]; exact ⟨hl, hv⟩
  | cons g l ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [List.reverse_cons, Q.len_snoc, Q.len_snoc, Q.val_snoc, Q.val_snoc, ← h1, ← h2]
    refine ⟨by omega, ?_⟩
    rw [Nat.add_assoc k, Nat.pow_add 2 k]; grind

theorem pull_sound (s s' : St) (h : s.Ok) (hp : pull s = some s') :
    s'.Ok ∧ s'.fl = s.fl ∧ s'.n = s.n ∧ s'.N = s.N := by
  have main : ∀ (fl : Bool) (n w L : Nat) (f : Q) (b : List Nat), (St.mk fl n w L f b).Ok →
      some (St.mk fl n (w + (merge 64 (gather (2 ^ 60) (max L 500) f []).1).2 <<< L)
        (L + (merge 64 (gather (2 ^ 60) (max L 500) f []).1).1) (gather (2 ^ 60) (max L 500) f []).2 b) = some s' →
      s'.Ok ∧ s'.fl = fl ∧ s'.n = n ∧ s'.N = (St.mk fl n w L f b).N := by
    intro fl n w L f b h hp
    obtain ⟨h1, h2, h3⟩ := h
    simp only [St.q] at h1 h2 h3
    obtain ⟨g1, g2, g3, g4⟩ := gather_ok (2 ^ 60) (max L 500) f [] h2 (by intro p hp; cases hp)
    generalize gather (2 ^ 60) (max L 500) f [] = r at *
    obtain ⟨m1, m2⟩ := merge_ok 64 r.1 g2
    rw [m1, m2] at hp
    simp only [Option.some.injEq] at hp
    subst hp
    obtain ⟨a1, a2⟩ := val_app_congr (a := f) (b := r.2) b (rval r.1) (rlen r.1)
      (by simpa [rlen] using g3) (by simpa [rval, rlen] using g4)
    refine ⟨⟨?_, g1, ?_⟩, rfl, rfl, ?_⟩
    · simp only [Nat.shiftLeft_eq]
      rw [Nat.mul_comm]
      exact Q.mul_add_lt h1 (rval_lt _ g2)
    · simp only [St.q]; omega
    · simp only [St.N, St.q, Nat.shiftLeft_eq, ← a2]
      rw [Nat.pow_add]; grind
  obtain ⟨fl, n, w, L, f, b⟩ := s
  cases f with
  | nil =>
    cases b with
    | nil => cases hp
    | cons g b =>
      simp only [pull, Option.some.injEq] at hp
      subst hp
      have e : Q.ofBack (g :: b) .nil = Q.nil.app (g :: b).reverse := by
        have := Q.ofBack_eq (g :: b) []
        rwa [Q.app_nil, List.append_nil] at this
      obtain ⟨h1, h2, h3⟩ := h
      refine ⟨⟨h1, ?_, ?_⟩, rfl, rfl, ?_⟩
      · show Q.Ok (Q.ofBack (g :: b) .nil); rw [e]; exact Q.ok_app _ _ trivial
      · simp only [St.q, List.reverse_nil, Q.app_nil, e] at h3 ⊢; exact h3
      · simp only [St.N, St.q, List.reverse_nil, Q.app_nil, e]
  | gap g t => exact main _ _ _ _ _ _ h hp
  | num a x t => exact main _ _ _ _ _ _ h hp

set_option exponentiation.threshold 3000 in
theorem cut_sound (s : St) (h : s.Ok) : (cut s).Ok ∧ (cut s).fl = s.fl ∧ (cut s).n = s.n ∧ (cut s).N = s.N := by
  unfold cut
  split
  · rename_i hL
    obtain ⟨h1, h2, h3⟩ := h
    simp only [St.q] at h3
    have hs : s.L = 2000 + (s.L - 2000) := by omega
    have e : 2 ^ s.L = 2 ^ 2000 * 2 ^ (s.L - 2000) := by rw [← Nat.pow_add, ← hs]
    rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
    refine ⟨⟨Nat.mod_lt _ (pow_pos' _), ⟨Nat.div_lt_of_lt_mul (by rw [← e]; exact h1), h2⟩, ?_⟩, rfl, rfl, ?_⟩
    · simp only [St.q, app_num, Q.len]; omega
    · simp only [St.N, St.q, app_num, Q.val, e]
      have := Nat.mod_add_div s.w (2 ^ 2000)
      generalize 2 ^ 2000 = T at *
      grind
  · exact ⟨h, rfl, rfl, rfl⟩

/-- `loc` preserves `P`, whatever number `Z` stands above the window. -/
def Sound (loc : Bool → Nat → Nat → Loc) (P : Bool → Nat → Nat → Prop) : Prop :=
  ∀ fl L w fl' p L' w' Z n, loc fl L w = .ok fl' p L' w' → w < 2 ^ L → L ≤ n + 1 → Z < 2 ^ (n + 1 - L) → 1 ≤ p →
    L' ≤ L → P fl (w + 2 ^ L * Z) n → P fl' (w' + 2 ^ L' * Z + 2 ^ (n + p)) (n + p)

theorem step_sound {loc : Bool → Nat → Nat → Loc} {P : Bool → Nat → Nat → Prop} (hl : Sound loc P) :
    ∀ (k : Nat) (s s' : St), s.Ok → P s.fl s.N s.n → step loc k s = some s' → s'.Ok ∧ P s'.fl s'.N s'.n := by
  intro k
  induction k with
  | zero => intro s s' _ _ h; simp [step] at h
  | succ k ih =>
    intro s s' hok hP h
    rw [step] at h
    split at h
    · rename_i fl p L w hloc
      split at h
      · rename_i hc
        obtain ⟨hL, hp, hw⟩ := hc
        simp only [Option.some.injEq] at h
        subst h
        obtain ⟨o1, o2, o3⟩ := hok
        have hw' : w < 2 ^ L := by
          rw [Nat.shiftRight_eq_div_pow] at hw
          exact (Nat.div_eq_zero_iff_lt (pow_pos' L)).mp hw
        have hz : s.q.val < 2 ^ s.q.len := Q.val_lt _ (Q.ok_app _ _ o2)
        rw [show s.q.len = s.n + 1 - s.L by omega] at hz
        have := hl s.fl s.L s.w fl p L w s.q.val s.n hloc o1 (by omega) hz hp hL hP
        have hq : St.q ⟨fl, s.n + p, w, L, s.front, (p - 1 + (s.L - L)) :: s.back⟩
            = s.front.app (s.back.reverse ++ [p - 1 + (s.L - L)]) := by simp [St.q]
        obtain ⟨c1, c2, c3, c4⟩ := cut_sound ⟨fl, s.n + p, w, L, s.front, (p - 1 + (s.L - L)) :: s.back⟩ (by
          refine ⟨hw', o2, ?_⟩
          rw [hq, Q.len_snoc]
          show L + (s.q.len + _ + 1) = _
          simp only; omega)
        refine ⟨c1, ?_⟩
        rw [c2, c3, c4]
        simp only [St.N, hq, Q.val_snoc]
        show P fl (w + 2 ^ L * (s.q.val + 2 ^ (s.q.len + _))) (s.n + p)
        rw [Nat.mul_add, ← Nat.pow_add, show L + (s.q.len + (p - 1 + (s.L - L))) = s.n + p by omega, ← Nat.add_assoc]
        exact this
      · cases h
    · split at h
      · rename_i s1 hp
        obtain ⟨h1, h2, h3, h4⟩ := pull_sound s s1 hok hp
        exact ih s1 s' h1 (by rw [h2, h3, h4]; exact hP) h
      · cases h

theorem run_sound {loc : Bool → Nat → Nat → Loc} {P : Bool → Nat → Nat → Prop} (hl : Sound loc P) :
    ∀ (m : Nat) (s s' : St), s.Ok → P s.fl s.N s.n → run loc m s = some s' → s'.Ok ∧ P s'.fl s'.N s'.n := by
  intro m
  induction m with
  | zero => intro s s' h1 h2 h; simp only [run, Option.some.injEq] at h; subst h; exact ⟨h1, h2⟩
  | succ m ih =>
    intro s s' h1 h2 h
    rw [run] at h
    split at h
    · rename_i s1 hs
      obtain ⟨a, b⟩ := step_sound hl 200 s s1 h1 h2 hs
      exact ih s1 s' a b h
    · cases h

end H132322.Queue
