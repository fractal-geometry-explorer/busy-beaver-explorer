/-!
# Maps that read the low digits and write one digit at the top, run with a queue

Some machines come down to a map on states (flags, N, n), N a number of n + 1 binary digits, where one step

* looks only at the lowest digits of N (how many depends on the digits themselves),
* replaces them by fewer digits, so the rest of N moves down, and
* writes one new digit 1 at position n' = n + P, the top of the new number.

N has as many digits as n, and n grows at every step, so a direct run of k steps takes time and memory of order k^2.
But the ones of N are the digits the earlier steps wrote.  So N is kept as a window of low digits (`w`, `L` digits)
and a queue of the gaps between the ones above it: a step works on the window, takes gaps from the front of the queue
when the window is too short, and puts one gap at the back.  A step takes constant time on average.

`loc fl L w` is the step on the window: `ok fl' P L' w'` says that the window becomes `w'` with `L'` digits and n
grows by P; `no` asks for a longer window.  `run_sound` and `seek_sound` carry any statement `P fl N n` that `loc`
preserves (whatever stands above the window) from the start of a run to its end.
-/

namespace TM.GapQueue

/-- The answer of a step on the window. -/
inductive Loc (F : Type)
  | no
  | ok (fl : F) (P L w : Nat)

/-- A state: flags, n, the window, and the queue of gaps (front, and the back in reverse order). -/
structure St (F : Type) where
  fl : F
  n : Nat
  w : Nat
  L : Nat
  front : List Nat
  back : List Nat

/-- The number above the window: each gap `g` stands for the digits `0^g 1`. -/
def hi : List Nat → Nat
  | [] => 0
  | g :: q => 2 ^ g * (1 + 2 * hi q)

/-- The number of digits a queue stands for. -/
def len : List Nat → Nat
  | [] => 0
  | g :: q => g + 1 + len q

variable {F : Type}

def St.q (s : St F) : List Nat := s.front ++ s.back.reverse

/-- The number N of a state. -/
def St.N (s : St F) : Nat := s.w + 2 ^ s.L * hi s.q

def St.Ok (s : St F) : Prop := s.w < 2 ^ s.L ∧ s.L + len s.q = s.n + 1

/-- Take the lowest one above the window into it. -/
def pull : St F → Option (St F)
  | ⟨fl, n, w, L, g :: f, b⟩ => some ⟨fl, n, w + 1 <<< (L + g), L + g + 1, f, b⟩
  | ⟨fl, n, w, L, [], b⟩ => match b.reverse with
    | g :: f => some ⟨fl, n, w + 1 <<< (L + g), L + g + 1, f, []⟩
    | [] => none

/-- One step of the map, with at most `k` pulls. -/
def step (loc : F → Nat → Nat → Loc F) : Nat → St F → Option (St F)
  | 0, _ => none
  | k + 1, s =>
    match loc s.fl s.L s.w with
    | .ok fl P L w =>
      if L ≤ s.L ∧ 1 ≤ P ∧ w >>> L = 0 then some ⟨fl, s.n + P, w, L, s.front, (P - 1 + (s.L - L)) :: s.back⟩ else
        match pull s with
        | some s' => step loc k s'
        | none => none
    | .no => match pull s with
      | some s' => step loc k s'
      | none => none

/-- `m` steps. -/
def run (loc : F → Nat → Nat → Loc F) (k : Nat) : Nat → St F → Option (St F)
  | 0, s => some s
  | m + 1, s => match step loc k s with
    | some s' => run loc k m s'
    | none => none

/-- The first state from here on, among `m`, with `good`. -/
def seek (loc : F → Nat → Nat → Loc F) (k : Nat) (good : St F → Bool) : Nat → St F → Option (St F)
  | 0, _ => none
  | m + 1, s => if good s then some s else match step loc k s with
    | some s' => seek loc k good m s'
    | none => none

/-! ## Soundness -/

theorem len_append (a b : List Nat) : len (a ++ b) = len a + len b := by
  induction a with
  | nil => simp [len]
  | cons g a ih => simp only [List.cons_append, len, ih]; omega

theorem hi_snoc (q : List Nat) (g : Nat) : hi (q ++ [g]) = hi q + 2 ^ (len q + g) := by
  induction q with
  | nil => simp [hi, len]
  | cons a q ih =>
    simp only [List.cons_append, hi, len, ih]
    rw [show a + 1 + len q + g = a + 1 + (len q + g) by omega, Nat.pow_add 2 (a + 1), Nat.pow_succ]
    grind

theorem hi_lt (q : List Nat) : hi q < 2 ^ len q := by
  induction q with
  | nil => simp [hi, len]
  | cons a q ih =>
    simp only [hi, len]
    rw [Nat.pow_add, Nat.pow_succ, Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos a)

theorem pull_aux (fl : F) (n w L g : Nat) (f b' : List Nat) (s : St F) (hq : s.q = g :: (f ++ b'.reverse))
    (hs : s.fl = fl ∧ s.n = n ∧ s.w = w ∧ s.L = L) (h : s.Ok) :
    let s' : St F := ⟨fl, n, w + 1 <<< (L + g), L + g + 1, f, b'⟩
    s'.Ok ∧ s'.fl = s.fl ∧ s'.n = s.n ∧ s'.N = s.N := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hs
  simp only [St.Ok, St.N, hq] at *
  simp only [St.q, len, hi, Nat.one_shiftLeft] at *
  have e : 2 ^ (s.L + g) = 2 ^ s.L * 2 ^ g := Nat.pow_add ..
  have hle : 2 ^ s.L ≤ 2 ^ s.L * 2 ^ g := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos g)
  refine ⟨⟨by rw [Nat.pow_succ]; omega, by omega⟩, trivial, trivial, ?_⟩
  rw [Nat.pow_succ, e]; grind

theorem pull_sound (s s' : St F) (h : s.Ok) (hp : pull s = some s') :
    s'.Ok ∧ s'.fl = s.fl ∧ s'.n = s.n ∧ s'.N = s.N := by
  obtain ⟨fl, n, w, L, f, b⟩ := s
  cases f with
  | cons g f =>
    simp only [pull, Option.some.injEq] at hp
    subst hp
    exact pull_aux fl n w L g f b _ (by simp [St.q]) ⟨rfl, rfl, rfl, rfl⟩ h
  | nil =>
    simp only [pull] at hp
    split at hp
    · rename_i g f hb
      simp only [Option.some.injEq] at hp
      subst hp
      exact pull_aux fl n w L g f [] _ (by simp [St.q, hb]) ⟨rfl, rfl, rfl, rfl⟩ h
    · cases hp

/-- `loc` preserves `P`, whatever number `Z` stands above the window. -/
def Sound (loc : F → Nat → Nat → Loc F) (P : F → Nat → Nat → Prop) : Prop :=
  ∀ fl L w fl' p L' w' Z n, loc fl L w = .ok fl' p L' w' → w < 2 ^ L → L ≤ n + 1 → Z < 2 ^ (n + 1 - L) → 1 ≤ p →
    L' ≤ L → P fl (w + 2 ^ L * Z) n → P fl' (w' + 2 ^ L' * Z + 2 ^ (n + p)) (n + p)

theorem step_sound {loc : F → Nat → Nat → Loc F} {P : F → Nat → Nat → Prop} (hl : Sound loc P) :
    ∀ (k : Nat) (s s' : St F), s.Ok → P s.fl s.N s.n → step loc k s = some s' → s'.Ok ∧ P s'.fl s'.N s'.n := by
  intro k
  induction k with
  | zero => intro s s' _ _ h; simp [step] at h
  | succ k ih =>
    intro s s' hok hP h
    have next : (match pull s with | some s' => step loc k s' | none => none) = some s' →
        s'.Ok ∧ P s'.fl s'.N s'.n := by
      intro h
      split at h
      · rename_i s1 hp
        obtain ⟨h1, h2, h3, h4⟩ := pull_sound s s1 hok hp
        exact ih s1 s' h1 (by rw [h2, h3, h4]; exact hP) h
      · cases h
    rw [step] at h
    split at h
    · rename_i fl p L w hloc
      split at h
      · rename_i hc
        obtain ⟨hL, hp, hw⟩ := hc
        simp only [Option.some.injEq] at h
        subst h
        obtain ⟨o1, o2⟩ := hok
        have hw' : w < 2 ^ L := by
          rw [Nat.shiftRight_eq_div_pow] at hw
          exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos L)).mp hw
        have hlen : len s.q = s.n + 1 - s.L := by omega
        have hz := hi_lt s.q
        rw [hlen] at hz
        have := hl s.fl s.L s.w fl p L w (hi s.q) s.n hloc o1 (by omega) hz hp hL hP
        have hq : St.q ⟨fl, s.n + p, w, L, s.front, (p - 1 + (s.L - L)) :: s.back⟩ = s.q ++ [p - 1 + (s.L - L)] := by
          simp [St.q]
        refine ⟨⟨hw', ?_⟩, ?_⟩
        · rw [hq, len_append]; simp only [len]; omega
        · simp only [St.N, hq, hi_snoc]
          rw [Nat.mul_add, ← Nat.pow_add, show L + (len s.q + (p - 1 + (s.L - L))) = s.n + p by omega, ← Nat.add_assoc]
          exact this
      · exact next h
    · exact next h

theorem run_sound {loc : F → Nat → Nat → Loc F} {P : F → Nat → Nat → Prop} (hl : Sound loc P) (k : Nat) :
    ∀ (m : Nat) (s s' : St F), s.Ok → P s.fl s.N s.n → run loc k m s = some s' → s'.Ok ∧ P s'.fl s'.N s'.n := by
  intro m
  induction m with
  | zero => intro s s' h1 h2 h; simp only [run, Option.some.injEq] at h; subst h; exact ⟨h1, h2⟩
  | succ m ih =>
    intro s s' h1 h2 h
    rw [run] at h
    split at h
    · rename_i s1 hs
      obtain ⟨a, b⟩ := step_sound hl k s s1 h1 h2 hs
      exact ih s1 s' a b h
    · cases h

theorem seek_sound {loc : F → Nat → Nat → Loc F} {P : F → Nat → Nat → Prop} (hl : Sound loc P) (k : Nat)
    (good : St F → Bool) : ∀ (m : Nat) (s s' : St F), s.Ok → P s.fl s.N s.n → seek loc k good m s = some s' →
      s'.Ok ∧ P s'.fl s'.N s'.n ∧ good s' = true := by
  intro m
  induction m with
  | zero => intro s s' _ _ h; simp [seek] at h
  | succ m ih =>
    intro s s' h1 h2 h
    rw [seek] at h
    split at h
    · rename_i hg
      simp only [Option.some.injEq] at h; subst h; exact ⟨h1, h2, hg⟩
    · split at h
      · rename_i s1 hs
        obtain ⟨a, b⟩ := step_sound hl k s s1 h1 h2 hs
        exact ih s1 s' a b h
      · cases h

end TM.GapQueue
