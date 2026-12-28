import Cascade

/-! # Exact step counts of the halving cascade

`Cascade.lean` proves that the machine goes from `Wall ns` to `Wall ns'` whenever the cascade map `F` sends ns to
ns', with an unknown number of steps. Here the same pieces are chained with their exact step counts, which gives
`roundC ns`, the number of steps of one round as a function of the list:

* a first block 1 merges in 2x + 21 steps, where x is the second block;
* otherwise 4 steps at the wall, then for each value u + 2 halved: u + 2r² + 2er + 9r steps (r = ⌊u/2⌋, e = u mod 2),
  plus 7 when the halving was even and goes on into the next block, or, when it was odd and the round ends,
  2N + 29 for the run to the gap and back (N the next block after the carry) and the sweep back over the halved
  blocks (3 for a block 1, h + 2 for a block h ≥ 2).

`go k ns T` runs k rounds of the map and adds up their costs; `runs_of_go` turns a value of it into a run of the
machine from blank tape that does not halt. `Long.lean` evaluates it far, with compiled code. -/

namespace H95916

open TM

/-! ## The pieces, with their step counts -/

/-- Steps of r rounds of the halving (`Σ_{i<r} 2(2i + e) + 11`). -/
def roundsC (r e : Nat) : Nat := 2 * r * r + 2 * e * r + 9 * r

theorem roundsC_succ (r e : Nat) : roundsC (r + 1) e = (2 * (2 * r + e) + 11) + roundsC r e := by
  unfold roundsC
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_assoc]
  omega

theorem rounds_c (r : Nat) : ∀ (e k n : Nat) (L R : Tape),
    steps (roundsC r e) ⟨rep (2 * r + e) [true] (cons false (cons false (cons false (rep k [true] (cons false L))))),
        cons false (cons false (rep n [true] R)), .D⟩ =
      some ⟨rep e [true] (cons false (cons false (cons false (rep (k + r) [true] (cons false L))))),
        cons false (cons false (rep (n + r) [true] R)), .D⟩ := by
  induction r with
  | zero => intro e k n L R; simp [roundsC]
  | succ r ih =>
    intro e k n L R
    have h1 := halve k (2 * r + e) n L R
    have h2 := ih e (k + 1) (n + 1) L R
    have e1 : 2 * (r + 1) + e = 2 * r + e + 2 := by omega
    have e2 : k + 1 + r = k + (r + 1) := by omega
    have e3 : n + 1 + r = n + (r + 1) := by omega
    rw [e2, e3] at h2
    rw [e1, roundsC_succ]
    exact steps_seq trans h1 h2

/-- The halving of u + 2, in u + `roundsC` steps. -/
theorem halving_c (hs : List Nat) (u : Nat) (rest : List Nat) :
    steps (u + roundsC (u / 2) (u % 2)) (Hc hs u rest) = some ⟨rep (u % 2) [true] (cons false (cons false
        (cons false (rep (u / 2 + 1) [true] (cons false (cons false (lenc hs))))))),
      cons false (cons false (rep ((split rest).1 + u / 2) [true] (enc (split rest).2))), .D⟩ := by
  have h1 := d_run u (cons false (cons false (cons false (cons true (cons false (cons false (lenc hs))))))) (enc rest)
  have hd : u = 2 * (u / 2) + u % 2 := by omega
  have h2 := rounds_c (u / 2) (u % 2) 1 (split rest).1 (cons false (lenc hs)) (enc (split rest).2)
  rw [← hd, Nat.add_comm 1 (u / 2)] at h2
  unfold Hc
  rw [enc_split rest] at h1 ⊢
  exact steps_seq trans h1 h2

/-- Steps of one move of the sweep back, across a block h ≥ 1. -/
def swC (h : Nat) : Nat := if h = 1 then 3 else h + 2

/-- Steps of the sweep back across the blocks of a list. -/
def sumSw : List Nat → Nat
  | [] => 0
  | h :: hs => swC h + sumSw hs

theorem sweep_one_c (h : Nat) (hh : 1 ≤ h) (hs : List Nat) (R : Tape) :
    steps (swC h) (Sw (h :: hs) R) = some (Sw hs (rep (h - 1) [true] (cons false (cons false (cons true R))))) := by
  obtain ⟨c, rfl⟩ : ∃ c, h = c + 1 := ⟨h - 1, by omega⟩
  cases c with
  | zero =>
    have e : swC (0 + 1) = 3 := by simp [swC]
    rw [e]
    exact atom1 (lenc hs) R
  | succ c =>
    have e : swC (c + 1 + 1) = c + 4 := by unfold swC; split <;> omega
    rw [e]
    exact atom c (lenc hs) R

theorem sweep_c (hs : List Nat) (hv : ∀ x ∈ hs, 1 ≤ x) (R : Tape) :
    ∃ R', steps (sumSw hs) (Sw hs R) = some (Sw [] R') ∧
      cons false (cons false (cons true R')) = encPre hs.reverse (cons false (cons false (cons true R))) := by
  induction hs generalizing R with
  | nil => exact ⟨R, rfl, rfl⟩
  | cons h hs ih =>
    have hh := hv h (List.mem_cons_self ..)
    obtain ⟨R', h2, e2⟩ := ih (fun x hx => hv x (List.mem_cons_of_mem h hx))
      (rep (h - 1) [true] (cons false (cons false (cons true R))))
    refine ⟨R', steps_seq trans (sweep_one_c h hh hs R) h2, ?_⟩
    rw [e2, List.reverse_cons, encPre_append]
    obtain ⟨c, rfl⟩ : ∃ c, h = c + 1 := ⟨h - 1, by omega⟩
    rfl

theorem sweep_wall_c (hs : List Nat) (hv : ∀ x ∈ hs, 1 ≤ x) (R : Tape) :
    steps (sumSw hs + 2) (Sw hs R) =
      some ⟨blank, encPre hs.reverse (cons false (cons false (cons true R))), .A⟩ := by
  obtain ⟨R', h1, e1⟩ := sweep_c hs hv R
  rw [← e1]
  exact steps_seq trans h1 (wall_end R')

/-- The end of an odd halving, with its step count. -/
theorem odd_finish_c (hs : List Nat) (hv : ∀ x ∈ hs, 1 ≤ x) (k N : Nat) (rest : List Nat) :
    steps ((N + 20) + (N + 2 + 5) + (sumSw ((k + 1) :: hs) + 2))
      ⟨rep 1 [true] (cons false (cons false (cons false (rep (k + 1) [true] (cons false (cons false (lenc hs))))))),
        cons false (cons false (rep N [true] (enc rest))), .D⟩ =
      some (Wall (hs.reverse ++ (k + 1) :: (N + 4) :: ((split rest).1 + 1) :: (split rest).2)) := by
  have h1 := odd_run N (rep (k + 1) [true] (cons false (cons false (lenc hs)))) (enc rest)
  have e1 : rep N [true] (cons true (cons true (cons true (cons true (cons false (cons false
      (rep (k + 1) [true] (cons false (cons false (lenc hs)))))))))) =
      rep (N + 2 + 2) [true] (cons false (cons false (lenc ((k + 1) :: hs)))) := by
    rw [ones_cons, ones_cons, ones_cons, ones_cons]; rfl
  rw [e1] at h1
  rw [enc_split rest] at h1 ⊢
  have h2 := dgap (N + 2) (lenc ((k + 1) :: hs)) (rep (split rest).1 [true] (enc (split rest).2))
  have hv' : ∀ x ∈ (k + 1) :: hs, 1 ≤ x := by
    intro x hx; cases hx with
    | head => omega
    | tail _ hx => exact hv x hx
  have h3 := sweep_wall_c ((k + 1) :: hs) hv' (rep (N + 3) [true] (cons false (cons false (cons true
    (rep (split rest).1 [true] (enc (split rest).2))))))
  have e3 : encPre ((k + 1) :: hs).reverse (cons false (cons false (cons true (rep (N + 3) [true]
      (cons false (cons false (cons true (rep (split rest).1 [true] (enc (split rest).2))))))))) =
      enc (hs.reverse ++ (k + 1) :: (N + 4) :: ((split rest).1 + 1) :: (split rest).2) := by
    rw [List.reverse_cons, encPre_append]
    show encPre hs.reverse (enc ((k + 1) :: (N + 4) :: ((split rest).1 + 1) :: (split rest).2)) = _
    rw [encPre_enc]
  rw [e3] at h3
  exact steps_seq trans (steps_seq trans h1 h2) h3

/-! ## The cost of a cascade, as the map computes it -/

/-- Steps of the cascade past the end of the list (the same recursion as `tailM`). -/
def tailC (hs : List Nat) (u : Nat) : Nat :=
  if u % 2 = 1 then
    u + roundsC (u / 2) (u % 2) + ((0 + u / 2 + 20) + (0 + u / 2 + 2 + 5) + (sumSw ((u / 2 + 1) :: hs) + 2))
  else if h : u / 2 = 0 then 0
  else u + roundsC (u / 2) (u % 2) + 7 + tailC ((u / 2 + 1) :: hs) (u / 2 - 1)
termination_by u
decreasing_by omega

/-- Steps of the cascade (the same recursion as `cascM`). -/
def cascC : List Nat → Nat → List Nat → Nat
  | hs, u, [] => tailC hs u
  | hs, u, n :: r =>
    if u % 2 = 1 then
      u + roundsC (u / 2) (u % 2) + ((n + u / 2 + 20) + (n + u / 2 + 2 + 5) + (sumSw ((u / 2 + 1) :: hs) + 2))
    else u + roundsC (u / 2) (u % 2) + 7 + cascC ((u / 2 + 1) :: hs) (n + u / 2 - 1) r

theorem tail_cost (u : Nat) : ∀ (hs : List Nat), (∀ x ∈ hs, 1 ≤ x) →
    ∀ ns, tailM hs u = some ns → steps (tailC hs u) (Hc hs u []) = some (Wall ns) := by
  induction u using Nat.strongRecOn with
  | _ u ih =>
  intro hs hv ns hns
  have h0 := halving_c hs u []
  rw [tailM] at hns
  rw [tailC]
  by_cases hodd : u % 2 = 1
  · rw [if_pos hodd] at hns ⊢
    cases hns
    rw [hodd] at h0 ⊢
    have h1 := odd_finish_c hs hv (u / 2) (0 + u / 2) []
    have h := steps_seq trans h0 h1
    have e : hs.reverse ++ (u / 2 + 1) :: (0 + u / 2 + 4) :: ((split []).1 + 1) :: (split []).2 =
        hs.reverse ++ [u / 2 + 1, u / 2 + 4, 1] := by simp [split]
    rw [e] at h
    exact steps_congr trans (by omega) h
  · have hev : u % 2 = 0 := by omega
    rw [if_neg hodd] at hns ⊢
    by_cases hz : u / 2 = 0
    · rw [dif_pos hz] at hns; cases hns
    · rw [dif_neg hz] at hns ⊢
      rw [hev] at h0 ⊢
      have hlt : u / 2 - 1 < u := by omega
      have hv' : ∀ x ∈ (u / 2 + 1) :: hs, 1 ≤ x := by
        intro x hx; cases hx with
        | head => omega
        | tail _ hx => exact hv x hx
      have h2 := ih (u / 2 - 1) hlt ((u / 2 + 1) :: hs) hv' ns hns
      have e : (split []).1 + u / 2 = (u / 2 - 1) + 1 := by simp only [split]; omega
      rw [e] at h0
      have h1 : steps 7 ⟨rep 0 [true] (cons false (cons false (cons false (rep (u / 2 + 1) [true] (cons false
          (cons false (lenc hs))))))), cons false (cons false (rep (u / 2 - 1 + 1) [true] (enc (split []).2))), .D⟩ =
          some (Hc ((u / 2 + 1) :: hs) (u / 2 - 1) []) := even_end _ _
      exact steps_congr trans (by omega) (steps_seq trans (steps_seq trans h0 h1) h2)

theorem casc_cost (rest : List Nat) : ∀ (hs : List Nat) (u : Nat), (∀ x ∈ hs, 1 ≤ x) → (∀ x ∈ rest, 1 ≤ x) →
    ∀ ns, cascM hs u rest = some ns → steps (cascC hs u rest) (Hc hs u rest) = some (Wall ns) := by
  induction rest with
  | nil => intro hs u hv _ ns h; exact tail_cost u hs hv ns h
  | cons n r ih =>
    intro hs u hv hr ns hns
    have hr' : ∀ x ∈ r, 1 ≤ x := fun x hx => hr x (List.mem_cons_of_mem n hx)
    have h0 := halving_c hs u (n :: r)
    simp only [cascM] at hns
    simp only [cascC]
    by_cases hodd : u % 2 = 1
    · rw [if_pos hodd] at hns ⊢
      cases hns
      rw [hodd] at h0 ⊢
      have h1 := odd_finish_c hs hv (u / 2) (n + u / 2) r
      exact steps_congr trans (by omega) (steps_seq trans h0 h1)
    · have hev : u % 2 = 0 := by omega
      rw [if_neg hodd] at hns ⊢
      have hz : ¬ (n + u / 2 = 0) := by have := hr n (List.mem_cons_self ..); omega
      rw [if_neg hz] at hns
      rw [hev] at h0 ⊢
      have hv' : ∀ x ∈ (u / 2 + 1) :: hs, 1 ≤ x := by
        intro x hx; cases hx with
        | head => omega
        | tail _ hx => exact hv x hx
      have h2 := ih ((u / 2 + 1) :: hs) (n + u / 2 - 1) hv' hr' ns hns
      have e : (split (n :: r)).1 + u / 2 = (n + u / 2 - 1) + 1 := by simp only [split]; omega
      rw [e] at h0
      have h1 : steps 7 ⟨rep 0 [true] (cons false (cons false (cons false (rep (u / 2 + 1) [true] (cons false
          (cons false (lenc hs))))))), cons false (cons false (rep (n + u / 2 - 1 + 1) [true] (enc (split (n :: r)).2))),
          .D⟩ = some (Hc ((u / 2 + 1) :: hs) (n + u / 2 - 1) r) := even_end _ _
      exact steps_congr trans (by omega) (steps_seq trans (steps_seq trans h0 h1) h2)

/-! ## One round -/

/-- Steps of one round of the map, from one wall visit to the next. -/
def roundC : List Nat → Nat
  | [] => 0
  | 0 :: _ => 0
  | 1 :: rest => ((split rest).1 + 13) + (((split rest).1 + 1 + 5) + 2)
  | (u + 2) :: rest => 4 + cascC [] u rest

theorem wall_merge_c (rest : List Nat) :
    steps (roundC (1 :: rest)) (Wall (1 :: rest)) =
      some (Wall (((split rest).1 + 3) :: ((split (split rest).2).1 + 1) :: (split (split rest).2).2)) := by
  have h1 := merge_run (split rest).1 blank (enc (split rest).2)
  have e1 : rep (split rest).1 [true] (cons true (cons true (cons true (cons false (cons false blank))))) =
      rep ((split rest).1 + 1 + 2) [true] (cons false (cons false (lenc []))) := by
    rw [ones_cons, ones_cons, ones_cons]; rfl
  rw [e1, enc_split (split rest).2] at h1
  have h2 := dgap ((split rest).1 + 1) (lenc [])
    (rep (split (split rest).2).1 [true] (enc (split (split rest).2).2))
  have h3 := wall_end (cons true (rep ((split rest).1 + 1) [true] (cons false (cons false (cons true
    (rep (split (split rest).2).1 [true] (enc (split (split rest).2).2)))))))
  have h := steps_seq trans h1 (steps_seq trans h2 h3)
  have hw : Wall (1 :: rest) = ⟨blank, cons false (cons false (cons true (cons false (cons false
      (rep (split rest).1 [true] (cons false (cons false (rep (split (split rest).2).1 [true]
        (enc (split (split rest).2).2))))))))), .A⟩ := by
    unfold Wall
    simp only [enc]
    rw [enc_split rest, enc_split (split rest).2]
    rfl
  rw [hw]
  exact h

/-- **One round with its exact step count.** -/
theorem round_cost (ns : List Nat) (hv : Valid ns) (ns' : List Nat) (h : F ns = some ns') :
    steps (roundC ns) (Wall ns) = some (Wall ns') := by
  obtain ⟨hne, hall⟩ := hv
  match ns, hne, hall, h with
  | [], hne, _, _ => exact absurd rfl hne
  | 0 :: _, _, hall, _ => exact absurd (hall 0 (List.mem_cons_self ..)) (by omega)
  | 1 :: rest, _, _, h =>
    simp only [F, Option.some.injEq] at h
    subst h
    exact wall_merge_c rest
  | (u + 2) :: rest, _, hall, h =>
    have hr : ∀ x ∈ rest, 1 ≤ x := fun x hx => hall x (List.mem_cons_of_mem _ hx)
    simp only [F] at h
    exact steps_seq trans (wall_halving u rest) (casc_cost rest [] u (by simp) hr ns' h)

/-! ## Many rounds -/

/-- k rounds of the map from ns, their step counts added to T; 0 if the map stops (a halt) on the way. -/
def go : Nat → List Nat → Nat → Nat
  | 0, _, T => T
  | k + 1, ns, T =>
    match F ns with
    | none => 0
    | some ns' => go k ns' (T + roundC ns)

theorem go_sound (k : Nat) : ∀ (ns : List Nat) (T : Nat), Valid ns → 0 < go k ns T →
    ∃ n d, go k ns T = T + n ∧ steps n (Wall ns) = some d := by
  induction k with
  | zero => intro ns T _ _; exact ⟨0, Wall ns, rfl, rfl⟩
  | succ k ih =>
    intro ns T hv hpos
    cases hF : F ns with
    | none => simp only [go, hF] at hpos; exact absurd hpos (by decide)
    | some ns' =>
      simp only [go, hF] at hpos ⊢
      have hv' := ((F_correct ns hv).1 ns' hF).2
      obtain ⟨n, d, e, hd⟩ := ih ns' (T + roundC ns) hv' hpos
      exact ⟨roundC ns + n, d, by rw [e]; omega, steps_seq trans (round_cost ns hv ns' hF) hd⟩

/-- **A value of `go` is a run of the machine from blank tape**: [1, 1] is at the wall after 13 steps. -/
theorem runs_of_go {k B : Nat} (h : decide (B ≤ go k [1, 1] 13) = true) : ∃ d, steps B init = some d := by
  have hB := of_decide_eq_true h
  by_cases h0 : go k [1, 1] 13 = 0
  · have : B = 0 := by omega
    subst this
    exact ⟨init, rfl⟩
  · obtain ⟨n, d, e, hd⟩ := go_sound k [1, 1] 13 ⟨by simp, by simp⟩ (by omega)
    have h2 := steps_seq trans blank_to_wall hd
    exact steps_le trans (a := B) (b := 13 + n - B) (by rw [show B + (13 + n - B) = 13 + n by omega]; exact h2)

end H95916

namespace H95916

open TM

/-- **No halt in the first 154,758,604,807 steps**: 10,000 rounds of the map, evaluated by the kernel (about 12 s). -/
theorem no_halt_kernel : ∃ d, steps 154758604807 init = some d := runs_of_go (k := 10000) (by decide +kernel)

end H95916
