import FourRuns

/-!
# One family of lists for the four holdouts, and the runs of the family in step

The four holdouts with this table all reach, within 17 visits, the short list

    F 1 12 0 2      (counters F, 12, 2; separators 1 and 0)      with F = 1, 7, 31 and 33

(`solid_family`, `twin_family`, `sweep_family`, `drain_family`).  So their four halting questions are one question about
four values of the single number F.

`near_orbit`: a visit looks at a counter only through its parity and whether it is 0.  So two lists that agree up to
counters larger than n (of equal parity) make the same first n visits.  With it one computation serves a whole
residue class: every even F from 6 on halts, in visit 234 (`even_halts`); every odd F from 1,999 on makes 1,998
visits without a halt (`odd_runs`).  The four machines have odd F.  Written by hand; kernel only.
-/

namespace H16609

open TM

/-- Equal, or both at least `m` and of equal parity. -/
def nr (m a b : Nat) : Prop := a = b ∨ (m ≤ a ∧ m ≤ b ∧ a % 2 = b % 2)

def NB (m : Nat) : List Nat → List Nat → Prop
  | [], [] => True
  | a :: r, b :: s => nr m a b ∧ NB m r s
  | _, _ => False

def NP (m : Nat) : List (Bool × Nat) → List (Bool × Nat) → Prop
  | [], [] => True
  | p :: r, q :: s => p.1 = q.1 ∧ nr m p.2 q.2 ∧ NP m r s
  | _, _ => False

def NO (m : Nat) : Out → Out → Prop
  | .go k ps, .go k' ps' => nr m k k' ∧ NP m ps ps'
  | .halt, .halt => True
  | .stuck, .stuck => True
  | _, _ => False

theorem nr_refl (m a : Nat) : nr m a a := .inl rfl
theorem nr_mono {m n a b : Nat} (h : n ≤ m) (x : nr m a b) : nr n a b := by unfold nr at *; omega

theorem NB_mono {m n : Nat} (h : n ≤ m) : ∀ {r s : List Nat}, NB m r s → NB n r s
  | [], [], _ => trivial
  | _ :: _, _ :: _, x => ⟨nr_mono h x.1, NB_mono h x.2⟩

theorem NP_mono {m n : Nat} (h : n ≤ m) : ∀ {r s : List (Bool × Nat)}, NP m r s → NP n r s
  | [], [], _ => trivial
  | _ :: _, _ :: _, x => ⟨x.1, nr_mono h x.2.1, NP_mono h x.2.2⟩

theorem NP_refl (m : Nat) : ∀ r : List (Bool × Nat), NP m r r
  | [] => trivial
  | _ :: r => ⟨rfl, nr_refl _ _, NP_refl m r⟩

theorem NB_snoc {m a b : Nat} (h : nr m a b) : ∀ {r s : List Nat}, NB m r s → NB m (r ++ [a]) (s ++ [b])
  | [], [], _ => ⟨h, trivial⟩
  | _ :: _, _ :: _, x => ⟨x.1, NB_snoc h x.2⟩

theorem NB_reverse {m : Nat} : ∀ {r s : List Nat}, NB m r s → NB m r.reverse s.reverse
  | [], [], _ => trivial
  | _ :: _, _ :: _, x => by simpa using NB_snoc x.1 (NB_reverse x.2)

theorem NP_map {m : Nat} (t : Bool) {u v : List (Bool × Nat)} (h : NP m u v) : ∀ {r s : List Nat}, NB m r s →
    NP m (r.map (fun b => (t, b)) ++ u) (s.map (fun b => (t, b)) ++ v)
  | [], [], _ => h
  | _ :: _, _ :: _, x => ⟨rfl, x.1, NP_map t h x.2⟩

theorem NP_back {m : Nat} {r s : List Nat} (x : NB m r s) {u v : List (Bool × Nat)} (h : NP m u v) :
    NP m (back r ++ u) (back s ++ v) := NP_map false h (NB_reverse x)

theorem head_near {m k k' : Nat} (hk : nr m k k') : ∀ {bl bl' : List Nat}, NB m bl bl' →
    nr m (bl.headD k) (bl'.headD k')
  | [], [], _ => hk
  | _ :: _, _ :: _, x => x.1

theorem parity_near {m a b : Nat} (h : nr m a b) : a % 2 = b % 2 := by unfold nr at h; omega

theorem rebuild_near {m k k' w w' : Nat} (hk : nr m k k') (hw : nr m w w') {bl bl' : List Nat} (hb : NB m bl bl')
    {l l' : List (Bool × Nat)} (hl : NP m l l') : NO m (rebuild k bl w l) (rebuild k' bl' w' l') := by
  cases bl <;> cases bl' <;> try exact hb.elim
  · exact ⟨nr_refl _ _, rfl, by unfold nr at *; omega, hl⟩
  · rename_i v bl v' bl'
    have h1 : nr m (v + w + 1) (v' + w' + 1) := by have := hb.1; unfold nr at *; omega
    have h2 : NP m ((true, v + w + 1) :: l) ((true, v' + w' + 1) :: l') := ⟨rfl, h1, hl⟩
    exact ⟨nr_refl _ _, rfl, by unfold nr at *; omega, NP_map true h2 (NB_reverse hb.2)⟩

theorem lose_near {m k k' c c' : Nat} (hm : 1 ≤ m) (hk : nr (m + 1) k k') (hc : nr (m + 1) c c') {bl bl' : List Nat}
    (hb : NB (m + 1) bl bl') {l l' : List (Bool × Nat)} (hl : NP (m + 1) l l') :
    NO m (lose k bl c l) (lose k' bl' c' l') := by
  have hl' := NP_mono (Nat.le_succ m) hl
  have hc' := nr_mono (Nat.le_succ m) hc
  cases bl <;> cases bl' <;> try exact hb.elim
  · exact ⟨by unfold nr at *; omega, rfl, hc', hl'⟩
  · rename_i v bl v' bl'
    have hv := hb.1
    unfold lose
    by_cases h : v = 0
    · have h' : v' = 0 := by unfold nr at hv; omega
      simp only [h, h', ↓reduceIte]; trivial
    · have h' : ¬ v' = 0 := by unfold nr at hv; omega
      simp only [h, h', ↓reduceIte]
      exact ⟨by unfold nr at *; omega, NP_back (NB_mono (Nat.le_succ m) hb.2) ⟨rfl, by unfold nr at *; omega, rfl, hc', hl'⟩⟩

theorem lower_near {m k k' c c' : Nat} (hm : 1 ≤ m) (hk : nr (m + 1) k k') (hc : nr (m + 1) c c') {bl bl' : List Nat}
    (hb : NB (m + 1) bl bl') {l l' : List (Bool × Nat)} (hl : NP (m + 1) l l') :
    NO m (lower k bl c l) (lower k' bl' c' l') := by
  have hk1 := nr_mono (Nat.le_succ m) hk
  have hb1 := NB_mono (Nat.le_succ m) hb
  cases c with
  | succ c =>
    cases c' with
    | zero => unfold nr at hc; omega
    | succ c' =>
      exact ⟨by unfold nr at *; omega, NP_back hb1 ⟨rfl, by unfold nr at *; omega, NP_mono (Nat.le_succ m) hl⟩⟩
  | zero =>
    cases c' with
    | succ c' => unfold nr at hc; omega
    | zero =>
      match l, l', hl with
      | [], [], _ => trivial
      | (true, _) :: _, (true, _) :: _, _ => trivial
      | (true, _) :: _, (false, _) :: _, h => exact absurd h.1 (by simp)
      | (false, _) :: _, (true, _) :: _, h => exact absurd h.1 (by simp)
      | (false, x + 1) :: r, (false, 0) :: r', h => have := h.2.1; unfold nr at this; simp at this
      | (false, 0) :: r, (false, x + 1) :: r', h => have := h.2.1; unfold nr at this; simp at this
      | (false, x + 1) :: r, (false, x' + 1) :: r', h =>
        refine rebuild_near hk1 (nr_refl _ _) hb1 ⟨rfl, ?_, NP_mono (Nat.le_succ m) h.2.2⟩
        have := h.2.1
        unfold nr at *; simp at *; omega
      | [(false, 0)], [(false, 0)], _ => trivial
      | [(false, 0)], (false, 0) :: _ :: _, h => exact h.2.2.elim
      | (false, 0) :: _ :: _, [(false, 0)], h => exact h.2.2.elim
      | (false, 0) :: (true, _) :: _, (false, 0) :: (true, _) :: _, _ => trivial
      | (false, 0) :: (true, _) :: _, (false, 0) :: (false, _) :: _, h => exact absurd h.2.2.1 (by simp)
      | (false, 0) :: (false, _) :: _, (false, 0) :: (true, _) :: _, h => exact absurd h.2.2.1 (by simp)
      | (false, 0) :: (false, w) :: r, (false, 0) :: (false, w') :: r', h =>
        exact rebuild_near hk1 (nr_mono (Nat.le_succ m) h.2.2.2.1) hb1 (NP_mono (Nat.le_succ m) h.2.2.2.2)

theorem joinK_near {m k k' d d' : Nat} (hk : nr m k k') (hd : nr m d d') {bl bl' : List Nat}
    (hb : NB m bl bl') : nr m (joinK k bl d) (joinK k' bl' d') := by
  cases bl <;> cases bl' <;> try exact hb.elim
  · unfold joinK nr at *; simp only; omega
  · exact hk

theorem joinB_near {m d d' : Nat} (hd : nr m d d') {bl bl' : List Nat} (hb : NB m bl bl') :
    NB m (joinB bl d) (joinB bl' d') := by
  cases bl <;> cases bl' <;> try exact hb.elim
  · trivial
  · rename_i v bl v' bl'
    have h1 : nr m (v + d + 1) (v' + d' + 1) := by have := hb.1; unfold nr at *; omega
    exact (show nr m (v + d + 1) (v' + d' + 1) ∧ NB m bl bl' from ⟨h1, hb.2⟩)

theorem carry_near {m : Nat} (hm : 1 ≤ m) : ∀ (ps ps' : List (Bool × Nat)) (k k' : Nat) (bl bl' : List Nat),
    nr (m + 1) k k' → NB (m + 1) bl bl' → NP (m + 1) ps ps' → NO m (carry k bl ps) (carry k' bl' ps')
  | [], [], k, k', bl, bl', hk, hb, _ => by
    have hp := parity_near (head_near hk hb)
    have hk1 := nr_mono (Nat.le_succ m) hk
    have hb1 := NB_mono (Nat.le_succ m) hb
    unfold carry
    rw [← hp]
    split
    · exact rebuild_near hk1 (nr_refl _ _) (show NB m (0 :: bl) (0 :: bl') from ⟨nr_refl _ _, hb1⟩) trivial
    · exact rebuild_near hk1 (nr_refl _ _) hb1 trivial
  | (false, c) :: r, (false, c') :: r', k, k', bl, bl', hk, hb, h => by
    have hp := parity_near (head_near hk hb)
    unfold carry
    rw [← hp]
    split
    · exact carry_near hm r r' k k' _ _ hk ⟨h.2.1, hb⟩ h.2.2
    · exact lower_near hm hk h.2.1 hb h.2.2
  | (true, c + 1) :: r, (true, c' + 1) :: r', k, k', bl, bl', hk, hb, h => by
    have hp := parity_near (head_near hk hb)
    have hc := h.2.1
    unfold carry
    rw [← hp]
    split
    · exact ⟨by unfold nr at *; omega, NP_back (NB_mono (Nat.le_succ m) hb)
        ⟨rfl, by unfold nr at *; simp at *; omega, NP_mono (Nat.le_succ m) h.2.2⟩⟩
    · exact lose_near hm hk hc hb h.2.2
  | (true, 0) :: _, (true, c' + 1) :: _, _, _, _, _, _, _, h => by
    have := h.2.1; unfold nr at this; simp at this
  | (true, c' + 1) :: _, (true, 0) :: _, _, _, _, _, _, _, h => by
    have := h.2.1; unfold nr at this; simp at this
  | [(true, 0)], [(true, 0)], k, k', bl, bl', hk, hb, _ => by
    have hp := parity_near (head_near hk hb)
    unfold carry
    rw [← hp]
    split
    · exact rebuild_near (nr_mono (Nat.le_succ m) (joinK_near hk (nr_refl _ _) hb)) (nr_refl _ _)
        (NB_mono (Nat.le_succ m) (joinB_near (nr_refl _ _) hb)) trivial
    · exact lose_near hm hk (nr_refl _ _) hb trivial
  | [(true, 0)], (true, 0) :: _ :: _, _, _, _, _, _, _, h => h.2.2.elim
  | (true, 0) :: _ :: _, [(true, 0)], _, _, _, _, _, _, h => h.2.2.elim
  | (true, 0) :: (false, d) :: r, (true, 0) :: (false, d') :: r', k, k', bl, bl', hk, hb, h => by
    have hp := parity_near (head_near hk hb)
    have hd := h.2.2.2.1
    unfold carry
    rw [← hp]
    split
    · exact carry_near hm r r' _ _ _ _ (joinK_near hk hd hb) (joinB_near hd hb) h.2.2.2.2
    · exact lose_near hm hk (nr_refl _ _) hb h.2.2
  | (true, 0) :: (true, d) :: r, (true, 0) :: (true, d') :: r', k, k', bl, bl', hk, hb, h => by
    have hp := parity_near (head_near hk hb)
    unfold carry
    rw [← hp]
    split
    · trivial
    · exact lose_near hm hk (nr_refl _ _) hb h.2.2
  | (true, 0) :: (true, _) :: _, (true, 0) :: (false, _) :: _, _, _, _, _, _, _, h => absurd h.2.2.1 (by simp)
  | (true, 0) :: (false, _) :: _, (true, 0) :: (true, _) :: _, _, _, _, _, _, _, h => absurd h.2.2.1 (by simp)
  | (true, _) :: _, (false, _) :: _, _, _, _, _, _, _, h => absurd h.1 (by simp)
  | (false, _) :: _, (true, _) :: _, _, _, _, _, _, _, h => absurd h.1 (by simp)

theorem red_near {m : Nat} (hm : 1 ≤ m) : ∀ (ps ps' : List (Bool × Nat)) (c c' : Nat), nr m c c' → NP m ps ps' →
    nr m (red c ps).1 (red c' ps').1 ∧ NP m (red c ps).2 (red c' ps').2
  | [], [], _, _, hc, _ => ⟨hc, trivial⟩
  | (s, d) :: ps, (s', d') :: ps', c, c', hc, h => by
    obtain ⟨hs, hd, hr⟩ := h
    simp only at hs hd
    subst hs
    obtain ⟨h1, h2⟩ := red_near hm ps ps' d d' hd hr
    unfold red
    generalize red d ps = q at h1 h2
    generalize red d' ps' = q' at h1 h2
    obtain ⟨a, r⟩ := q
    obtain ⟨a', r'⟩ := q'
    simp only at h1 h2
    cases s with
    | true => exact ⟨hc, rfl, h1, h2⟩
    | false =>
      cases a with
      | succ a =>
        cases a' with
        | zero => unfold nr at h1; omega
        | succ a' => exact ⟨hc, rfl, h1, h2⟩
      | zero =>
        cases a' with
        | succ a' => unfold nr at h1; omega
        | zero =>
          match r, r', h2 with
          | [], [], _ => exact ⟨hc, trivial⟩
          | (true, x) :: r, (true, x') :: r', h =>
            have := h.2.1
            exact ⟨by unfold nr at *; simp at *; omega, h.2.2⟩
          | (false, x) :: r, (false, x') :: r', h => exact ⟨hc, rfl, h1, h⟩
          | (true, _) :: _, (false, _) :: _, h => exact absurd h.1 (by simp)
          | (false, _) :: _, (true, _) :: _, h => exact absurd h.1 (by simp)

/-- **One visit sees a counter only through its parity and whether it is 0.** -/
theorem visit_near {m : Nat} (hm : 1 ≤ m) {k k' : Nat} {ps ps' : List (Bool × Nat)} (hk : nr (m + 1) k k')
    (h : NP (m + 1) ps ps') : NO m (visit k ps) (visit k' ps') := by
  have hc := carry_near hm ps ps' k k' [] [] hk trivial h
  unfold visit
  cases e : carry k [] ps <;> cases e' : carry k' [] ps' <;> rw [e, e'] at hc <;> try exact hc.elim
  · exact red_near hm _ _ _ _ hc.1 hc.2
  · trivial
  · trivial

/-- **Lists that agree up to counters larger than `n` make the same first `n` visits.** -/
theorem near_orbit {m : Nat} (hm : 1 ≤ m) : ∀ (n : Nat) {o o' : Out}, NO (m + n) o o' → NO m (orbit n o) (orbit n o')
  | 0, _, _, h => h
  | n + 1, .go k ps, .go k' ps', h => near_orbit hm n (visit_near (m := m + n) (by omega) h.1 h.2)
  | n + 1, .halt, .halt, _ => near_orbit hm n (o := .halt) (o' := .halt) trivial
  | n + 1, .stuck, .stuck, _ => near_orbit hm n (o := .stuck) (o' := .stuck) trivial

/-! ## The family -/

set_option maxRecDepth 100000

/-- The list `F 1 12 0 2`. -/
def fam (F : Nat) : Out := .go 2 [(false, 12), (true, F)]

theorem fam_near {m F G : Nat} (hF : m ≤ F) (hG : m ≤ G) (h : F % 2 = G % 2) : NO m (fam F) (fam G) :=
  ⟨nr_refl _ _, rfl, nr_refl _ _, rfl, .inr ⟨hF, hG, h⟩, trivial⟩

theorem orbit_add : ∀ (n m : Nat) (o : Out), orbit (n + m) o = orbit m (orbit n o)
  | 0, m, o => by rw [Nat.zero_add]; rfl
  | n + 1, m, o => by rw [Nat.succ_add]; exact orbit_add n m (next o)

theorem orbit_halt : ∀ n, orbit n .halt = .halt
  | 0 => rfl
  | n + 1 => orbit_halt n

/-- Moving the start along the run does not change whether it halts. -/
theorem halts_shift {o o' : Out} (n : Nat) (h : orbit n o = o') :
    (∃ m, orbit m o = .halt) ↔ ∃ m, orbit m o' = .halt := by
  subst h
  constructor
  · rintro ⟨m, h⟩
    exact ⟨m, by rw [← orbit_add, Nat.add_comm, orbit_add, h, orbit_halt]⟩
  · rintro ⟨m, h⟩
    exact ⟨n + m, by rw [orbit_add, h]⟩

/-- 1RB1RE_1LC0LD_1RA0LD_1LA1LB_0RC1RF_1RC--- is F = 1. -/
theorem solid_family : TM.Halts solid (blankCfg .A) ↔ ∃ n, orbit n (fam 1) = .halt :=
  solid_halts_iff.trans (halts_shift 5 (by decide +kernel))

/-- 1RB1RC_1LC1LE_1RD0RA_1LB0RA_0LD1LF_1LD--- is F = 7. -/
theorem twin_family : HaltsFromBlank ↔ ∃ n, orbit n (fam 7) = .halt :=
  twin_halts_iff.trans (halts_shift 6 (by decide +kernel))

/-- 1RB0LD_1RC1RE_1LA0LD_1LB1LC_0RA1RF_1RA--- is F = 31. -/
theorem sweep_family : TM.Halts sweep (blankCfg .A) ↔ ∃ n, orbit n (fam 31) = .halt :=
  sweep_halts_iff.trans (halts_shift 17 (by decide +kernel))

/-- 1RB0RE_1LC0RE_1LA1LD_0LB1LF_1RC1RA_1LB--- is F = 33. -/
theorem drain_family : TM.Halts drain (blankCfg .A) ↔ ∃ n, orbit n (fam 33) = .halt :=
  drain_halts_iff.trans (halts_shift 17 (by decide +kernel))

theorem even_small : (List.range 115).all (fun i => orbit 234 (fam (6 + 2 * i)) == .halt) = true := by decide +kernel

/-- **Every even F from 6 on halts, within 234 visits.** -/
theorem even_halts (F : Nat) (h6 : 6 ≤ F) (he : F % 2 = 0) : orbit 234 (fam F) = .halt := by
  by_cases h : F < 236
  · have h1 := List.all_eq_true.mp even_small ((F - 6) / 2) (List.mem_range.mpr (by omega))
    rw [show 6 + 2 * ((F - 6) / 2) = F by omega] at h1
    exact eq_of_beq h1
  · have h2 := near_orbit (m := 1) (Nat.le_refl 1) 234 (o := fam 236) (o' := fam F)
      (fam_near (m := 1 + 234) (by omega) (by omega) (by omega))
    have h3 : orbit 234 (fam 236) = .halt := by decide +kernel
    rw [h3] at h2
    cases e : orbit 234 (fam F) with
    | halt => rfl
    | go k ps => rw [e] at h2; exact h2.elim
    | stuck => rw [e] at h2; exact h2.elim

/-- F = 5 halts as well, two below the value of 1RB1RC_1LC1LE_1RD0RA_1LB0RA_0LD1LF_1LD---. -/
theorem five_halts : orbit 222 (fam 5) = .halt := by decide +kernel

/-- **Every odd F from 1,999 on makes 1,998 visits without a halt.** -/
theorem odd_runs (F : Nat) (h : 1999 ≤ F) (ho : F % 2 = 1) : orbit 1998 (fam F) ≠ .halt := by
  have h2 := near_orbit (m := 1) (Nat.le_refl 1) 1998 (o := fam 1999) (o' := fam F)
    (fam_near (m := 1 + 1998) (by omega) (by omega) (by omega))
  have h3 : running (orbit 1998 (fam 1999)) = true := by decide +kernel
  intro e
  rw [e] at h2
  cases e1 : orbit 1998 (fam 1999) with
  | halt => rw [e1] at h3; cases h3
  | go k ps => rw [e1] at h2; exact h2.elim
  | stuck => rw [e1] at h3; cases h3

end H16609
