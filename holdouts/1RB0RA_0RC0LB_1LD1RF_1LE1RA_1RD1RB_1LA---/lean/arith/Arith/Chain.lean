import Arith.Bound
import Arith.Moves

/-! # Neighbours in the queue, and the level bound along it -/

namespace H97509
open Real

/-! ### Neighbours -/

theorem Tn.app {y : List ℕ} : ∀ {w : List ℕ} {t a : ℕ}, Tn t a (w ++ y) → Tn t a w
  | [], _, _, _ => trivial
  | _ :: _, _, _, ⟨t', h1, h2, h3⟩ => ⟨t', h1, h2, Tn.app h3⟩

theorem Tn.pos : ∀ {w : List ℕ} {t a : ℕ}, Tn t a w → 1 ≤ a → ∀ c ∈ w, 1 ≤ c
  | [], _, _, _, _ => by simp
  | d :: w, _, _, ⟨t', h1, _, h3⟩, ha => by
    have hd := (h1.pos ha).1
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hd
    · exact h3.pos hd c hc

theorem Ch.tn {P : ℕ → Prop} (hP : ∀ c, P c → Far c) {S : ℕ} : ∀ {w : List ℕ} {t b : ℕ}, Ch P t b w S → Tn t b w
  | [], _, _, _ => trivial
  | _ :: _, _, _, ⟨t', h1, h2, h3⟩ => ⟨t', h1, fun h => hP _ (h2 h), h3.tn hP⟩

/-- the last block of a chain is half of the total, so that more blocks can follow -/
theorem Ch.tn_app {P : ℕ → Prop} (hP : ∀ c, P c → Far c) {S : ℕ} {w' : List ℕ} : ∀ {w : List ℕ} {t b : ℕ}, Ch P t b w S →
    (∀ d, Half d S → d ∈ b :: w → Tn 0 d w') → Tn t b (w ++ w')
  | [], _, b, ⟨h, h'⟩, k => by subst h; exact k b h' (by simp)
  | c :: _, _, _, ⟨t', h1, h2, h3⟩, k => ⟨t', h1, fun h => hP _ (h2 h), h3.tn_app hP fun d hd hm => k d hd (List.mem_cons_of_mem _ hm)⟩

variable {P : ℕ → Prop}

/-- the blocks of a climb, behind a block that is half of the total -/
theorem climb_ch {M V : ℕ} : ∀ {k S j b : ℕ}, Half b S → 1 ≤ j → j + 2*k + v (M+2) ≤ V → 40000 * V ≤ S →
    Ch P 0 b (climb M k S j) (S + (climb M k S j).sum)
  | 0, S, j, b, h, _, _, _ => by simpa [climb, Ch] using h
  | k+1, S, j, b, h, h1, h2, h3 => by
    have hv : 2 ≤ v (M+2) := by rw [v_two]; omega
    have hv' : v (M+1) ≤ v (M+2) := v_le _
    have g : Ch P 0 b [cb1 M S j, cb2 M S j] (S + cb1 M S j + cb2 M S j) := by
      refine ch64 (d := 4 * V) (by omega) ?_ ?_ ?_ h <;> unfold Ab <;> (try unfold cb1) <;> (try unfold cb2) <;> omega
    have k1 := fun c (hc : Half c (S + cb1 M S j + cb2 M S j)) =>
      climb_ch (M := M) (V := V) (k := k) (S := S + cb1 M S j + cb2 M S j) (j := j+2) hc (by omega) (by omega) (by omega)
    have := Ch.trans k1 _ _ _ g
    simpa [climb, Nat.add_assoc] using this

/-- the ratios `p/q` with the kind of block before and behind -/
def tgs : List (ℕ × ℕ × ℕ × ℕ) := [(2,1,0,0), (6,1,0,1), (4,3,1,0), (8,7,2,0), (4,1,1,1)]

/-- the kind of the next size, which is right behind `f 2^e` -/
def nxt (t f e f' e' : ℕ) : Option ℕ :=
  if e' ≤ e + 10 ∧ e ≤ e' + 10 then (tgs.find? fun r => r.2.2.1 = t ∧ r.1 * f * 2^(e-e') = r.2.1 * f' * 2^(e'-e)).map (·.2.2.2) else none

theorem nxt_sound {lo hi t f e f' e' t' a b : ℕ} (hr : 100 * hi ≤ 101 * lo) (ha : Bl lo hi f e a) (hb : Bl lo hi f' e' b) (h : nxt t f e f' e' = some t') :
    Tg t a b t' ∧ t' ≠ 2 := by
  unfold nxt at h
  split at h
  swap
  · cases h
  obtain ⟨r, h1, rfl⟩ := Option.map_eq_some_iff.mp h
  have hr' := List.mem_of_find?_eq_some h1
  have h2 := List.find?_some h1
  simp only [decide_eq_true_eq] at h2
  obtain ⟨rfl, he⟩ := h2
  have key : Near r.1 r.2.1 a b := by
    -- everything in units of the smaller power
    obtain ⟨c, p, p', q1, q2, e1, e2⟩ : ∃ c p p' : ℕ, 2^e = p * c ∧ 2^e' = p' * c ∧ p = 2^(e-e') ∧ p' = 2^(e'-e) := by
      refine ⟨2^(min e e'), 2^(e-e'), 2^(e'-e), ?_, ?_, rfl, rfl⟩ <;> rw [← Nat.pow_add] <;> congr 1 <;> omega
    rw [← e1, ← e2] at he
    obtain ⟨a1, a2⟩ := ha
    obtain ⟨b1, b2⟩ := hb
    rw [q1] at a1 a2
    rw [q2] at b1 b2
    clear e1 e2 q1 q2
    have A1 := Nat.mul_le_mul_left r.1 a1
    have A2 := Nat.mul_le_mul_left r.1 a2
    have B1 := Nat.mul_le_mul_left r.2.1 b1
    have B2 := Nat.mul_le_mul_left r.2.1 b2
    have E1 : ∀ y, r.1 * (f * (p * c) * y) = (r.1 * f * p) * c * y := fun y => by ring
    have E2 : ∀ y, r.2.1 * (f' * (p' * c) * y) = (r.2.1 * f' * p') * c * y := fun y => by ring
    rw [E1, he] at A1 A2
    rw [E2] at B1 B2
    have H := Nat.mul_le_mul_left ((r.2.1 * f' * p') * c) hr
    have H' : (r.2.1 * f' * p') * c * (100 * hi) = 100 * ((r.2.1 * f' * p') * c * hi) := by ring
    have H2 : (r.2.1 * f' * p') * c * (101 * lo) = 101 * ((r.2.1 * f' * p') * c * lo) := by ring
    rw [H', H2] at H
    unfold Near
    generalize (r.2.1 * f' * p') * c * lo = x at *
    generalize (r.2.1 * f' * p') * c * hi = y at *
    omega
  simp only [tgs, List.mem_cons, List.not_mem_nil, or_false] at hr'
  unfold Tg
  rcases hr' with rfl | rfl | rfl | rfl | rfl <;> simp [key]

/-- the segments follow each other well -/
def chk : ℕ → ℕ → ℕ → List Seg → Bool
  | _, _, _, [] => true
  | t, f, e, .one f' e' _ :: ss => match nxt t f e f' e' with
    | some t' => chk t' f' e' ss
    | none => false
  | t, f, e, .climb _ 0 _ :: ss => chk t f e ss
  | t, f, e, .climb e' (k+1) _ :: ss => nxt t f e 3 e' = some 1 && chk 0 1 (e'+3*k+2) ss

theorem nxt43 (e : ℕ) : nxt 1 3 e 1 (e+2) = some 0 := by
  unfold nxt
  rw [show e - (e+2) = 0 by omega, show e + 2 - e = 2 by omega, ite_eq_left (by omega)]
  rfl
theorem nxt6 (e : ℕ) : nxt 0 1 (e+2) 3 (e+3) = some 1 := by
  unfold nxt
  rw [show e + 2 - (e+3) = 0 by omega, show e + 3 - (e+2) = 1 by omega, ite_eq_left (by omega)]
  rfl

theorem chain_cl {lo hi q : ℕ} (hr : 100 * hi ≤ 101 * lo) {l2 : List ℕ} : ∀ {k e t f0 e0 : ℕ} {a : ℕ} {l : List ℕ}, Bl lo hi f0 e0 a → nxt t f0 e0 3 e = some 1 →
    Cl lo hi q e (k+1) l → (∀ b, Bl lo hi 1 (e+3*k+2) b → Tn 0 b l2) → Tn t a (l ++ l2)
  | k, e, t, f0, e0, a, l, ha, h, hc, h2 => by
    obtain ⟨c, d, l', rfl, hc1, hd, _, _, hl⟩ := hc
    have n1 := nxt_sound hr ha hc1 h
    have n2 := nxt_sound hr hc1 hd (nxt43 e)
    refine ⟨1, n1.1, by omega, 0, n2.1, by omega, ?_⟩
    cases k with
    | zero => cases hl; exact h2 d hd
    | succ k => exact chain_cl hr hd (nxt6 e) hl fun b hb => h2 b (by rwa [show e + 3*(k+1) + 2 = e + 3 + 3*k + 2 by ring])

theorem chain_qs {lo hi : ℕ} (hr : 100 * hi ≤ 101 * lo) : ∀ {ss : List Seg} {t f e a : ℕ} {l : List ℕ}, Bl lo hi f e a → chk t f e ss = true →
    Qs lo hi ss l → Tn t a l
  | [], _, _, _, a, _, _, _, h => by cases h; trivial
  | .one f' e' q :: ss, t, f, e, a, l, ha, h, hq => by
    obtain ⟨b, l', rfl, hb, _, hq⟩ := hq
    unfold chk at h
    split at h
    · rename_i t' h'
      have n := nxt_sound hr ha hb h'
      exact ⟨t', n.1, fun e => absurd e n.2, chain_qs hr hb h hq⟩
    · cases h
  | .climb e' 0 q :: ss, t, f, e, a, l, ha, h, hq => by
    obtain ⟨l1, l2, rfl, hc, hq⟩ := hq
    cases hc
    exact chain_qs (ss := ss) (l := l2) hr ha h hq
  | .climb e' (k+1) q :: ss, t, f, e, a, l, ha, h, hq => by
    obtain ⟨l1, l2, rfl, hc, hq⟩ := hq
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact chain_cl hr ha h.1 hc fun b hb => chain_qs hr hb h.2 hq

/-! ### The level bound -/

theorem Grs.left {g g0 g' : ℝ} : ∀ {l : List ℕ}, g0 ≤ g → Grs g l g' → Grs g0 l g'
  | [], h, k => le_trans h k
  | _ :: _, h, ⟨g1, ⟨k1, k2⟩, k3⟩ => ⟨g1, ⟨by rcases k1 with ⟨e, k1⟩ | k1; exacts [.inl ⟨e, by linarith⟩, .inr (by linarith)], k2⟩, k3⟩

theorem Grs.trans {g1 g' : ℝ} {l' : List ℕ} : ∀ {l : List ℕ} {g : ℝ}, Grs g l g1 → Grs g1 l' g' → Grs g (l ++ l') g'
  | [], _, h, k => k.left h
  | _ :: _, _, ⟨g2, h1, h2⟩, k => ⟨g2, h1, h2.trans k⟩

theorem Grs.right {g g' g2 : ℝ} {l : List ℕ} (h : Grs g l g') (k : g' ≤ g2) : Grs g l g2 := by
  simpa using h.trans (l' := []) k

theorem L2_lo : L 3 + 2 ≤ 3 * L 2 ∧ 2 ≤ L 3 ∧ L 2 ≤ 3/2 := by
  have p := goldenRatio_pos
  have s := goldenRatio_sq
  have up : goldenRatio ≤ 1.6181 := by
    unfold goldenRatio
    have : √5 ≤ 2.2362 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    linarith
  have s2 : L (goldenRatio^2) = 2 := by unfold L; rw [Real.logb_pow, Real.logb_self_eq_one one_lt_goldenRatio]; norm_num
  have s3 : L (goldenRatio^3) = 3 := by unfold L; rw [Real.logb_pow, Real.logb_self_eq_one one_lt_goldenRatio]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · have h8 : L ((2:ℝ)^3) = 3 * L 2 := by unfold L; rw [Real.logb_pow]; norm_num
    have : L 3 + L (goldenRatio^2) ≤ L ((2:ℝ)^3) := by
      rw [← L_mul (by norm_num) (by positivity), s]
      exact L_mono (by positivity) (by linarith)
    rw [s2, h8] at this; exact this
  · rw [← s2]; refine L_mono (by positivity) ?_
    rw [s]; linarith
  · have h4 : L ((2:ℝ)^2) = 2 * L 2 := by unfold L; rw [Real.logb_pow]; norm_num
    have : L ((2:ℝ)^2) ≤ L (goldenRatio^3) := L_mono (by positivity) (by rw [pow_succ goldenRatio, s]; nlinarith [phi_ge])
    rw [h4, s3] at this; linarith

/-- blocks that grow by a factor of at most 4 -/
theorem Gw.grs : ∀ {w : List ℕ} {A : ℕ} {g : ℝ}, Gw A w → (∀ c ∈ w, 1 ≤ c) → th A + 9 ≤ g → Grs g w (g + 3 * w.length)
  | [], _, _, _, _, _ => by simp [Grs]
  | c :: w, A, g, h, h1, hg => by
    have c1 := h1 c (by simp)
    have hA : 1 ≤ A := le_trans c1 h.1
    have t := th_mono c1 h.1
    have t4 : th (4*A) = th A + 2 * L 2 := by
      rw [th_mul (by norm_num) hA]; congr 1
      rw [show ((4:ℕ):ℝ) = 2^2 by norm_num]; unfold L; rw [Real.logb_pow]; norm_num
    refine ⟨g + 3, ⟨.inr le_rfl, by linarith⟩, ?_⟩
    have := h.2.grs (g := g+3) (fun d hd => h1 d (by simp [hd])) (by rw [t4]; linarith [L2_lo.2.2])
    refine this.right (le_of_eq ?_)
    push_cast [List.length_cons]; ring

/-- the size `2^e hi`, plus 12 -/
noncomputable def Hh (hi e : ℕ) : ℝ := th hi + e * L 2 + 12

/-- an even climb -/
theorem cl_grs {lo hi : ℕ} (h0 : 0 < lo) (hle : lo ≤ hi) : ∀ {k e : ℕ} {l : List ℕ} {g : ℝ}, Cl lo hi 0 e k l →
    Grs g l (max (g + 4 * k) (Hh hi (e+3*k)))
  | 0, _, _, g, h => by cases h; simp [Grs]
  | k+1, e, l, g, h => by
    obtain ⟨a, b, l', rfl, ha, hb, qa, qb, hl⟩ := h
    obtain ⟨_, _, ta⟩ := ha.th h0 (by norm_num) hle
    obtain ⟨_, _, tb⟩ := hb.th h0 (by norm_num) hle
    obtain ⟨u1, u2, u3⟩ := L2_lo
    have k0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
    have ih := cl_grs h0 hle (g := max (g+4) (Hh hi (e+3))) hl
    rw [Nat.cast_one, L_one] at tb
    unfold Hh at *
    push_cast at *
    refine ⟨max (g+2) (th hi + e * L 2 + L 3 + 12), ⟨.inl ⟨qa, le_max_left _ _⟩, le_trans (by linarith) (le_max_right _ _)⟩,
      max (g+4) (th hi + (e+3) * L 2 + 12), ⟨.inl ⟨qb, ?_⟩, le_trans (by linarith) (le_max_right _ _)⟩, ih.right ?_⟩
    · rw [max_add]; exact max_le_max (by linarith) (by linarith)
    · rw [max_add]
      refine max_le (max_le (le_trans (by linarith) (le_max_left _ _)) (le_trans ?_ (le_max_right _ _))) (le_trans (by linarith) (le_max_right _ _))
      nlinarith

theorem one_grs {lo hi f e a : ℕ} (h0 : 0 < lo) (hle : lo ≤ hi) (h : Bl lo hi f e a) (hf : f = 1 ∨ f = 3 ∨ f = 7) (g : ℝ) :
    Grs g [a] (max (g+3) (Hh hi (e+3))) := by
  obtain ⟨_, _, ta⟩ := h.th h0 (by omega) hle
  have : L f ≤ 3 * L 2 := by
    rw [show (3:ℝ) * L 2 = L ((2:ℝ)^3) by unfold L; rw [Real.logb_pow]; norm_num]
    refine L_mono (by rcases hf with rfl | rfl | rfl <;> norm_num) ?_
    rcases hf with rfl | rfl | rfl <;> norm_num
  refine ⟨_, ⟨.inr (le_max_left _ _), le_trans ?_ (le_max_right _ _)⟩, le_rfl⟩
  unfold Hh; push_cast; linarith

/-- the bound after segments (`h e` bounds `Hh hi e`) -/
def gsegs (h : ℕ → ℕ) : ℕ → List Seg → Option ℕ
  | g, [] => some g
  | g, .one f e _ :: ss => if f = 1 ∨ f = 3 ∨ f = 7 then gsegs h (max (g+3) (h (e+3))) ss else none
  | g, .climb e k q :: ss => if q = 0 then gsegs h (max (g+4*k) (h (e+3*k))) ss else none

theorem gsegs_sound {lo hi : ℕ} (h0 : 0 < lo) (hle : lo ≤ hi) {h : ℕ → ℕ} (hh : ∀ e, Hh hi e ≤ h e) : ∀ {ss : List Seg} {g g' : ℕ} {l : List ℕ},
    gsegs h g ss = some g' → Qs lo hi ss l → Grs g l g'
  | [], _, _, _, e, hq => by cases e; cases hq; exact le_rfl
  | .one f e q :: ss, g, g', l, he, hq => by
    obtain ⟨b, l', rfl, hb, _, hq⟩ := hq
    unfold gsegs at he
    split at he
    · rename_i hf
      refine ((one_grs h0 hle hb hf g).right ?_).trans (gsegs_sound h0 hle hh he hq)
      push_cast; exact max_le_max le_rfl (hh _)
    · cases he
  | .climb e k q :: ss, g, g', l, he, hq => by
    obtain ⟨l1, l2, rfl, hc, hq⟩ := hq
    unfold gsegs at he
    split at he
    · rename_i hf; subst hf
      refine ((cl_grs h0 hle hc).right ?_).trans (gsegs_sound h0 hle hh he hq)
      push_cast; exact max_le_max le_rfl (hh _)
    · cases he

end H97509
