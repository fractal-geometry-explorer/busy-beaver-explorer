import Arith.Spec

/-! # The producer is sound: `PstepSound`

Each move of `pstep` is followed by the rounds that it describes: `up`, a climb of `k` turns (the last one may go
through `below`), `eat`, and at a used-up counter `bump`, `mid`, or `upper` with the turn after it.  The blocks pushed
are within the widened bounds because everything small that is added stays below `w * 2^e` (`wd_spec`, `near`).

Needs the fix in `pstep`, branch `upper`: `let y4 := r + v1 + 1` (the `down` after `upper` starts from `j = 1`, so the
block it leads to is `2 Nu + ru.sum + v1 - 1`).  No other change to `Defs.lean` or `Spec.lean`; core Lean only. -/

set_option linter.unusedSimpArgs false

namespace H97509

/-! ## Single rounds, with the numbers given by equations -/

theorem rup {m x N m' x' N' : Nat} {r r' : List Nat} (h : v m + 2 ≤ x) (e1 : m' = m+1) (e2 : x' + v m + 1 = x)
    (e3 : r' = r ++ [N+1]) (e4 : N' + v m + 1 = N + x + r.sum) : Rounds ⟨m, x, r, N⟩ ⟨m', x', r', N'⟩ := by
  obtain ⟨e, rfl⟩ : ∃ e, x = v m + (e+2) := ⟨x - v m - 2, by omega⟩
  obtain rfl : x' = e + 1 := by omega
  obtain rfl : N' = N + 1 + e + r.sum := by omega
  subst e1 e3
  exact Rounds.next (.up m e r N)

theorem rdown {M m j N x' N' : Nat} {r r' : List Nat} (hM : M = m+2) (h : j + 2 ≤ v M) (e2 : x' = v M + j + 2)
    (e3 : r' = r) (e4 : N' + j + 1 = 2*N + r.sum + v M) : Rounds ⟨M, j, r, N⟩ ⟨m, x', r', N'⟩ := by
  subst hM; subst r'; subst x'
  obtain ⟨q, hq⟩ : ∃ q, v (m+2) = j + (q+2) := ⟨v (m+2) - j - 2, by omega⟩
  obtain rfl : N' = 2*N + r.sum + q + 1 := by omega
  exact Rounds.next (.down m j q r N hq)

theorem rbelow {M m j N m' x' N' : Nat} {r r' : List Nat} (hM : M = m+2) (h : v M = j + 1) (e1 : m' = m+1)
    (e2 : x' + v m = 2 * v M) (e3 : r' = r ++ [2*N+1+r.sum]) (e4 : N' + v m = 2*N + 2*r.sum + 2 * v M) :
    Rounds ⟨M, j, r, N⟩ ⟨m', x', r', N'⟩ := by
  subst hM e1 e3
  have e := v_two m
  obtain ⟨f, hf⟩ : ∃ f, 2 * v (m+2) + 1 = v m + (f+2) := ⟨2 * v (m+2) - v m - 1, by omega⟩
  obtain rfl : x' = f + 1 := by omega
  obtain rfl : N' = 2*N + 1 + r.sum + f + r.sum := by omega
  exact Rounds.next (.below m j f r N h hf)

theorem reat {M m x a N x' N' : Nat} {r r' : List Nat} (hM : M = m+1) (hx : x = v M) (e2 : x' = v (m+2) + 1 + a)
    (e3 : r' = r) (e4 : N' = N + v (m+2) + 2) : Rounds ⟨M, x, a :: r, N⟩ ⟨m, x', r', N'⟩ := by
  subst hM hx; subst x' r' N'; exact Rounds.next (.eat m a r N)

theorem rbump {M m x a N x' N' : Nat} {r r' : List Nat} (hM : M = m+1) (hx : x = v M + 1) (ha : a + 2 ≤ v (m+2))
    (e2 : x' = v (m+2) + 1) (e3 : r' = (a+1) :: (r ++ [N+1])) (e4 : N' = 3*N + 3*r.sum + a + v (m+2)) :
    Rounds ⟨M, x, a :: r, N⟩ ⟨m, x', r', N'⟩ := by
  subst hM hx e2 e3 e4; exact Rounds.next (.bump m a (v (m+2) - a - 2) r N (by omega))

theorem Rounds.of_eq {s t t' : Nums} (h : Rounds s t) (e : t = t') : Rounds s t' := e ▸ h

theorem rmid {m x a N x' N' : Nat} {r r' : List Nat} (hx : x = v m + 1) (h1 : v (m+1) + 2 ≤ a) (h2 : a + 3 ≤ v (m+3))
    (e2 : x' = v m + 2) (e3 : r' = (a+1) :: (r ++ [N+1, N + a + r.sum + 1])) (e4 : N' = 6*N + 6*r.sum + 4*a + v m + 4) :
    Rounds ⟨m, x, a :: r, N⟩ ⟨m, x', r', N'⟩ := by
  subst hx e2 e3 e4
  exact (Rounds.one (.inr (.mid m a r N h1 h2))).of_eq (by simp [r3, N2])

theorem rupper {m z a x N x' N' : Nat} {r r' : List Nat} (ha : a = v (m+3) + 1 + z) (hx : x = v m + 1)
    (h : z + 3 ≤ v (m+3)) (e2 : x' = 1)
    (e3 : r' = (a+1) :: (r ++ [N+1, N + a + r.sum + 1, 2*N + 2*r.sum + 2*a + 1 - v (m+1)]))
    (e4 : N' + z + 3 = 2*(4*N + 4*r.sum + 3*a + z + 3 - v (m+1)) + 1
      + (r.sum + N + 1 + (N + a + r.sum + 1) + (2*N + 2*r.sum + 2*a + 1 - v (m+1))) + v (m+3)) :
    Rounds ⟨m, x, a :: r, N⟩ ⟨m+1, x', r', N'⟩ := by
  subst ha hx e2 e3
  have e1 : v (m+3) = v (m+2) + v (m+1) + 2 := rfl
  have e0 : v (m+2) = v (m+1) + v m + 2 := rfl
  refine (Rounds.one (.inr (.upper m z r N h))).of_eq ?_
  simp only [r3, N2, N3, N4, Nums.mk.injEq, List.cons.injEq, List.append_assoc, List.cons_append, List.nil_append,
    List.sum_append, List.sum_cons, List.sum_nil, List.append_cancel_left_eq, true_and]
  exact ⟨⟨by omega, trivial⟩, by omega⟩

/-! ## Climbs -/

def cb1 (m s j : Nat) : Nat := 3*s + j + v (m+2) - 2
def cb2 (m s j : Nat) : Nat := 4*s + 2*j + v (m+2) + v (m+1) + 1

/-- the blocks of `k` turns -/
def climb (m : Nat) : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | k+1, s, j => cb1 m s j :: cb2 m s j :: climb m k (s + cb1 m s j + cb2 m s j) (j+2)

/-- one turn: `down` (or `below`), `up`, `up` -/
theorem turn (m j N : Nat) (r : List Nat) (hj : 1 ≤ j) (h : j + 1 ≤ v (m+2)) (hN : N + 1 = r.sum + j) :
    Rounds ⟨m+2, j, r, N⟩ ⟨m+2, j+2, r ++ [cb1 m r.sum j, cb2 m r.sum j],
      (r ++ [cb1 m r.sum j, cb2 m r.sum j]).sum + (j+2) - 1⟩ := by
  have e2 := v_two m
  have e1 := v_le m
  have mid : Rounds ⟨m+2, j, r, N⟩ ⟨m+1, v (m+1) + j + 3, r ++ [cb1 m r.sum j], cb2 m r.sum j - 1⟩ := by
    by_cases hb : v (m+2) = j + 1
    · exact rbelow rfl hb rfl (by omega) (by rw [show cb1 m r.sum j = 2*N+1+r.sum by unfold cb1; omega])
        (by unfold cb2; omega)
    · refine (rdown (m := m) (x' := v (m+2) + j + 2) (N' := cb1 m r.sum j - 1) rfl (by omega) rfl rfl
        (by unfold cb1; omega)).trans ?_
      exact rup (by omega) rfl (by omega) (by rw [show cb1 m r.sum j - 1 + 1 = cb1 m r.sum j by unfold cb1; omega])
        (by unfold cb1 cb2; omega)
  refine mid.trans (rup (by omega) rfl (by omega) ?_ ?_)
  · rw [show cb2 m r.sum j - 1 + 1 = cb2 m r.sum j by unfold cb2; omega]; simp
  · simp; unfold cb1 cb2; omega

theorem climbs (m : Nat) : ∀ k j N (r : List Nat), 1 ≤ j → j + 2*k ≤ v (m+2) + 1 → N + 1 = r.sum + j →
    Rounds ⟨m+2, j, r, N⟩ ⟨m+2, j+2*k, r ++ climb m k r.sum j, (r ++ climb m k r.sum j).sum + (j+2*k) - 1⟩
  | 0, j, N, r, _, _, hN => by
    obtain rfl : N = r.sum + j - 1 := by omega
    simpa [climb] using Rounds.refl _
  | k+1, j, N, r, hj, h, hN => by
    refine (turn m j N r hj (by omega) hN).trans ?_
    have := climbs m k (j+2) ((r ++ [cb1 m r.sum j, cb2 m r.sum j]).sum + (j+2) - 1) (r ++ [cb1 m r.sum j, cb2 m r.sum j]) (by omega) (by omega) (by omega)
    rw [show (r ++ [cb1 m r.sum j, cb2 m r.sum j]).sum = r.sum + cb1 m r.sum j + cb2 m r.sum j by simp; omega,
      show j + 2 + 2*k = j + 2*(k+1) by omega,
      show r ++ [cb1 m r.sum j, cb2 m r.sum j] ++ climb m k (r.sum + cb1 m r.sum j + cb2 m r.sum j) (j+2)
        = r ++ climb m (k+1) r.sum j by simp [climb]] at this
    rw [show (r ++ [cb1 m r.sum j, cb2 m r.sum j]).sum = r.sum + cb1 m r.sum j + cb2 m r.sum j by simp; omega]
    exact this

/-- the sum grows by the factor 8 per turn; `V` bounds what is added -/
theorem climb_sum (m V : Nat) (hV : v (m+2) ≤ V) (q : Nat) (hq : (v (m+2) + v (m+1) + 1) % 2 = q) :
    ∀ k S j, 1 ≤ j → j + 2*k ≤ V → (S + j + v (m+2)) % 2 = q →
      8^k * S ≤ S + (climb m k S j).sum ∧ S + (climb m k S j).sum + V ≤ 8^k * (S + V) ∧ (climb m k S j).sum % 2 = 0
  | 0, S, j, _, _, _ => by simp [climb]
  | k+1, S, j, hj, h, hp => by
    have hv : v (m+1) + 2 ≤ v (m+2) := by rw [v_two]; omega
    obtain ⟨a1, a2, a3⟩ := climb_sum m V hV q hq k (S + cb1 m S j + cb2 m S j) (j+2) (by omega) (by omega)
      (by unfold cb1 cb2 at *; omega)
    have l1 : 8*S ≤ S + cb1 m S j + cb2 m S j := by unfold cb1 cb2; omega
    have l2 : S + cb1 m S j + cb2 m S j + V ≤ 8*(S+V) := by unfold cb1 cb2; omega
    have b1 := Nat.mul_le_mul_left (8^k) l1
    have b2 := Nat.mul_le_mul_left (8^k) l2
    simp only [climb, List.sum_cons, Nat.pow_succ]
    refine ⟨?_, ?_, ?_⟩
    · rw [Nat.mul_assoc]; omega
    · rw [Nat.mul_assoc]; omega
    · unfold cb1 cb2 at *; omega

/-! ## Bounds -/

theorem bl_iff {lo hi f e a : Nat} : Bl lo hi f e a ↔ f * (2^e * lo) ≤ a ∧ a ≤ f * (2^e * hi) := by
  unfold Bl; simp only [Nat.mul_assoc]

theorem bl_shift {lo hi f e k a : Nat} : Bl lo hi f (e+k) a ↔ Bl lo hi (f * 2^k) e a := by
  unfold Bl
  rw [show f * 2^(e+k) = f * 2^k * 2^e by rw [Nat.pow_add, Nat.mul_comm (2^e), Nat.mul_assoc]]

theorem bl_mono {lo hi lo' hi' f e a : Nat} (h : Bl lo hi f e a) (h1 : lo' ≤ lo) (h2 : hi ≤ hi') : Bl lo' hi' f e a :=
  ⟨Nat.le_trans (Nat.mul_le_mul_left _ h1) h.1, Nat.le_trans h.2 (Nat.mul_le_mul_left _ h2)⟩

/-- **The size lemma**: within `d` of `c * S` -/
theorem near {lo hi e S c y d W : Nat} (hS : Bl lo hi 1 e S) (hW : d < W * 2^e) (hc : 1 ≤ c)
    (h1 : c * S ≤ y + d) (h2 : y ≤ c * S + d) : Bl (lo - W) (hi + W) c e y := by
  rw [bl_iff] at *
  rw [Nat.mul_sub, Nat.mul_add, Nat.mul_sub, Nat.mul_add]
  have a1 : c * (2^e * lo) ≤ c * S := Nat.mul_le_mul_left _ (by omega)
  have a2 : c * S ≤ c * (2^e * hi) := Nat.mul_le_mul_left _ (by omega)
  have a3 : 2^e * W ≤ c * (2^e * W) := Nat.le_mul_of_pos_left _ hc
  have a4 : d < 2^e * W := by rw [Nat.mul_comm]; exact hW
  omega

theorem near' {lo hi e k S f c y d W : Nat} (hS : Bl lo hi 1 e S) (hW : d < W * 2^e) (hc : c = f * 2^k) (hf : 1 ≤ c)
    (h1 : c * S ≤ y + d) (h2 : y ≤ c * S + d) : Bl (lo - W) (hi + W) f (e+k) y := by
  rw [bl_shift, ← hc]; exact near hS hW hf h1 h2

/-! ## Segments -/

section
variable {lo hi lo' hi' : Nat} (h1 : lo' ≤ lo) (h2 : hi ≤ hi')
include h1 h2

theorem cl_mono (q : Nat) : ∀ e k l, Cl lo hi q e k l → Cl lo' hi' q e k l
  | _, 0, l, h => h
  | e, k+1, l, h => by
    simp only [Cl] at h ⊢
    obtain ⟨a, b, l', hl, ha, hb, pa, pb, hc⟩ := h
    exact ⟨a, b, l', hl, bl_mono ha h1 h2, bl_mono hb h1 h2, pa, pb, cl_mono q _ _ _ hc⟩

theorem qs_mono : ∀ ss l, Qs lo hi ss l → Qs lo' hi' ss l
  | [], l, h => h
  | .one f e q :: ss, l, h => by
    simp only [Qs] at h ⊢
    obtain ⟨a, l', hl, ha, pa, hq⟩ := h
    exact ⟨a, l', hl, bl_mono ha h1 h2, pa, qs_mono ss l' hq⟩
  | .climb e k q :: ss, l, h => by
    simp only [Qs] at h ⊢
    obtain ⟨l₁, l₂, hl, hc, hq⟩ := h
    exact ⟨l₁, l₂, hl, cl_mono h1 h2 q _ _ _ hc, qs_mono ss l₂ hq⟩
end

theorem qs_append {lo hi : Nat} : ∀ ss D ss' D', Qs lo hi ss D → Qs lo hi ss' D' → Qs lo hi (ss ++ ss') (D ++ D')
  | [], D, _, _, h, h' => by simp only [Qs] at h; subst h; simpa using h'
  | .one f e q :: ss, D, ss', D', h, h' => by
    simp only [Qs, List.cons_append] at h ⊢
    obtain ⟨a, l', hl, ha, pa, hq⟩ := h
    exact ⟨a, l' ++ D', by simp [hl], ha, pa, qs_append ss l' ss' D' hq h'⟩
  | .climb e k q :: ss, D, ss', D', h, h' => by
    simp only [Qs, List.cons_append] at h ⊢
    obtain ⟨l₁, l₂, hl, hc, hq⟩ := h
    exact ⟨l₁, l₂ ++ D', by simp [hl], hc, qs_append ss l₂ ss' D' hq h'⟩

theorem pow_lo (e k x : Nat) : 2^(e+k) * x = 2^k * (2^e * x) := by
  rw [Nat.pow_add, Nat.mul_comm (2^e), Nat.mul_assoc]

/-- the blocks of a climb are a climb segment -/
theorem climb_cl (m V lo hi q : Nat) (hV : v (m+2) ≤ V) (hq : (v (m+2) + v (m+1) + 1) % 2 = q) :
    ∀ k S j e, 1 ≤ j → j + 2*k ≤ V → (S + j + v (m+2)) % 2 = q → 2^e * lo ≤ S → S + V ≤ 2^e * hi →
      Cl lo hi q e k (climb m k S j)
  | 0, _, _, _, _, _, _, _, _ => rfl
  | k+1, S, j, e, hj, h, hp, hl, hh => by
    have hv : v (m+1) + 2 ≤ v (m+2) := by rw [v_two]; omega
    simp only [climb, Cl]
    refine ⟨_, _, _, rfl, ?_, ?_, by unfold cb1; omega, by unfold cb2; omega, ?_⟩
    · rw [bl_iff]; unfold cb1; omega
    · rw [bl_iff, pow_lo, pow_lo]; unfold cb2; simp only [Nat.reducePow]; omega
    · refine climb_cl m V lo hi q hV hq k _ _ _ (by omega) (by omega) (by unfold cb1 cb2 at *; omega) ?_ ?_
      · rw [pow_lo]; unfold cb1 cb2; simp only [Nat.reducePow]; omega
      · rw [pow_lo]; unfold cb1 cb2; simp only [Nat.reducePow]; omega

/-! ## The widened bounds -/

def wd (e d : Nat) : Nat := if Nat.log2 d < e then 1 else d / 2^e + 1

theorem wd_spec (e d : Nat) : d < wd e d * 2^e := by
  unfold wd
  split
  · rename_i h
    have := @Nat.lt_log2_self d
    have := Nat.pow_le_pow_right (n := 2) (by decide) h
    omega
  · have := Nat.div_add_mod d (2^e)
    have := Nat.mod_lt d (Nat.two_pow_pos e)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
    omega

theorem push_eq (t : PS) (m j : Nat) (L : List Nat) (new : List Seg) (de d ps : Nat) :
    t.push m j L new de d ps = ⟨m, j, L, new ++ t.segs, t.e + de, t.lo - wd t.e d, t.hi + wd t.e d, ps % 2⟩ := rfl

theorem match_push {t : PS} {s' : Nums} {m' j' de d ps : Nat} {L' : List Nat} {new : List Seg} (D B : List Nat)
    (hQ : Qs t.lo t.hi t.segs.reverse D) (hm : s'.m = m') (hj : s'.j = j') (ht : s'.N + 1 = s'.r.sum + s'.j)
    (hr : s'.r = L' ++ (D ++ B)) (hB : Qs (t.lo - wd t.e d) (t.hi + wd t.e d) new.reverse B)
    (hS : Bl (t.lo - wd t.e d) (t.hi + wd t.e d) 1 (t.e + de) s'.r.sum) (hp : s'.r.sum % 2 = ps % 2) :
    Match (t.push m' j' L' new de d ps) s' := by
  rw [push_eq]
  refine ⟨hm, hj, ht, hS, hp, D ++ B, hr, ?_⟩
  simp only [List.reverse_append]
  exact qs_append _ _ _ _ (qs_mono (Nat.sub_le _ _) (Nat.le_add_right _ _) _ _ hQ) hB

/-! ## The moves -/

section
variable {m j e lo hi ps : Nat} {L : List Nat} {segs : List Seg} {s : Nums}

theorem sound_up (hM : Match ⟨m, j, L, segs, e, lo, hi, ps⟩ s) (c : v m + 2 ≤ j) :
    ∃ s', Rounds s s' ∧ Match ((⟨m, j, L, segs, e, lo, hi, ps⟩ : PS).push (m + 1) (j - v m - 1) L
        [Seg.one 1 e ((ps + j) % 2)] 1 j j) s' := by
  obtain ⟨sm, sj, r, N⟩ := s
  obtain ⟨hm, hj, ht, hS, hp, D, hr, hQ⟩ := hM
  simp only at hm hj ht hS hp hr hQ
  subst sm sj
  have W := wd_spec e j
  refine ⟨⟨m+1, j - v m - 1, r ++ [N+1], N + j - v m - 1 + r.sum⟩, rup c rfl (by omega) rfl (by omega), ?_⟩
  refine match_push D [N+1] hQ rfl rfl ?_ ?_ ?_ ?_ ?_
  · simp; omega
  · simp [hr]
  · simp only [List.reverse_cons, List.reverse_nil, List.nil_append, Qs]
    exact ⟨N+1, [], rfl, near hS W (Nat.le_refl _) (by omega) (by omega), by omega, rfl⟩
  · simp only [List.sum_append, List.sum_cons, List.sum_nil]
    exact near' (c := 2) hS W rfl (by decide) (by omega) (by omega)
  · simp; omega

theorem sound_climb (hM : Match ⟨m, j, L, segs, e, lo, hi, ps⟩ s) (c1 : j < v m)
    (c2 : 1 ≤ j ∧ 2 ≤ m ∧ (ps + j + v m) % 2 = (v m + v (m - 1) + 1) % 2) :
    ∃ s', Rounds s s' ∧ Match ((⟨m, j, L, segs, e, lo, hi, ps⟩ : PS).push m (j + 2 * ((v m + 1 - j) / 2)) L
        [Seg.climb e ((v m + 1 - j) / 2) ((v m + v (m - 1) + 1) % 2)] (3 * ((v m + 1 - j) / 2)) (v m + 1) ps) s' := by
  obtain ⟨hj1, hm2, hpar⟩ := c2
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  rw [show n + 2 - 1 = n + 1 from rfl] at hpar ⊢
  have hk1 : j + 2 * ((v (n+2) + 1 - j) / 2) ≤ v (n+2) + 1 := by omega
  generalize (v (n+2) + 1 - j) / 2 = k at hk1 ⊢
  obtain ⟨sm, sj, r, N⟩ := s
  obtain ⟨hm, hj, ht, hS, hp, D, hr, hQ⟩ := hM
  simp only at hm hj ht hS hp hr hQ
  subst sm sj
  refine ⟨_, climbs n k j N r hj1 hk1 ht, ?_⟩
  have W := wd_spec e (v (n+2) + 1)
  have W' : v (n+2) + 1 < 2^e * wd e (v (n+2) + 1) := by rw [Nat.mul_comm]; exact W
  rw [bl_iff] at hS
  obtain ⟨a1, a2, a3⟩ := climb_sum n (v (n+2) + 1) (by omega) _ rfl k r.sum j hj1 hk1 (by omega)
  refine match_push D (climb n k r.sum j) hQ rfl rfl ?_ ?_ ?_ ?_ ?_
  · simp only [List.sum_append]; omega
  · simp [hr]
  · simp only [List.reverse_cons, List.reverse_nil, List.nil_append, Qs]
    refine ⟨climb n k r.sum j, [], by simp, ?_, rfl⟩
    refine climb_cl n (v (n+2) + 1) _ _ _ (by omega) rfl k r.sum j e hj1 hk1 (by omega) ?_ ?_
    · rw [Nat.mul_sub]; omega
    · rw [Nat.mul_add]; omega
  · rw [bl_iff, pow_lo, pow_lo, Nat.pow_mul]
    simp only [Nat.reducePow, List.sum_append, Nat.one_mul]
    have b1 := Nat.mul_le_mul_left (8^k) (show 2^e * (lo - wd e (v (n+2) + 1)) ≤ r.sum by rw [Nat.mul_sub]; omega)
    have b2 := Nat.mul_le_mul_left (8^k)
      (show r.sum + (v (n+2) + 1) ≤ 2^e * (hi + wd e (v (n+2) + 1)) by rw [Nat.mul_add]; omega)
    omega
  · simp only [List.sum_append]; omega

/-- facts about `v` for `omega` -/
theorem vfacts (n : Nat) : v (n+2) = v (n+1) + v n + 2 ∧ v (n+1+1) = v (n+2) ∧ v (n+3) = v (n+2) + v (n+1) + 2 ∧
    v (n+1+2) = v (n+3) ∧ v (n+1+3) = v (n+3) + v (n+2) + 2 ∧ v (n+4) = v (n+1+3) ∧ v n ≤ v (n+1) ∧ 1 ≤ v (n+1) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, v_le n, by
    induction n with
    | zero => decide
    | succ n ih => have := v_le (n+1); omega⟩

theorem sound_eat {a : Nat} (hM : Match ⟨m, j, a :: L, segs, e, lo, hi, ps⟩ s) (c1 : ¬ m = 0) (c2 : j = v m) :
    ∃ s', Rounds s s' ∧ Match ((⟨m, j, a :: L, segs, e, lo, hi, ps⟩ : PS).push (m + 1) (a + 1) L
        [Seg.one 1 (e + 1) ((ps + a + (ps + v m + v (m + 1) + 2) + (a + v m + 2)) % 2),
          Seg.one 1 e ((ps + v m + v (m + 1) + 2) % 2)]
        2 (8 * (a + (v (m + 1) + v m + 2 + v (m + 1) + 2)) + 100) (a + v m + 2)) s' := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := vfacts n
  obtain ⟨sm, sj, r, N⟩ := s
  obtain ⟨hm, hj, ht, hS, hp, D, hr, hQ⟩ := hM
  simp only at hm hj ht hS hp hr hQ
  subst sm sj r
  simp only [List.cons_append, List.sum_cons, List.sum_append] at ht hS hp
  have W := wd_spec e (8 * (a + (v (n + 1 + 1) + v (n+1) + 2 + v (n + 1 + 1) + 2)) + 100)
  obtain ⟨N2, hN2⟩ : ∃ N2, N2 = N + 2 * v (n+2) + a + (L.sum + D.sum) + 2 - v n := ⟨_, rfl⟩
  refine ⟨⟨n+1+1, a+1, (L ++ D) ++ [N + v (n+2) + 3] ++ [N2 + 1],
    N2 + (v (n+2) + a - v n) + (L.sum + D.sum + N + v (n+2) + 3) - v (n+1) - 1⟩, ?_, ?_⟩
  · refine (reat (m := n) (x' := v (n+2) + 1 + a) (N' := N + v (n+2) + 2) rfl (by omega) rfl rfl rfl).trans ?_
    refine (rup (m' := n+1) (x' := v (n+2) + a - v n) (N' := N2) (by omega) rfl (by omega) rfl ?_).trans ?_
    · (try simp only [List.append_eq, List.sum_append, List.sum_cons, List.sum_nil]); omega
    · exact rup (by omega) rfl (by omega) rfl (by (try simp only [List.append_eq, List.sum_append, List.sum_cons, List.sum_nil]); omega)
  refine match_push D [N + v (n+2) + 3, N2 + 1] hQ rfl rfl ?_ ?_ ?_ ?_ ?_
  · (try simp only [List.append_eq, List.sum_append, List.sum_cons, List.sum_nil]); omega
  · simp
  · simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, Qs]
    refine ⟨_, _, rfl, near hS W (Nat.le_refl _) (by omega) (by omega), by omega, _, [], rfl,
      near' (c := 2) hS W rfl (by decide) ?_ ?_, ?_, rfl⟩ <;> (try simp only [List.append_eq, List.sum_append, List.sum_cons, List.sum_nil]) <;> omega
  · (try simp only [List.append_eq, List.sum_append, List.sum_cons, List.sum_nil])
    exact near' (c := 4) hS W rfl (by decide) (by omega) (by omega)
  · (try simp only [List.append_eq, List.sum_append, List.sum_cons, List.sum_nil]); omega

theorem sound_bump {a : Nat} (hM : Match ⟨m, j, a :: L, segs, e, lo, hi, ps⟩ s) (c1 : ¬ m = 0) (c2 : ¬ v m + 2 ≤ j)
    (c3 : ¬ j < v m) (c4 : ¬ j = v m) (c5 : a + 2 ≤ v (m + 1)) :
    ∃ s', Rounds s s' ∧ Match ((⟨m, j, a :: L, segs, e, lo, hi, ps⟩ : PS).push (m + 1) 1 ((a + 1) :: L)
        [Seg.one 1 (e + 3) ((ps + 1 + (ps + j + 1 + 1) + (ps + j + 1 + (ps + a) + a + v (m + 1) + 1) + v m) % 2),
          Seg.one 3 (e + 1) ((ps + j + 1 + (ps + a) + a + v (m + 1) + 1) % 2), Seg.one 1 e ((ps + j + 1 + 1) % 2)]
        4 (8 * (a + (v (m + 1) + v m + 2 + v (m + 1) + 2)) + 100) (v m)) s' := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := vfacts n
  obtain rfl : j = v (n+1) + 1 := by omega
  obtain ⟨sm, sj, r, N⟩ := s
  obtain ⟨hm, hj, ht, hS, hp, D, hr, hQ⟩ := hM
  simp only at hm hj ht hS hp hr hQ
  subst sm sj r
  simp only [List.cons_append, List.sum_cons, List.sum_append] at ht hS hp
  have W := wd_spec e (8 * (a + (v (n + 1 + 1) + v (n+1) + 2 + v (n + 1 + 1) + 2)) + 100)
  obtain ⟨N1, h1⟩ : ∃ N1, N1 = 3*N + 3*(L.sum + D.sum) + a + v (n+2) := ⟨_, rfl⟩
  obtain ⟨N2, h2⟩ : ∃ N2, N2 = N1 + v (n+2) + (a + 1 + (L.sum + D.sum) + N + 1) - v n := ⟨_, rfl⟩
  refine ⟨⟨n+1+1, 1, (a+1) :: ((L ++ D) ++ [N+1]) ++ [N1+1] ++ [N2+1],
    N2 + (v (n+2) - v n) + (a + 1 + (L.sum + D.sum) + N + 1 + N1 + 1) - v (n+1) - 1⟩, ?_, ?_⟩
  · refine (rbump (m := n) (x' := v (n+2) + 1) (N' := N1) rfl rfl (by omega) rfl rfl (by simp [h1])).trans ?_
    refine (rup (m' := n+1) (x' := v (n+2) - v n) (N' := N2) (by omega) rfl (by omega) rfl ?_).trans ?_
    · (try simp only [List.append_eq, List.sum_append, List.sum_cons, List.sum_nil]); omega
    · exact rup (by omega) rfl (by omega) rfl (by (try simp only [List.append_eq, List.sum_append, List.sum_cons, List.sum_nil]); omega)
  refine match_push D [N+1, N1+1, N2+1] hQ rfl rfl ?_ ?_ ?_ ?_ ?_
  · (try simp only [List.append_eq, List.sum_append, List.sum_cons, List.sum_nil]); omega
  · simp
  · simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, Qs]
    refine ⟨_, _, rfl, near hS W (Nat.le_refl _) (by omega) (by omega), by omega, _, _, rfl,
      near' (c := 6) hS W rfl (by decide) ?_ ?_, ?_, _, [], rfl, near' (c := 8) hS W rfl (by decide) ?_ ?_, ?_, rfl⟩ <;>
      (try simp only [List.append_eq, List.sum_append, List.sum_cons, List.sum_nil]) <;> omega
  · (try simp only [List.append_eq, List.sum_append, List.sum_cons, List.sum_nil])
    exact near' (c := 16) hS W rfl (by decide) (by omega) (by omega)
  · (try simp only [List.append_eq, List.sum_append, List.sum_cons, List.sum_nil]); omega

theorem sound_mid {a : Nat} (hM : Match ⟨m, j, a :: L, segs, e, lo, hi, ps⟩ s) (c2 : ¬ v m + 2 ≤ j)
    (c3 : ¬ j < v m) (c4 : ¬ j = v m)
    (c5 : v (m + 1) + 2 ≤ a ∧ a + 3 ≤ v (m + 1) + v m + 2 + v (m + 1) + 2) :
    ∃ s', Rounds s s' ∧ Match ((⟨m, j, a :: L, segs, e, lo, hi, ps⟩ : PS).push (m + 1) 1 ((a + 1) :: L)
        [Seg.one 3 (e + 2) ((v m + 5) % 2), Seg.one 1 (e + 1) ((ps + j + 1 + ps + 1) % 2),
          Seg.one 1 e ((ps + j + 1 + 1) % 2)]
        4 (8 * (a + (v (m + 1) + v m + 2 + v (m + 1) + 2)) + 100)
        (ps + 1 + (ps + j + 1 + 1) + (ps + j + 1 + ps + 1) + (v m + 5))) s' := by
  have f1 : v (m+2) = v (m+1) + v m + 2 := rfl
  have f2 : v (m+3) = v (m+2) + v (m+1) + 2 := rfl
  have f7 := v_le m
  obtain rfl : j = v m + 1 := by omega
  obtain ⟨sm, sj, r, N⟩ := s
  obtain ⟨hm, hj, ht, hS, hp, D, hr, hQ⟩ := hM
  simp only at hm hj ht hS hp hr hQ
  subst sm sj r
  simp only [List.cons_append, List.sum_cons, List.sum_append] at ht hS hp
  have W := wd_spec e (8 * (a + (v (m + 1) + v m + 2 + v (m + 1) + 2)) + 100)
  obtain ⟨N1, h1⟩ : ∃ N1, N1 = 6*N + 6*(L.sum + D.sum) + 4*a + v m + 4 := ⟨_, rfl⟩
  refine ⟨⟨m+1, 1, (a+1) :: ((L ++ D) ++ [N+1, N + a + (L ++ D).sum + 1]) ++ [N1+1],
    N1 + (v m + 2) + (a + 1 + (L.sum + D.sum) + N + 1 + (N + a + (L.sum + D.sum) + 1)) - v m - 1⟩, ?_, ?_⟩
  · refine (rmid (x' := v m + 2) (N' := N1) rfl (by omega) (by omega) rfl rfl (by simp [h1])).trans ?_
    exact rup (by omega) rfl (by omega) rfl (by (try simp only [List.append_eq, List.sum_append, List.sum_cons, List.sum_nil]); omega)
  refine match_push D [N+1, N + a + (L ++ D).sum + 1, N1+1] hQ rfl rfl ?_ ?_ ?_ ?_ ?_
  · (try simp only [List.append_eq, List.sum_append, List.sum_cons, List.sum_nil]); omega
  · simp
  · simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, Qs]
    refine ⟨_, _, rfl, near hS W (Nat.le_refl _) (by omega) (by omega), by omega, _, _, rfl,
      near' (c := 2) hS W rfl (by decide) ?_ ?_, ?_, _, [], rfl, near' (c := 12) hS W rfl (by decide) ?_ ?_, ?_, rfl⟩ <;>
      (try simp only [List.append_eq, List.sum_append, List.sum_cons, List.sum_nil]) <;> omega
  · (try simp only [List.append_eq, List.sum_append, List.sum_cons, List.sum_nil])
    exact near' (c := 16) hS W rfl (by decide) (by omega) (by omega)
  · (try simp only [List.append_eq, List.sum_append, List.sum_cons, List.sum_nil]); omega

set_option maxHeartbeats 2000000 in
theorem sound_upper {a : Nat} (hM : Match ⟨m, j, a :: L, segs, e, lo, hi, ps⟩ s) (c1 : ¬ m = 0) (c2 : ¬ v m + 2 ≤ j)
    (c3 : ¬ j < v m) (c4 : ¬ j = v m)
    (c5 : v (m + 1) + v m + 2 + v (m + 1) + 2 + 1 ≤ a ∧ a + 2 ≤ 2 * (v (m + 1) + v m + 2 + v (m + 1) + 2) ∧
      3 ≤ v (m + 1)) :
    ∃ s', Rounds s s' ∧ Match ((⟨m, j, a :: L, segs, e, lo, hi, ps⟩ : PS).push (m + 1) 3 ((a + 1) :: L)
        [Seg.one 1 (e + 6) ((ps + 1 + (ps + j + 1 + 1) + (ps + j + 1 + ps + 1) + (ps + j + 1 + ps + (a + v (m + 1) + 1) + (ps + a) + (ps + j + 1 + 1) + 1) + (ps + 1 + (ps + j + 1 + 1) + (ps + j + 1 + ps + 1) + (ps + j + 1 + ps + (a + v (m + 1) + 1) + (ps + a) + (ps + j + 1 + 1) + 1) + v (m + 1) + 1) + v m) % 2), Seg.one 7 (e + 3) ((ps + 1 + (ps + j + 1 + 1) + (ps + j + 1 + ps + 1) + (ps + j + 1 + ps + (a + v (m + 1) + 1) + (ps + a) + (ps + j + 1 + 1) + 1) + v (m + 1) + 1) % 2), Seg.one 1 (e + 2) ((ps + j + 1 + ps + (a + v (m + 1) + 1) + (ps + a) + (ps + j + 1 + 1) + 1) % 2),
          Seg.one 1 (e + 1) ((ps + j + 1 + ps + 1) % 2), Seg.one 1 e ((ps + j + 1 + 1) % 2)]
        7 (100 * (a + (v (m + 1) + v m + 2 + v (m + 1) + 2)) + 100) (v m)) s' := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := vfacts n
  obtain rfl : j = v (n+1) + 1 := by omega
  obtain ⟨sm, sj, r, N⟩ := s
  obtain ⟨hm, hj, ht, hS, hp, D, hr, hQ⟩ := hM
  simp only at hm hj ht hS hp hr hQ
  subst sm sj r
  simp only [List.cons_append, List.sum_cons, List.sum_append] at ht hS hp
  have W := wd_spec e (100 * (a + (v (n + 1 + 1) + v (n+1) + 2 + v (n + 1 + 1) + 2)) + 100)
  obtain ⟨z, hz⟩ : ∃ z, a = v (n+1+3) + 1 + z := ⟨a - v (n+1+3) - 1, by omega⟩
  obtain ⟨B3, h3⟩ : ∃ B3, B3 + v (n+1+1) = 2*N + 2*(L.sum + D.sum) + 2*a + 1 :=
    ⟨2*N + 2*(L.sum + D.sum) + 2*a + 1 - v (n+1+1), by omega⟩
  obtain ⟨Nu, hu⟩ : ∃ Nu, Nu + z + 3 + 2 * v (n+1+1) = 2*(4*N + 4*(L.sum + D.sum) + 3*a + z + 3) + 1
      + ((L.sum + D.sum) + N + 1 + (N + a + (L.sum + D.sum) + 1) + B3) + v (n+1+3) :=
    ⟨2*(4*N + 4*(L.sum + D.sum) + 3*a + z + 3) + 1 + ((L.sum + D.sum) + N + 1 + (N + a + (L.sum + D.sum) + 1) + B3)
      + v (n+1+3) - (z + 3 + 2 * v (n+1+1)), by omega⟩
  obtain ⟨ru, hru⟩ : ∃ ru, ru = (a+1) :: ((L ++ D) ++ [N+1, N + a + (L ++ D).sum + 1, B3]) := ⟨_, rfl⟩
  have hsu : ru.sum = a + 1 + (L.sum + D.sum) + (N+1) + (N + a + (L.sum + D.sum) + 1) + B3 := by
    subst hru; (try simp only [List.append_eq, List.sum_append, List.sum_cons, List.sum_nil]); omega
  obtain ⟨Nd, hd⟩ : ∃ Nd, Nd + 2 = 2*Nu + ru.sum + v (n+1+1) := ⟨2*Nu + ru.sum + v (n+1+1) - 2, by omega⟩
  obtain ⟨N1, h1⟩ : ∃ N1, N1 + v n + 1 = Nd + (v (n+1+1) + 3) + ru.sum :=
    ⟨Nd + (v (n+1+1) + 3) + ru.sum - (v n + 1), by omega⟩
  obtain ⟨N2, h2⟩ : ∃ N2, N2 + v (n+1) + 1 = N1 + (v (n+1) + 4) + (ru.sum + Nd + 1) :=
    ⟨N1 + (v (n+1) + 4) + (ru.sum + Nd + 1) - (v (n+1) + 1), by omega⟩
  refine ⟨⟨n+1+1, 3, ru ++ [Nd+1] ++ [N1+1], N2⟩, ?_, ?_⟩
  · refine (rupper (m := n+1) (z := z) (x' := 1) (r' := ru) (N' := Nu) hz rfl (by omega) rfl
      (by rw [hru, show B3 = 2*N + 2*(L ++ D).sum + 2*a + 1 - v (n+1+1) by simp only [List.sum_append]; omega]; rfl) (by (try simp only [List.append_eq, List.sum_append, List.sum_cons, List.sum_nil]); omega)).trans ?_
    refine (rdown (m := n) (x' := v (n+1+1) + 1 + 2) (N' := Nd) rfl (by omega) rfl rfl (by omega)).trans ?_
    refine (rup (m' := n+1) (x' := v (n+1) + 4) (N' := N1) (by omega) rfl (by omega) rfl (by omega)).trans ?_
    exact rup (by omega) rfl (by omega) rfl (by (try simp only [List.append_eq, List.sum_append, List.sum_cons, List.sum_nil]); omega)
  clear c1 c2 c3 c4 f6 f4
  subst hru
  refine match_push D [N+1, N + a + (L ++ D).sum + 1, B3, Nd+1, N1+1] hQ rfl rfl ?_ ?_ ?_ ?_ ?_
  · (try simp only [List.append_eq, List.sum_append, List.sum_cons, List.sum_nil]); omega
  · simp
  · simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, Qs]
    refine ⟨_, _, rfl, near hS W (Nat.le_refl _) (by omega) (by omega), by omega,
      _, _, rfl, near' (c := 2) hS W rfl (by decide) ?_ ?_, ?_,
      _, _, rfl, near' (c := 4) hS W rfl (by decide) ?_ ?_, ?_,
      _, _, rfl, near' (c := 56) hS W rfl (by decide) ?_ ?_, ?_,
      _, [], rfl, near' (c := 64) hS W rfl (by decide) ?_ ?_, ?_, rfl⟩ <;>
      (try simp only [List.append_eq, List.sum_append, List.sum_cons, List.sum_nil]) <;> omega
  · (try simp only [List.append_eq, List.sum_append, List.sum_cons, List.sum_nil])
    exact near' (c := 128) hS W rfl (by decide) (by omega) (by omega)
  · (try simp only [List.append_eq, List.sum_append, List.sum_cons, List.sum_nil]); omega

end

/-- **The producer is sound.** -/
theorem pstep_sound : PstepSound := by
  intro t t' s h hM
  obtain ⟨m, j, L, segs, e, lo, hi, ps⟩ := t
  unfold pstep at h
  simp only [vp_eq, vf_eq] at h
  split at h
  · cases h; exact sound_up hM (by assumption)
  split at h
  · split at h
    · cases h; exact sound_climb hM (by assumption) (by assumption)
    · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h; exact sound_eat hM (by assumption) (by assumption)
  split at h
  · cases h; exact sound_bump hM (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
  split at h
  · cases h; exact sound_mid hM (by assumption) (by assumption) (by assumption) (by assumption)
  split at h
  · cases h; exact sound_upper hM (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
  cases h

#print axioms pstep_sound

end H97509
