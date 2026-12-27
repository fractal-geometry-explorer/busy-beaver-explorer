import FoldTrip

/-!
# Many round trips at once

`run_ok`: `2^j` round trips of a long word are those of the short word whose middle part is the sum (XOR) of the chunks of
`2^j` letters, and the new middle part is the running XOR of the chunks.  `no_halt_of_go` turns a finished fast run into a
statement about the run from blank tape.
-/

namespace H174142
namespace Fold
open TM

/-! ## Doubling -/

theorem chunks_eq (j : Nat) {r x : Nat} {C : List (Wd j)} (hl : C.length = r) (h : bits (r * 2 ^ j) x = fls j C) :
    chunks j r x = C :=
  fls_inj j (by rw [chunks_length, hl]) (by rw [fls_chunks, h])

theorem dec_zero : ∀ j, dec j 0 = zr j
  | 0 => rfl
  | j + 1 => by simp only [dec, Nat.zero_shiftRight, dec_zero j]; rfl

/-- `g` replaces `S` by `T`, for every middle part whose chunks have the sum `S.F`. -/
def Spec (j : Nat) (S T : Sy) : Prop :=
  ∀ C : List (Wd j), C ≠ [] → fd j (zr j) C = dec j S.F →
    Mg (T.t - S.t + 12 * (((C.length - 1) * (2 ^ j * 2 ^ j) : Nat) : Int)) (cf S (fls j C))
      (cf T (fls j (scan j (xr j (dec j S.F) (dec j T.F)) C)))

theorem cf_eq {S T : Sy} {m n : List Bool} (hL : S.L = T.L) (hs : S.s = T.s) (hR : S.R = T.R)
    (h : S.u.den ++ (m ++ S.v.den) = T.u.den ++ (n ++ T.v.den)) : cf S m = cf T n := by
  simp only [cf, hL, hs, hR, h]

theorem mid_ok (j : Nat) {g : Sy → Option Sy} (hg : ∀ S T, g S = some T → Spec j S T) {S T : Sy}
    (h : mid g (2 ^ j) S = some T) :
    ∃ q : Wd j, dec (j + 1) T.F = (xr j q (dec (j + 1) S.F).1, xr j (xr j q (dec (j + 1) S.F).1) (dec (j + 1) S.F).2) ∧
      ∀ D : List (Wd j), 2 ≤ D.length → fd j (zr j) D = xr j (dec (j + 1) S.F).1 (dec (j + 1) S.F).2 →
        Mg (T.t - S.t + 12 * (((D.length - 2) * (2 ^ j * 2 ^ j) : Nat) : Int)) (cf S (fls j D))
          (cf T (fls j (scan j q D))) := by
  have hpos : 0 < 2 ^ j := Nat.two_pow_pos j
  have ha : (S.u.n - B) / 2 ^ j * 2 ^ j ≤ S.u.n := Nat.le_trans (Nat.div_mul_le_self _ _) (Nat.sub_le _ _)
  have hb : (S.v.n - 2 - 2 ^ j) / 2 ^ j * 2 ^ j ≤ S.v.n := by
    have := Nat.div_mul_le_self (S.v.n - 2 - 2 ^ j) (2 ^ j); omega
  unfold mid at h
  dsimp only at h
  generalize (S.u.n - B) / 2 ^ j = a at h ha
  generalize (S.v.n - 2 - 2 ^ j) / 2 ^ j = b at h hb
  generalize hM : W.cat (W.cat (S.u.drop (S.u.n - a * 2 ^ j)) ⟨2 * 2 ^ j, S.F⟩) (S.v.take (b * 2 ^ j)) = M at h
  split at h
  · exact absurd h (by simp)
  · next T0 h0 =>
  replace h := (Option.some.inj h).symm
  have hs := hg _ _ h0
  unfold Spec at hs
  dsimp only at hs
  -- the chunks
  let A := chunks j a (S.u.drop (S.u.n - a * 2 ^ j)).x
  let C := chunks j b S.v.x
  let G : List (Wd j) := [(dec (j + 1) S.F).1, (dec (j + 1) S.F).2]
  have hA : fls j A = (S.u.drop (S.u.n - a * 2 ^ j)).den := by
    show fls j (chunks _ _ _) = _
    rw [fls_chunks, W.den]; congr 1; simp only [W.drop]; omega
  have hC : fls j C = (S.v.take (b * 2 ^ j)).den := by
    show fls j (chunks _ _ _) = _
    rw [fls_chunks]; simp only [W.den, W.take]; rw [bits_mod (Nat.le_refl _)]
  have hG : fls j G = bits (2 * 2 ^ j) S.F := by
    have := fl_dec (j + 1) S.F
    rw [show 2 * 2 ^ j = 2 ^ (j + 1) by rw [Nat.pow_succ, Nat.mul_comm], ← this]
    simp [G, fls, fl]
  have hr : (a + 2 + b) * 2 ^ j = a * 2 ^ j + 2 * 2 ^ j + b * 2 ^ j := by rw [Nat.add_mul, Nat.add_mul]
  have hK : chunks j (a + 2 + b) M.x = A ++ (G ++ C) := by
    refine chunks_eq j ?_ ?_
    · simp only [List.length_append, A, C, G, chunks_length, List.length_cons, List.length_nil]; omega
    · have : bits ((a + 2 + b) * 2 ^ j) M.x = M.den := by
        rw [W.den]; congr 1; rw [← hM, hr]; simp only [W.cat, W.drop, W.take]; omega
      rw [this, ← hM, den_cat, den_cat, fls_append, fls_append, hA, hG, hC, List.append_assoc]; rfl
  generalize hf : foldW (2 ^ j) (a + 2 + b) M.x 0 = f at h hs
  have hf : dec j f = fd j (zr j) (A ++ (G ++ C)) := by rw [← hf, fold_ok, hK, dec_zero]
  generalize hN : scanW (2 ^ j) (a + 2 + b) M.x (f ^^^ T0.F) = N at h
  have hNn : N.n = a * 2 ^ j + 2 * 2 ^ j + b * 2 ^ j := by rw [← hN, scanW_n, hr]
  have hNd : N.den = fls j (scan j (xr j (dec j f) (dec j T0.F)) (A ++ (G ++ C))) := by
    rw [← hN, scan_ok, hK, dec_xor]
  generalize xr j (dec j f) (dec j T0.F) = p at hs hNd
  rw [scan_append, scan_append, fls_append, fls_append] at hNd
  have hlen : ∀ (E : List (Wd j)) (s : Wd j) (e : Nat), E.length = e → (fls j (scan j s E)).length = e * 2 ^ j := by
    intro E s e he; rw [fls_length, scan_length, he]
  have lA := hlen A p a (chunks_length _ _ _)
  have lG := hlen G (fd j p A) 2 rfl
  have hNs : N.den = bits (a * 2 ^ j) N.x ++ (bits (2 * 2 ^ j) (N.x >>> (a * 2 ^ j)) ++ (N.drop (a * 2 ^ j + 2 * 2 ^ j)).den) := by
    rw [W.den, hNn, bits_add, bits_add, List.append_assoc]
    simp only [W.den, W.drop, hNn]
    rw [show a * 2 ^ j + 2 * 2 ^ j + b * 2 ^ j - (a * 2 ^ j + 2 * 2 ^ j) = b * 2 ^ j by omega]
  rw [hNd] at hNs
  obtain ⟨e1, e2⟩ := List.append_inj hNs (by rw [lA, bits_length])
  obtain ⟨e2, e3⟩ := List.append_inj e2 (by rw [lG, bits_length])
  refine ⟨fd j p A, ?_, fun D hD hfD => ?_⟩
  · refine dec_of_bits ?_
    rw [h]
    simp only [fl]
    rw [show 2 ^ (j + 1) = 2 * 2 ^ j by rw [Nat.pow_succ, Nat.mul_comm], bits_mod (Nat.le_refl _), ← e2]
    simp [G, scan, fls]
  · have hfG : fd j (zr j) G = xr j (dec (j + 1) S.F).1 (dec (j + 1) S.F).2 := by
      simp only [G, fd]; rw [zero_xr]
    have hsum : ∀ s, fd j s D = fd j s G := fun s => by rw [fd_eq j D, fd_eq j G, hfD, hfG]
    have hs := hs (A ++ (D ++ C)) (by
        intro h; have := congrArg List.length h; simp only [List.length_append, List.length_nil] at this; omega)
      (by rw [hf, fd_append, fd_append, fd_append, fd_append, hsum])
    rw [scan_append, scan_append, fls_append, fls_append, fls_append, fls_append, hsum] at hs
    have c1 : cf S (fls j D) = cf ⟨S.L, S.s, S.u.take (S.u.n - a * 2 ^ j), f, S.v.drop (b * 2 ^ j), S.R, S.t⟩
        (fls j A ++ (fls j D ++ fls j C)) := by
      refine cf_eq rfl rfl rfl ?_
      dsimp only
      rw [den_split (a := S.u) (k := S.u.n - a * 2 ^ j) (Nat.sub_le _ _), hA, hC, den_split (a := S.v) hb]
      simp only [List.append_assoc]
    have c2 : cf T (fls j (scan j (fd j p A) D)) = cf T0 (fls j (scan j p A) ++ (fls j (scan j (fd j p A) D) ++
        fls j (scan j (fd j (fd j p A) G) C))) := by
      rw [h]
      refine cf_eq rfl rfl rfl ?_
      dsimp only
      rw [den_cat, den_cat, ← e3, e1]
      simp only [W.den, W.take, bits_mod (Nat.le_refl _), List.append_assoc]
    rw [c1, c2]
    refine hs.mono ?_
    have hl : (A ++ (D ++ C)).length - 1 = (a + 1 + b) + (D.length - 2) := by
      have h1 : A.length = a := chunks_length _ _ _
      have h2 : C.length = b := chunks_length _ _ _
      rw [List.length_append, List.length_append, h1, h2]; omega
    rw [hl, h, Nat.add_mul (a + 1 + b)]
    dsimp only
    rw [Nat.mul_assoc (a + 1 + b)]
    generalize (a + 1 + b) * (2 ^ j * 2 ^ j) = x
    generalize (D.length - 2) * (2 ^ j * 2 ^ j) = y
    omega

theorem run_ok : ∀ (j : Nat) (S T : Sy), run j S = some T → Spec j S T
  | 0, S, T, h => by
    intro C hC hf
    have hm : fls 0 C ≠ [] := by
      intro e; have := congrArg List.length e
      rw [fls_length] at this; simp at this; exact hC this
    have := trip_ok h (fls 0 C) hm ((pa_eq C false).symm.trans hf)
    rw [show fls 0 (scan 0 (xr 0 (dec 0 S.F) (dec 0 T.F)) C) = _ from sc_eq C _]
    refine this.mono ?_
    rw [fls_length]; simp
  | j + 1, S, T, h => by
    intro C hC hf
    simp only [run] at h
    split at h
    · exact absurd h (by simp)
    · next S1 h1 =>
    obtain ⟨q1, d1, H1⟩ := mid_ok j (run_ok j) h1
    obtain ⟨q2, d2, H2⟩ := mid_ok j (run_ok j) h
    have hl := List.length_pos_iff.2 hC
    have f1 := fd_hv j C (zr (j + 1))
    rw [show (zr (j + 1)).1 = zr j from rfl, show (zr (j + 1)).2 = zr j from rfl, xr_zero, hf] at f1
    have f2 := fd_scan j C q1 (zr (j + 1))
    rw [show (zr (j + 1)).2 = zr j from rfl, hf] at f2
    have a1 := H1 (hv j C) (by rw [hv_length]; omega) f1
    rw [d1] at d2 H2
    have a2 := H2 (scan j q1 (hv j C)) (by rw [scan_length, hv_length]; omega) (by
      rw [f2]; dsimp only; rw [← xr_assoc, xr_self, zero_xr])
    have hq : xr (j + 1) (dec (j + 1) S.F) (dec (j + 1) T.F) = (xr j q2 q1, q2) := by
      rw [d2]
      generalize dec (j + 1) S.F = F
      obtain ⟨F1, F2⟩ := F
      refine Prod.ext ?_ ?_
      · show xr j F1 (xr j q2 (xr j q1 F1)) = _
        have : xr j F1 (xr j q2 (xr j q1 F1)) = xr j (xr j F1 F1) (xr j q2 q1) := by ac_rfl
        rw [this, xr_self, zero_xr]
      · show xr j F2 (xr j (xr j q2 (xr j q1 F1)) (xr j (xr j q1 F1) F2)) = q2
        have : xr j F2 (xr j (xr j q2 (xr j q1 F1)) (xr j (xr j q1 F1) F2)) =
          xr j (xr j F2 F2) (xr j (xr j (xr j q1 F1) (xr j q1 F1)) q2) := by ac_rfl
        rw [this, xr_self, xr_self, zero_xr, zero_xr]
    rw [scan_scan, fls_hv] at a2
    rw [fls_hv] at a1
    rw [hq]
    refine (a1.trans a2).mono ?_
    rw [scan_length, hv_length]
    have e1 : (2 * C.length - 2) * (2 ^ j * 2 ^ j) = 2 * ((C.length - 1) * (2 ^ j * 2 ^ j)) := by
      rw [show 2 * C.length - 2 = 2 * (C.length - 1) by omega, Nat.mul_assoc]
    have e2 : (C.length - 1) * (2 ^ (j + 1) * 2 ^ (j + 1)) = 4 * ((C.length - 1) * (2 ^ j * 2 ^ j)) := by
      rw [Nat.pow_succ, show 2 ^ j * 2 * (2 ^ j * 2) = 4 * (2 ^ j * 2 ^ j) by
        rw [Nat.mul_mul_mul_comm, Nat.mul_comm]]
      rw [Nat.mul_left_comm]
    rw [e1, e2]; omega

/-! ## `2^j` round trips of the whole word -/

def wcf (L : List Bool) (s : Bool) (w : W) (R : List Bool) : Config :=
  ⟨app L blank, app (lets w.den) (app R blank), dc s⟩

theorem big_ok {j : Nat} {L : List Bool} {s : Bool} {w : W} {R : List Bool} {t : Int} {L' : List Bool} {s' : Bool} {w' : W}
    {R' : List Bool} {t' : Int} (h : big j L s w R t = some (L', s', w', R', t')) :
    Mg (t' - t) (wcf L s w R) (wcf L' s' w' R') := by
  unfold big at h
  dsimp only at h
  have hr : (w.n - (2 ^ j + 2) - B) / 2 ^ j * 2 ^ j ≤ w.n - (2 ^ j + 2) :=
    Nat.le_trans (Nat.div_mul_le_self _ _) (Nat.sub_le _ _)
  generalize (w.n - (2 ^ j + 2) - B) / 2 ^ j = r at h hr
  split at h
  · exact absurd h (by simp)
  · next hr0 =>
  split at h
  · exact absurd h (by simp)
  · next T h0 =>
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
  have hp : 0 < r * 2 ^ j := Nat.mul_pos (Nat.pos_of_ne_zero hr0) (Nat.two_pow_pos j)
  have aux : ∀ q n v : Nat, q ≤ n - v → 0 < q → n - v - q ≤ n ∧ n - (n - v - q) = q + (n - (n - v - q + q)) := by
    intros; omega
  have aux := aux _ _ _ hr hp
  generalize hk : w.n - (2 ^ j + 2) - r * 2 ^ j = k at h0 aux ⊢
  generalize hM : (w.drop k).x % 2 ^ (r * 2 ^ j) = M at h0 ⊢
  have H := run_ok j _ _ h0 (chunks j r M) (by
      intro e; have := congrArg List.length e; rw [chunks_length] at this; exact hr0 this)
    (by dsimp only; rw [fold_ok, dec_zero])
  dsimp only at H
  rw [← dec_xor, ← scan_ok, chunks_length] at H
  have hw : w.den = (w.take k).den ++ (bits (r * 2 ^ j) M ++ (w.drop (k + r * 2 ^ j)).den) := by
    rw [den_split (a := w) (k := k) aux.1]
    congr 1
    rw [← hM, bits_mod (Nat.le_refl _)]
    simp only [W.den, W.drop]
    rw [aux.2, bits_add, ← Nat.shiftRight_add]
  refine Mg.mono (M := T.t - t + 12 * (((r - 1) * (2 ^ j * 2 ^ j) : Nat) : Int)) ?_ ?_
  · have c1 : wcf L s w R = cf ⟨L, s, w.take k, foldW (2 ^ j) r M 0, w.drop (k + r * 2 ^ j), R, t⟩
        (fls j (chunks j r M)) := by
      simp only [wcf, cf]; rw [fls_chunks, hw]
    have c2 : ∀ N : W, wcf T.L T.s (W.cat T.u (W.cat N T.v)) T.R = cf T N.den := by
      intro N; simp only [wcf, cf, den_cat]
    rw [c1, c2]; exact H
  · rw [← Nat.mul_assoc]; omega

/-! ## From blank tape -/

theorem go_ok (goal : Int) : ∀ (f : Nat) (L : List Bool) (s : Bool) (w : W) (R : List Bool) (t : Int),
    go goal f L s w R t = true → ∃ d, Mg (goal - t) (wcf L s w R) d
  | 0, _, _, _, _, _, h => by simp [go] at h
  | f + 1, L, s, w, R, t, h => by
    simp only [go] at h
    split at h
    · exact ⟨_, (To.refl _).mg.mono (by omega)⟩
    · split at h
      · exact absurd h (by simp)
      · next hb =>
        obtain ⟨d, hd⟩ := go_ok goal f _ _ _ _ _ h
        exact ⟨d, ((big_ok hb).trans hd).mono (by omega)⟩

theorem app_trim : ∀ w : List Bool, app (trim w) blank = app w blank
  | [] => rfl
  | a :: w => by
    have h := app_trim w
    cases e : trim w with
    | nil =>
      rw [e] at h
      cases a
      · simp only [trim, e, app, ← h]; exact cons_false_blank.symm
      · simp only [trim, e, app, ← h]
    | cons b v => rw [e] at h; cases a <;> simp only [trim, e, app, ← h]

/-- Does the plain simulator reach the start of the fast run after `n` steps? -/
def begins (n : Nat) (L : List Bool) (w : W) (R : List Bool) : Bool :=
  match TM.fsteps H174142.trans n (FCfg.blank .A) with
  | none => false
  | some c => c.st == .D && trim c.l == trim L && trim c.r == trim (lets (bits w.n w.x) ++ R)

theorem begins_ok {n : Nat} {L : List Bool} {w : W} {R : List Bool} (h : begins n L w R = true) :
    steps n init = some (wcf L true w R) := by
  unfold begins at h
  split at h
  · exact absurd h (by simp)
  · next c hc =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    refine (blank_reaches H174142.trans hc).trans (congrArg some ?_)
    simp only [FCfg.toCfg, wcf, h1]
    rw [← app_trim c.l, h2, app_trim, ← app_trim c.r, h3, app_trim, app_app']; rfl

/-- If the fast run counts `N` steps, the machine does not halt within the first `N` steps from blank tape. -/
theorem no_halt_of_go {n f N : Nat} {L : List Bool} {w : W} {R : List Bool} (h0 : begins n L w R = true)
    (h : go N f L true w R 0 = true) : ∃ c, steps N init = some c := by
  obtain ⟨d, a, b, e, ha, _, hn⟩ := go_ok _ _ _ _ _ _ _ h
  obtain ⟨k, rfl⟩ : ∃ k, a = N + k := ⟨a - N, by omega⟩
  obtain ⟨x, hx, _⟩ := steps_split (a := N) (b := n + k)
    (steps_congr H174142.trans (by omega) (steps_seq H174142.trans (begins_ok h0) ha))
  exact ⟨x, hx⟩

end Fold
end H174142
