import WallsA

/-!
# How long the first machine of a tied pair runs, from how long the second one does

`TM.Sync` shows that two tied machines halt together, without saying when.  Here the certificate is checked once more
with the lengths of its segments: when the second machine takes at most `K` steps for each step of the first one, a run of `K * a`
steps of the second gives a run of `a` steps of the first.
-/

namespace TwoStarts.TieRun

open TM TM.Sync

variable {Q R : Type} [DecidableEq Q] [DecidableEq R]
variable (δ : Q → Bool → Option (Bool × Dir × Q)) (η : R → Bool → Option (Bool × Dir × R))
variable (ML MR : CTL.Auto) (P : List (Q × R)) (K : Nat)

/-- The lengths in a leaf are as wanted. -/
def short : Cert → Bool
  | .sync n m => decide (m ≤ K * n)
  | .halt _ m => decide (m ≤ K)
  | _ => false

/-- `TM.Sync.chk` with the lengths checked at each leaf. -/
def chk : Nat → List Bool → List Bool → Nat → Nat → Q → R → Cert → Bool
  | 0, _, _, _, _, _, _, _ => false
  | fuel + 1, wl, wr, ql, qr, p, q, c =>
    match c with
    | .left cs =>
      cs.length == (ML.pops ql).length &&
        (cs.zip (ML.pops ql)).all (fun e => chk fuel (wl ++ [e.2.1]) wr e.2.2 qr p q e.1)
    | .right cs =>
      cs.length == (MR.pops qr).length &&
        (cs.zip (MR.pops qr)).all (fun e => chk fuel wl (wr ++ [e.2.1]) ql e.2.2 p q e.1)
    | c => short K c && leafOk δ η P wl wr p q c

/-- What a certificate gives: a segment with its lengths, or the second machine halts within `K` steps. -/
def Good (c : Cfg Q) (d : Cfg R) : Prop :=
  (∃ n m c' d', 0 < n ∧ m ≤ K * n ∧ steps δ n c = some c' ∧ steps η m d = some d' ∧ c'.l = d'.l ∧ c'.r = d'.r ∧
    (c'.st, d'.st) ∈ P) ∨ steps η K d = none

omit [DecidableEq R] in
theorem wrun_none : ∀ (n : Nat) {w : Win R}, wrun η n w = .halt → ∀ L T : Tape, steps η n (emb w L T) = none
  | 0, w, h, L, T => by simp [wrun] at h
  | n + 1, w, h, L, T => by
    cases hs : wstep η w with
    | ok w1 =>
      simp only [wrun, hs] at h
      rw [steps_succ_of_step η n (wstep_ok η hs L T)]
      exact wrun_none n h L T
    | halt => simp [steps, wstep_halt η hs L T]
    | out => simp [wrun, hs] at h

omit [DecidableEq R] in
theorem steps_none {m n : Nat} {c : Cfg R} (h : steps η m c = none) (hn : m ≤ n) : steps η n c = none := by
  obtain ⟨k, rfl⟩ : ∃ k, n = m + k := ⟨n - m, by omega⟩
  rw [steps_add, h]; rfl

theorem leaf_sound {wl wr : List Bool} {p : Q} {q : R} {c : Cert} (hs : short K c = true)
    (h : leafOk δ η P wl wr p q c = true) (L T : Tape) :
    Good δ η P K (emb ⟨wl, wr, p⟩ L T) (emb ⟨wl, wr, q⟩ L T) := by
  cases c with
  | sync n m =>
    simp only [leafOk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hn, _⟩, h⟩ := h
    split at h
    · rename_i a b hx hy
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨⟨hl, hr⟩, hP⟩ := h
      exact Or.inl ⟨n, m, emb a L T, emb b L T, hn, by simpa [short] using hs, wrun_ok δ n hx L T, wrun_ok η m hy L T,
        by simp [emb, hl], by simp [emb, hr], hP⟩
    · cases h
  | halt n m =>
    simp only [leafOk] at h
    split at h
    · rename_i hx hy
      exact Or.inr (steps_none η (wrun_none η m hy L T) (by simpa [short] using hs))
    · cases h
  | left cs => cases hs
  | right cs => cases hs

theorem chk_sound : ∀ (fuel : Nat) (wl wr : List Bool) (ql qr : Nat) (p : Q) (q : R) (c : Cert),
    chk δ η ML MR P K fuel wl wr ql qr p q c = true → ∀ L T : Tape, CTL.Lang ML ql L → CTL.Lang MR qr T →
    Good δ η P K (emb ⟨wl, wr, p⟩ L T) (emb ⟨wl, wr, q⟩ L T)
  | 0, _, _, _, _, _, _, _, h, _, _, _, _ => by simp [chk] at h
  | fuel + 1, wl, wr, ql, qr, p, q, c, h, L, T, hL, hR => by
    cases c with
    | sync n m => simp only [chk, Bool.and_eq_true] at h; exact leaf_sound δ η P K h.1 h.2 L T
    | halt n m => simp only [chk, Bool.and_eq_true] at h; exact leaf_sound δ η P K h.1 h.2 L T
    | left cs =>
      simp only [chk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
      obtain ⟨hlen, hall⟩ := h
      obtain ⟨e, he, hx, hL'⟩ := hL.pop
      obtain ⟨c', hc'⟩ := exists_zip cs (ML.pops ql) hlen e he
      have := chk_sound fuel (wl ++ [e.1]) wr e.2 qr p q c' (hall _ hc') (tail L) T hL' hR
      have eL : app (wl ++ [e.1]) (tail L) = app wl L := by rw [app_snoc, ← hx, CTL.cons_head_tail]
      simpa [emb, eL] using this
    | right cs =>
      simp only [chk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
      obtain ⟨hlen, hall⟩ := h
      obtain ⟨e, he, hx, hR'⟩ := hR.pop
      obtain ⟨c', hc'⟩ := exists_zip cs (MR.pops qr) hlen e he
      have := chk_sound fuel wl (wr ++ [e.1]) ql e.2 p q c' (hall _ hc') L (tail T) hL hR'
      have eR : app (wr ++ [e.1]) (tail T) = app wr T := by rw [app_snoc, ← hx, CTL.cons_head_tail]
      simpa [emb, eR] using this

/-- Each pair of `P` and abstract configuration of `S` has a certificate among `certs`. -/
def check (S : List (Q × Nat × Nat)) (certs : List Cert) (fuel : Nat) : Bool :=
  P.all (fun e => S.all (fun a => a.1 != e.1 ||
    certs.any (fun c => chk δ η ML MR P K fuel [] [] a.2.1 a.2.2 e.1 e.2 c)))

variable {δ η ML MR P K} {S : List (Q × Nat × Nat)} {certs : List Cert} {fuel : Nat} {q₀ : Q}

theorem runs (hS : CTL.closed δ ML MR S = true) (h₀ : CTL.starts ML MR S q₀ = true)
    (hc : check δ η ML MR P K S certs fuel = true) :
    ∀ (a N : Nat) {c : Cfg Q} {d : Cfg R}, Rel δ P q₀ c d → K * a ≤ N → (∃ e, steps η N d = some e) →
      ∃ e, steps δ a c = some e := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro N c d hrel hN hd
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · exact ⟨c, rfl⟩
    obtain ⟨e, he⟩ := hd
    obtain ⟨⟨k, hk⟩, hl, hr, hP⟩ := hrel
    have g : Good δ η P K c d := by
      obtain ⟨ql, qr, hm, hL, hR⟩ := CTL.reach δ hS h₀ hk
      simp only [check, List.all_eq_true] at hc
      have h1 := hc _ hP _ hm
      simp only [bne_self_eq_false, Bool.false_or, List.any_eq_true] at h1
      obtain ⟨t, _, ht⟩ := h1
      have := chk_sound δ η ML MR P K fuel [] [] ql qr _ _ t ht c.l c.r hL hR
      rcases d with ⟨dl, dr, ds⟩
      simp only at hl hr
      subst hl hr
      simpa [emb] using this
    rcases g with ⟨n, m, c', d', hn, hm, hc', hd', hl', hr', hP'⟩ | hz
    · rcases Nat.lt_or_ge n a with hlt | hge
      · have h2 : K * n + K * (a - n) = K * a := by rw [← Nat.mul_add]; congr 1; omega
        obtain ⟨f, hf⟩ := ih (a - n) (by omega) (N - m) (c := c') (d := d')
          ⟨⟨k + n, steps_seq δ hk hc'⟩, hl', hr', hP'⟩ (by omega)
          ⟨e, by have := steps_add η m (N - m) d; rw [show m + (N - m) = N by omega, he, hd'] at this; exact this.symm⟩
        exact ⟨f, by rw [show a = n + (a - n) by omega]; exact steps_seq δ hc' hf⟩
      · obtain ⟨j, rfl⟩ : ∃ j, n = a + j := ⟨n - a, by omega⟩
        exact steps_le δ hc'
    · have : K ≤ N := Nat.le_trans (Nat.le_mul_of_pos_right K ha) hN
      rw [steps_none η hz this] at he; cases he

end TwoStarts.TieRun
