import Groups

/-! # Rows whose close groups have at most two pieces never halt

`Groups.lean` has a table of all forms that one or two pieces can take, and checks every single run of the head on them.
Here the runs are put together.

* `run_leads`, `enter`, `back`: one run, for all lengths and any tape outside.
* `returns`: the head goes to and fro between a form and the row behind it, and in the end leaves on the left.  Every
  form has a rank, which gets smaller each time, so this comes to an end.
* `form_free`: one form in front of a row answers `t` trips when the row answers `8 t`.  The phases may be anything.
* `groups_free`: the same for any number of groups.
* `one_is`, `two_is`: which groups are in the table.  Two units may have any lengths, and any gap from 10 free cells on
  between them, so they may drift together, run into each other and come apart again.

Only the room between one group and the next has to be large. -/
set_option maxRecDepth 4000
namespace H138104
open TM

/-! ## Lists of lengths -/

theorem reps_append {l m : List Len} {ns : List Nat} (h : Reps (l ++ m) ns) :
    ∃ a b, ns = a ++ b ∧ Reps l a ∧ Reps m b := by
  induction l generalizing ns with
  | nil => exact ⟨[], ns, rfl, .nil, h⟩
  | cons x l ih =>
    cases h with
    | cons r h =>
      obtain ⟨a, b, e, h1, h2⟩ := ih h
      exact ⟨_ :: a, b, by rw [e]; rfl, .cons r h1, h2⟩

theorem reps_join {l m : List Len} {a b : List Nat} (h : Reps l a) (g : Reps m b) : Reps (l ++ m) (a ++ b) := by
  induction h with
  | nil => exact g
  | cons r _ ih => exact .cons r ih

theorem reps_one {a : Len} {ns : List Nat} (h : Reps [a] ns) : ∃ n, ns = [n] ∧ Rep a n := by
  cases h with | cons r h => cases h; exact ⟨_, rfl, r⟩

theorem cutLast_none {l : List Len} (h : cutLast l = none) : l = [] := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => simp [cutLast] at h
    | cons b l =>
      simp only [cutLast] at h
      split at h
      · cases h
      · rename_i e; cases ih e

theorem cutLast_some {l : List Len} : ∀ {m : List Len} {z : Len}, cutLast l = some (m, z) → l = m ++ [z] := by
  induction l with
  | nil => intro m z h; cases h
  | cons a l ih =>
    intro m z h
    cases l with
    | nil => cases h; rfl
    | cons b l =>
      simp only [cutLast] at h
      split at h
      · rename_i m' z' e; cases h; rw [ih e]; rfl
      · cases h

theorem cont_cons (b : Bool) (n : Nat) {l : List Nat} (h : l ≠ []) : cont b (n :: l) = cont (beyond b n) l := by
  cases l with
  | nil => exact absurd rfl h
  | cons m l => rfl

theorem reps_cont {l : List Len} {ns : List Nat} (h : Reps l ns) : ∀ b, cont b ns = cont b (l.map Prod.fst) := by
  induction h with
  | nil => intro b; rfl
  | @cons a n l ns r h ih =>
    intro b
    cases h with
    | nil => show (b ^^ odd n) = (b ^^ odd a.1); rw [rep_odd r]
    | @cons a2 n2 l ns r2 h2 =>
      show cont (beyond b n) (n2 :: ns) = cont (beyond b a.1) (a2.1 :: l.map Prod.fst)
      have : beyond b n = beyond b a.1 := by simp only [beyond, rep_odd r]
      rw [this]; exact ih _

/-- More cells behind the last stretch. -/
theorem seg_more (T : Tape) (y : Nat) : ∀ (ms : List Nat) (b : Bool) (k : Nat),
    seg b (ms ++ [k]) (alt (cont b (ms ++ [k])) y T) = seg b (ms ++ [k + y]) T := by
  intro ms
  induction ms with
  | nil => intro b k; show alt b k (alt (b ^^ odd k) y T) = alt b (k + y) T; rw [alt_add]
  | cons m ms ih =>
    intro b k
    show alt b m (seg (beyond b m) (ms ++ [k]) (alt (cont b (m :: (ms ++ [k]))) y T)) = alt b m _
    rw [cont_cons _ _ (by simp), ih]; rfl

theorem cont_more (y : Nat) : ∀ (ms : List Nat) (b : Bool) (k : Nat),
    cont b (ms ++ [k + y]) = (cont b (ms ++ [k]) ^^ odd y) := by
  intro ms
  induction ms with
  | nil => intro b k; show (b ^^ odd (k + y)) = ((b ^^ odd k) ^^ odd y); rw [odd_add]; cases b <;> cases odd k <;> cases odd y <;> rfl
  | cons m ms ih =>
    intro b k
    show cont b (m :: (ms ++ [k + y])) = (cont b (m :: (ms ++ [k])) ^^ odd y)
    rw [cont_cons _ _ (by simp), cont_cons _ _ (by simp), ih]

/-! ## What one run gives, in words -/

/-- A form of the table with the lengths `ns`; `g` is the bit next to it after the head has crossed the cells there. -/
def Is (right g : Bool) (r : Nat) (ns : List Nat) : Prop :=
  ∃ ds, forms.find (enc right g ds) = r ∧ fits ds = true ∧ 1 ≤ r ∧ Reps (ds.map dg) ns

/-- The tape on the side of the head after a run: a free stretch of `n` cells beginning with `b`, then a form, then a
free stretch of `k` cells; or one free stretch only. -/
def Shape (right : Bool) (r : Nat) (b : Bool) (ns : List Nat) : Prop :=
  (∃ n, ns = [n] ∧ 7 ≤ n) ∨
  ∃ n ms k r', ns = n :: (ms ++ [k]) ∧ 7 ≤ n ∧ 7 ≤ k ∧ Is right (!beyond b n) r' ms ∧ (right = true → r' < r)

theorem endOk_sound {right : Bool} {r : Nat} {ok : Bool → List Nat → Bool} {x : Side} {ns : List Nat}
    (hk : ∀ g ds, fits ds = true → ok g ds = true → 1 ≤ forms.find (enc right g ds) ∧
      (right = true → forms.find (enc right g ds) < r))
    (h : endOk ok x = true) (rp : Reps x.2 ns) : Shape right r x.1 ns := by
  obtain ⟨b, l⟩ := x
  cases rp with
  | nil => simp [endOk] at h
  | @cons a n l ns ra rl =>
    simp only [endOk, Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨h7, h⟩ := h
    have hn : 7 ≤ n := by obtain ⟨_, K, e, _⟩ := ra; omega
    split at h
    · rename_i e
      cases cutLast_none e
      cases rl
      exact .inl ⟨n, rfl, hn⟩
    · rename_i m z e
      cases cutLast_some e
      simp only [Bool.and_eq_true, Nat.ble_eq] at h
      obtain ⟨hz, h⟩ := h
      obtain ⟨ms, zs, rfl, r1, r2⟩ := reps_append rl
      obtain ⟨k, rfl, rk⟩ := reps_one r2
      obtain ⟨ds, hf, hr⟩ := allB_sound r1 h
      simp only [Bool.and_eq_true] at hf
      have hkk := hk _ ds hf.1 hf.2
      have ebn : beyond b n = beyond b a.1 := by simp only [beyond, rep_odd ra]
      simp only [← ebn] at hkk
      refine .inr ⟨n, ms, k, _, rfl, hn, ?_, ⟨ds, rfl, hf.1, hkk.1, hr⟩, hkk.2⟩
      obtain ⟨_, K, e, _⟩ := rk; omega

theorem rep_win : Rep win 12 := ⟨by decide, 0, rfl, fun _ => rfl⟩

/-- The end of a run that is in order: where the head is, and the tape on its side. -/
theorem runOk_sound {r : Nat} {z : Pos} (h : runOk forms r z = true) {ls rs : List Nat}
    (hl : Reps z.L.2 ls) (hr : Reps z.R.2 rs) (hd : z.done = false) :
    (∃ j ns, bit j = cont z.R.1 rs ∧ cont (cont z.R.1 rs) ns = cont z.L.1 ls ∧ Shape true r (cont z.R.1 rs) ns ∧
      ∃ n, 0 < n ∧ ∀ X Y, steps n (z.at ls rs X Y) = some ⟨seg (cont z.R.1 rs) ns X, Y, st j⟩) ∨
    (∃ ns, cont (cont z.L.1 ls) ns = cont z.R.1 rs ∧ Shape false 0 (cont z.L.1 ls) ns ∧
      ∃ n, 0 < n ∧ ∀ X Y, steps n (z.at ls rs X Y) = some (lcfg X (seg (cont z.L.1 ls) ns Y) (lst (cont z.L.1 ls)))) := by
  unfold runOk at h
  split at h
  · cases h
  rename_i z' he
  obtain ⟨n, ls', rs', hn, hd', hl', hr', e⟩ := exec_sound _ he hl hr
  have cl : contL z.L = cont z.L.1 ls := (reps_cont hl _).symm
  have cr : contL z.R = cont z.R.1 rs := (reps_cont hr _).symm
  simp only [cl, cr] at h
  obtain ⟨right, s, L, R⟩ := z'
  cases right with
  | true =>
    simp only [ite_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 h1
    obtain ⟨hs, hb⟩ := phase_spec hp
    have hR : R.2 = [] := by simpa [Pos.done] using hd'
    simp only at hR hr' hl' hs
    rw [hR] at hr'; cases hr'
    refine .inl ⟨p, ls', hb.symm, ?_, ?_, n, hn hd, fun X Y => ?_⟩
    · rw [← h3, ← h2]; exact reps_cont hl' _
    · rw [← h2]
      refine endOk_sound ?_ h4 hl'
      intro g ds _ hk
      simp only [Bool.and_eq_true, Nat.blt_eq] at hk
      exact ⟨hk.1, fun _ => hk.2⟩
    · rw [e X Y, ← h2, hs]; rfl
  | false =>
    simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    have hL : L.2 = [] := by simpa [Pos.done] using hd'
    simp only at hL hr' hl' h1
    rw [hL] at hl'; cases hl'
    refine .inr ⟨rs', ?_, ?_, n, hn hd, fun X Y => ?_⟩
    · rw [← h3, ← h2]; exact reps_cont hr' _
    · rw [← h2]
      refine endOk_sound ?_ h4 hr'
      intro g ds hf hk
      simp only [Nat.blt_eq] at hk
      exact ⟨hk, fun h => by cases h⟩
    · rw [e X Y, ← h2, h1, ← h2]; rfl

/-! ## One run, with any number of free cells on both sides -/

/-- What a run can lead to.  `st0 x L X`: the tape before it, with `x` more free cells on the left.  `cl`: the cell that
goes on alternating on the left when `x = 0`; `g2` the same on the right, in front of `X`; `y` more free cells there. -/
def Leads (r : Nat) (cl g2 : Bool) (y : Nat) (st0 : Nat → Tape → Tape → Config) : Prop :=
  (∃ j g' r' ms n k, bit j = g2 ∧ Is true g' r' ms ∧ r' < r ∧ 7 ≤ n ∧ 7 ≤ k ∧ (g' ^^ odd (n + y)) = g2 ∧
    cont (!g') (ms ++ [k]) = cl ∧ ∀ x L X, ∃ N, 0 < N ∧
      steps N (st0 x L X) = some ⟨alt g2 (n + y) (seg (!g') (ms ++ [k + x]) L), X, st j⟩) ∨
  (∃ j n, bit j = g2 ∧ 7 ≤ n ∧ (g2 ^^ odd (n + y)) = cl ∧ ∀ x L X, ∃ N, 0 < N ∧
      steps N (st0 x L X) = some ⟨alt g2 (n + y + x) L, X, st j⟩) ∨
  (∃ g' r' ms n k, Is false g' r' ms ∧ 7 ≤ n ∧ 7 ≤ k ∧ (g' ^^ odd n) = cl ∧ cont (!g') (ms ++ [k + y]) = g2 ∧
    ∀ x L X, ∃ N, 0 < N ∧ steps N (st0 x L X) =
      some (lcfg L (pre g' (n + x) (seg (!g') (ms ++ [k + y]) X)) (lst (g' ^^ odd (n + x))))) ∨
  (∃ n, 7 ≤ n ∧ (g2 ^^ odd (n + y)) = cl ∧ ∀ x L X, ∃ N, 0 < N ∧ steps N (st0 x L X) =
      some (lcfg L (pre g2 (n + y + x) X) (lst (g2 ^^ odd (n + y + x)))))

theorem xor_a : ∀ a b : Bool, ((a ^^ b) ^^ b) = a := by decide
theorem bit_plus (j n : Nat) : bit (j + n) = (bit j ^^ odd n) := bit_add j n

theorem run_leads {r : Nat} {z : Pos} (h : runOk forms r z = true) {la ra : List Nat} (hd : z.done = false)
    (hl : Reps z.L.2 (la ++ [12])) (hr : Reps z.R.2 (ra ++ [12])) (y : Nat) :
    Leads r (cont z.L.1 (la ++ [12])) (cont z.R.1 (ra ++ [12]) ^^ odd y) y
      (fun x L X => z.at (la ++ [12 + x]) (ra ++ [12 + y]) L X) := by
  have ext : ∀ x L X, z.at (la ++ [12 + x]) (ra ++ [12 + y]) L X =
      z.at (la ++ [12]) (ra ++ [12]) (alt (cont z.L.1 (la ++ [12])) x L) (alt (cont z.R.1 (ra ++ [12])) y X) := by
    intro x L X; simp only [Pos.at, seg_more]
  have key := runOk_sound h hl hr hd
  generalize cont z.L.1 (la ++ [12]) = cl at *
  generalize cont z.R.1 (ra ++ [12]) = cr at *
  rcases key with ⟨j, ns, hj, hc, sh, N, hN, e⟩ | ⟨ns, hc, sh, N, hN, e⟩
  · have far : ∀ (n : Nat) (tl : List Nat) (x : Nat) (L X : Tape), steps y ⟨seg cr (n :: tl) (alt cl x L), alt cr y X, st j⟩ =
        some ⟨alt (cr ^^ odd y) (n + y) (seg (beyond cr n) tl (alt cl x L)), X, st (j + y)⟩ := by
      intro n tl x L X
      rw [← hj, travel_right]
      show some (⟨alt (bit (j + y)) y (alt (bit j) n _), X, _⟩ : Config) = _
      rw [alt_join _ _ _ _ (by rw [bit_plus, xor_a]), bit_plus, Nat.add_comm y n]
    rcases sh with ⟨n, rfl, hn⟩ | ⟨n, ms, k, r', rfl, hn, hk, is, hrr⟩
    · refine .inr (.inl ⟨j + y, n, by rw [bit_plus, hj], hn, ?_, fun x L X => ⟨N + y, by omega, ?_⟩⟩)
      · rw [← hc]; show _ = (cr ^^ odd n); rw [odd_add]; cases cr <;> cases odd n <;> cases odd y <;> rfl
      · show steps _ (z.at _ _ L X) = _
        rw [ext]; refine steps_seq trans (e _ _) ((far n [] x L X).trans ?_)
        show some (⟨alt _ (n + y) (alt cl x L), _, _⟩ : Config) = _
        rw [alt_join _ _ _ _ (by rw [← hc]; show (cr ^^ odd n) = _; rw [odd_add]; cases cr <;> cases odd n <;> cases odd y <;> rfl)]
    · refine .inl ⟨j + y, !beyond cr n, r', ms, n, k, by rw [bit_plus, hj], is, hrr rfl, hn, hk, ?_, ?_, fun x L X => ⟨N + y, by omega, ?_⟩⟩
      · simp only [beyond, odd_add]; cases cr <;> cases odd n <;> cases odd y <;> rfl
      · rw [Bool.not_not, ← hc, cont_cons _ _ (by simp)]
      · show steps _ (z.at _ _ L X) = _
        rw [ext]; refine steps_seq trans (e _ _) ((far n _ x L X).trans ?_)
        rw [Bool.not_not, ← hc, cont_cons _ _ (by simp), seg_more]
  · have far : ∀ (n : Nat) (tl : List Nat) (x : Nat) (L X : Tape),
        steps x (lcfg (alt cl x L) (seg cl (n :: tl) (alt cr y X)) (lst cl)) =
          some (lcfg L (alt (cl ^^ odd x) (n + x) (seg (beyond cl n) tl (alt cr y X))) (lst (cl ^^ odd x))) := by
      intro n tl x L X
      rw [travel_left]
      show some (lcfg L (alt _ x (alt cl n _)) _) = _
      rw [alt_join _ _ _ _ (by rw [xor_a]), Nat.add_comm x n]
    rcases sh with ⟨n, rfl, hn⟩ | ⟨n, ms, k, r', rfl, hn, hk, is, hrr⟩
    · have hc' : (cl ^^ odd n) = cr := hc
      refine .inr (.inr (.inr ⟨n, hn, ?_, fun x L X => ⟨N + x, by omega, ?_⟩⟩))
      · rw [← hc', odd_add]; cases cl <;> cases odd n <;> cases odd y <;> rfl
      · show steps _ (z.at _ _ L X) = _
        rw [ext]; refine steps_seq trans (e _ _) ((far n [] x L X).trans ?_)
        have eb : (cr ^^ odd y ^^ odd (n + y + x)) = (cl ^^ odd x) := by
          rw [← hc', odd_add, odd_add]; cases cl <;> cases odd n <;> cases odd y <;> cases odd x <;> rfl
        unfold pre
        rw [eb, show n + y + x = n + x + y by omega]
        show some (lcfg L (alt _ (n + x) (alt cr y X)) _) = _
        rw [alt_join _ _ _ _ (by rw [← hc', odd_add]; cases cl <;> cases odd n <;> cases odd x <;> rfl)]
    · refine .inr (.inr (.inl ⟨!beyond cl n, r', ms, n, k, is, hn, hk, ?_, ?_, fun x L X => ⟨N + x, by omega, ?_⟩⟩))
      · simp only [beyond]; cases cl <;> cases odd n <;> rfl
      · rw [Bool.not_not, cont_more, ← cont_cons cl n (by simp), hc]
      · show steps _ (z.at _ _ L X) = _
        rw [ext]; refine steps_seq trans (e _ _) ((far n _ x L X).trans ?_)
        have eb : ((!beyond cl n) ^^ odd (n + x)) = (cl ^^ odd x) := by
          simp only [beyond, odd_add]; cases cl <;> cases odd n <;> cases odd x <;> rfl
        unfold pre
        rw [eb, Bool.not_not, ← hc, cont_cons _ _ (by simp), seg_more]

/-! ## The two ways into a form -/

theorem reps_win {ds ns : List Nat} (h : Reps (ds.map dg) ns) : Reps (ds.map dg ++ [win]) (ns ++ [12]) :=
  reps_join h (.cons rep_win .nil)

theorem is_ok {right g : Bool} {r : Nat} {ns : List Nat} (h : Is right g r ns) :
    ∃ ds, Reps (ds.map dg) ns ∧ formOk forms (enc right g ds) r = true ∧ dec 15 (enc right g ds) = (right, g, ds) := by
  obtain ⟨ds, e, f, h1, hr⟩ := h
  have := Tab.all_find all_forms (k := enc right g ds) (by omega)
  rw [e] at this
  simp only [fits, Bool.and_eq_true, Nat.ble_eq] at f
  exact ⟨ds, hr, this, dec_enc _ _ _ _ (by omega) f.2⟩

/-- The head comes from the left in phase `q`. -/
theorem enter {g : Bool} {r : Nat} {ns : List Nat} (h : Is false g r ns) {q : Nat} (hq : bit q = g) (y : Nat) :
    Leads 8 g (cont (!g) (ns ++ [12 + y])) y
      (fun x L X => ⟨alt g (12 + x) L, seg (!g) (ns ++ [12 + y]) X, st q⟩) := by
  obtain ⟨ds, hr, ok, hd⟩ := is_ok h
  have h4 : ∃ p, st q = st p ∧ runOk forms 8 (fromL p g ds) = true := by
    have o : odd (q % 4) = odd q := by simp only [odd]; rw [show q % 4 % 2 = q % 2 by omega]
    have hq' : bit (q % 4) = g := by rw [← hq]; simp only [bit, o]
    refine ⟨q % 4, (st_mod q).symm, ?_⟩
    unfold formOk at ok
    rw [hd] at ok
    rcases (show q % 4 = 0 ∨ q % 4 = 1 ∨ q % 4 = 2 ∨ q % 4 = 3 by omega) with e | e | e | e <;> rw [e] at hq' ⊢ <;>
      cases hq'
    · exact (Bool.and_eq_true_iff.1 (show (runOk forms 8 (fromL 0 true ds) && runOk forms 8 (fromL 2 true ds)) = true from ok)).1
    · exact (Bool.and_eq_true_iff.1 (show (runOk forms 8 (fromL 1 false ds) && runOk forms 8 (fromL 3 false ds)) = true from ok)).1
    · exact (Bool.and_eq_true_iff.1 (show (runOk forms 8 (fromL 0 true ds) && runOk forms 8 (fromL 2 true ds)) = true from ok)).2
    · exact (Bool.and_eq_true_iff.1 (show (runOk forms 8 (fromL 1 false ds) && runOk forms 8 (fromL 3 false ds)) = true from ok)).2
  obtain ⟨p, ep, rk⟩ := h4
  have l := run_leads (z := fromL p g ds) rk (la := []) (ra := ns) (by simp [fromL, Pos.done]) (.cons rep_win .nil) (reps_win hr) y
  rw [ep, cont_more]
  have e0 : cont (fromL p g ds).L.1 ([] ++ [12]) = g := by show (g ^^ odd 12) = g; cases g <;> rfl
  rw [e0] at l
  exact l

/-- The head comes back from the right. -/
theorem back {g : Bool} {r : Nat} {ns : List Nat} (h : Is true g r ns) (y : Nat) :
    r < 8 ∧ Leads r (cont (!g) (ns ++ [12])) (g ^^ odd (12 + y)) y
      (fun x L X => lcfg (seg (!g) (ns ++ [12 + x]) L) (alt g (12 + y) X) (lst g)) := by
  obtain ⟨ds, hr, ok, hd⟩ := is_ok h
  unfold formOk at ok
  rw [hd] at ok
  simp only [Bool.and_eq_true, Nat.blt_eq] at ok
  refine ⟨ok.1, ?_⟩
  have l := run_leads (z := fromR g ds) ok.2 (la := ns) (ra := []) (by simp [fromR, Pos.done]) (reps_win hr) (.cons rep_win .nil) y
  have e0 : (cont (fromR g ds).R.1 ([] ++ [12]) ^^ odd y) = (g ^^ odd (12 + y)) := by
    show ((g ^^ odd 12) ^^ odd y) = _; rw [odd_add]; cases g <;> cases odd y <;> rfl
  rw [e0] at l
  exact l

/-! ## Rows -/

/-- The row `X` answers the next `t` trips of the head, in whatever phase each of them comes.  `g` is the cell that goes
on alternating in front of `X`.  A trip moves the row at most 45 cells to the left, and needs 60 free cells. -/
def Free : Nat → Bool → Tape → Prop
  | 0, _, _ => True
  | t + 1, g, X => ∀ q, bit q = g → ∃ e g' X', 15 ≤ e ∧ (g' ^^ odd e) = g ∧
      (∀ x L, ∃ n, 0 < n ∧ steps n ⟨alt g (60 + x) L, X, st q⟩ =
        some (lcfg L (pre g' (e + x) X') (lst (g' ^^ odd (e + x))))) ∧ Free t g' X'

theorem free_le {s t : Nat} (h : s ≤ t) {g : Bool} {X : Tape} (f : Free t g X) : Free s g X := by
  induction s generalizing t g X with
  | zero => trivial
  | succ s ih =>
    cases t with
    | zero => omega
    | succ t =>
      intro q hq
      obtain ⟨e, g', X', h1, h2, h3, h4⟩ := f q hq
      exact ⟨e, g', X', h1, h2, h3, ih (by omega) h4⟩

/-- What a trip leaves: a form of the table in front of a row, with at least `y` cells between them; or the form is
gone and only the row is left. -/
def Left (T y : Nat) (g : Bool) (X : Tape) : Prop :=
  Free T g X ∨ ∃ r ms z X', Is false g r ms ∧ y ≤ z ∧ Free T (cont (!g) (ms ++ [z])) X' ∧ X = seg (!g) (ms ++ [z]) X'

theorem left_le {T T' y y' : Nat} (h1 : T' ≤ T) (h2 : y' ≤ y) {g : Bool} {X : Tape} (h : Left T y g X) : Left T' y' g X := by
  rcases h with h | ⟨r, ms, z, X', a, b, c, d⟩
  · exact .inl (free_le h1 h)
  · exact .inr ⟨r, ms, z, X', a, by omega, free_le h1 c, d⟩

/-- **The head comes back to a form from the right**, goes to and fro between it and the row behind, and in the end
leaves on the left. -/
theorem returns (r : Nat) : ∀ (g : Bool) (ms : List Nat) (T y Y i : Nat) (X : Tape), Is true g r ms →
    Free (T + r) (g ^^ odd Y) X → y + 50 * r + 65 ≤ Y → 12 + 5 * r ≤ i →
    ∃ e g' X', i ≤ e + 5 * (r + 1) ∧ (g' ^^ odd e) = cont (!g) (ms ++ [i]) ∧ Left T y g' X' ∧
      ∀ x L, ∃ n, steps n (lcfg (seg (!g) (ms ++ [i + x]) L) (alt g Y X) (lst g)) =
        some (lcfg L (pre g' (e + x) X') (lst (g' ^^ odd (e + x)))) := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro g ms T y Y i X is f hY hi
    have r1 : 1 ≤ r := by obtain ⟨_, _, _, h, _⟩ := is; exact h
    obtain ⟨y1, rfl⟩ : ∃ y1, Y = 12 + y1 := ⟨Y - 12, by omega⟩
    obtain ⟨i1, rfl⟩ : ∃ i1, i = 12 + i1 := ⟨i - 12, by omega⟩
    obtain ⟨_, l⟩ := back is y1
    have ci : cont (!g) (ms ++ [12 + i1]) = (cont (!g) (ms ++ [12]) ^^ odd i1) := cont_more _ _ _ _
    rw [ci]
    generalize cont (!g) (ms ++ [12]) = cl at *
    generalize (g ^^ odd (12 + y1)) = g2 at *
    rcases l with ⟨j, g', r', ms', n, k, hj, is', hr, hn, hk, hg, hc, e⟩ | ⟨j, n, hj, hn, hc, e⟩ |
      ⟨g', r', ms', n, k, is', hn, hk, hg, hc, e⟩ | ⟨n, hn, hc, e⟩
    · -- right again: a trip into the row, then the same with a smaller rank
      obtain ⟨t, ht⟩ : ∃ t, T + r = t + 1 := ⟨T + r - 1, by omega⟩
      rw [ht] at f
      obtain ⟨e1, g3, X1, h15, p1, tr, f1⟩ := f j hj
      have f1' : Free (T + r') (g' ^^ odd (e1 + (n + y1 - 60))) X1 := by
        have : (g' ^^ odd (e1 + (n + y1 - 60))) = g3 := by
          have o : odd (n + y1) = odd (n + y1 - 60) := by
            simp only [odd]; rw [show (n + y1) % 2 = (n + y1 - 60) % 2 by omega]
          rw [o] at hg
          rw [← hg] at p1
          rw [odd_add]; revert p1; cases g' <;> cases g3 <;> cases odd e1 <;> cases odd (n + y1 - 60) <;> simp
        rw [this]; exact free_le (by omega) f1
      have big : g3 = (g' ^^ odd (e1 + (n + y1 - 60))) := by
        have o : odd (n + y1) = odd (n + y1 - 60) := by
          simp only [odd]; rw [show (n + y1) % 2 = (n + y1 - 60) % 2 by omega]
        rw [o] at hg
        rw [← hg] at p1
        rw [odd_add]; revert p1; cases g' <;> cases g3 <;> cases odd e1 <;> cases odd (n + y1 - 60) <;> simp
      obtain ⟨e2, g4, X2, h2, p2, l2, s2⟩ := ih r' hr g' ms' T y _ (k + i1) X1 is' f1' (by omega) (by omega)
      refine ⟨e2, g4, X2, by omega, ?_, l2, fun x L => ?_⟩
      · rw [p2, cont_more, hc]
      · obtain ⟨n1, _, a1⟩ := e (i1 + x) L X
        obtain ⟨n2, _, a2⟩ := tr (n + y1 - 60) (seg (!g') (ms' ++ [k + (i1 + x)]) L)
        obtain ⟨n3, a3⟩ := s2 x L
        rw [show 60 + (n + y1 - 60) = n + y1 by omega] at a2
        have eb : (g3 ^^ odd (e1 + (n + y1 - 60))) = g' := by rw [big, xor_a]
        unfold pre at a2
        rw [eb] at a2
        refine ⟨n1 + (n2 + n3), ?_⟩
        rw [show 12 + i1 + x = 12 + (i1 + x) by omega]
        refine steps_seq trans a1 (steps_seq trans a2 ?_)
        rw [show k + (i1 + x) = k + i1 + x by omega]
        exact a3
    · -- the form is gone; one trip into the row, straight through
      obtain ⟨t, ht⟩ : ∃ t, T + r = t + 1 := ⟨T + r - 1, by omega⟩
      rw [ht] at f
      obtain ⟨e1, g3, X1, h15, p1, tr, f1⟩ := f j hj
      refine ⟨e1 + (n + y1 + i1 - 60), g3, X1, by omega, ?_, .inl (free_le (by omega) f1), fun x L => ?_⟩
      · rw [← hc, ← p1]
        have o : odd (n + y1) = odd (n + y1 + i1 - 60 + i1) := by
          simp only [odd]; rw [show (n + y1) % 2 = (n + y1 + i1 - 60 + i1) % 2 by omega]
        rw [o, odd_add, odd_add]
        cases g3 <;> cases odd e1 <;> cases odd (n + y1 + i1 - 60) <;> cases odd i1 <;> rfl
      · obtain ⟨n1, _, a1⟩ := e (i1 + x) L X
        obtain ⟨n2, _, a2⟩ := tr (n + y1 + i1 - 60 + x) L
        rw [show 60 + (n + y1 + i1 - 60 + x) = n + y1 + (i1 + x) by omega,
          show e1 + (n + y1 + i1 - 60 + x) = e1 + (n + y1 + i1 - 60) + x by omega] at a2
        refine ⟨n1 + n2, ?_⟩
        rw [show 12 + i1 + x = 12 + (i1 + x) by omega]
        exact steps_seq trans a1 a2
    · refine ⟨n + i1, g', _, by omega, ?_, .inr ⟨r', ms', k + y1, X, is', by omega, ?_, rfl⟩, fun x L => ?_⟩
      · rw [← hg, odd_add]; cases g' <;> cases odd n <;> cases odd i1 <;> rfl
      · rw [hc]; exact free_le (by omega) f
      · obtain ⟨n1, _, a1⟩ := e (i1 + x) L X
        refine ⟨n1, ?_⟩
        rw [show 12 + i1 + x = 12 + (i1 + x) by omega, show n + i1 + x = n + (i1 + x) by omega]
        exact a1
    · refine ⟨n + y1 + i1, g2, X, by omega, ?_, .inl (free_le (by omega) f), fun x L => ?_⟩
      · rw [← hc, odd_add (n + y1)]; cases g2 <;> cases odd (n + y1) <;> cases odd i1 <;> rfl
      · obtain ⟨n1, _, a1⟩ := e (i1 + x) L X
        refine ⟨n1, ?_⟩
        rw [show 12 + i1 + x = 12 + (i1 + x) by omega, show n + y1 + i1 + x = n + y1 + (i1 + x) by omega]
        exact a1

/-- **One form of the table in front of a row**: it answers `t` trips, in any phases, when the row answers `8 t`. -/
theorem form_free (t : Nat) : ∀ (g : Bool) (r : Nat) (ns : List Nat) (y : Nat) (X : Tape), Is false g r ns →
    Free (8 * t) (cont (!g) (ns ++ [y])) X → 500 * (t + 1) ≤ y → Free t g (seg (!g) (ns ++ [y]) X) := by
  induction t with
  | zero => intros; trivial
  | succ t ih =>
    have fin : ∀ g' X', Left (8 * t) (500 * (t + 1)) g' X' → Free t g' X' := by
      intro g' X' h
      rcases h with h | ⟨r, ms, z, X'', a, b, c, rfl⟩
      · exact free_le (by omega) h
      · exact ih g' r ms z X'' a c b
    intro g r ns y X is f hy q hq
    obtain ⟨y1, rfl⟩ : ∃ y1, y = 12 + y1 := ⟨y - 12, by omega⟩
    have l := enter is hq y1
    generalize cont (!g) (ns ++ [12 + y1]) = g2 at *
    rcases l with ⟨j, g', r', ms', n, k, hj, is', hr, hn, hk, hg, hc, e⟩ | ⟨j, n, hj, hn, hc, e⟩ |
      ⟨g', r', ms', n, k, is', hn, hk, hg, hc, e⟩ | ⟨n, hn, hc, e⟩
    · rw [show 8 * (t + 1) = 8 * t + 7 + 1 by omega] at f
      obtain ⟨e1, g3, X1, h15, p1, tr, f1⟩ := f j hj
      have big : g3 = (g' ^^ odd (e1 + (n + y1 - 60))) := by
        have o : odd (n + y1) = odd (n + y1 - 60) := by
          simp only [odd]; rw [show (n + y1) % 2 = (n + y1 - 60) % 2 by omega]
        rw [o] at hg
        rw [← hg] at p1
        rw [odd_add]; revert p1; cases g' <;> cases g3 <;> cases odd e1 <;> cases odd (n + y1 - 60) <;> simp
      rw [big] at f1
      obtain ⟨e2, g4, X2, h2, p2, l2, s2⟩ := returns r' g' ms' (8 * t) (500 * (t + 1)) _ (k + 48) X1 is'
        (free_le (by omega) f1) (by omega) (by omega)
      refine ⟨e2, g4, X2, by omega, ?_, fun x L => ?_, fin _ _ l2⟩
      · rw [p2, cont_more, hc]; show (g ^^ false) = g; cases g <;> rfl
      · obtain ⟨n1, h1, a1⟩ := e (48 + x) L X
        obtain ⟨n2, _, a2⟩ := tr (n + y1 - 60) (seg (!g') (ms' ++ [k + (48 + x)]) L)
        obtain ⟨n3, a3⟩ := s2 x L
        rw [show 60 + (n + y1 - 60) = n + y1 by omega] at a2
        have eb : (g3 ^^ odd (e1 + (n + y1 - 60))) = g' := by rw [big, xor_a]
        unfold pre at a2
        rw [eb] at a2
        refine ⟨n1 + (n2 + n3), by omega, ?_⟩
        rw [show 60 + x = 12 + (48 + x) by omega]
        refine steps_seq trans a1 (steps_seq trans a2 ?_)
        rw [show k + (48 + x) = k + 48 + x by omega]
        exact a3
    · rw [show 8 * (t + 1) = 8 * t + 7 + 1 by omega] at f
      obtain ⟨e1, g3, X1, h15, p1, tr, f1⟩ := f j hj
      refine ⟨e1 + (n + y1 - 12), g3, X1, by omega, ?_, fun x L => ?_, free_le (by omega) f1⟩
      · rw [← hc, ← p1]
        have o : odd (n + y1) = odd (n + y1 - 12) := by
          simp only [odd]; rw [show (n + y1) % 2 = (n + y1 - 12) % 2 by omega]
        rw [o, odd_add]
        cases g3 <;> cases odd e1 <;> cases odd (n + y1 - 12) <;> rfl
      · obtain ⟨n1, h1, a1⟩ := e (48 + x) L X
        obtain ⟨n2, _, a2⟩ := tr (n + y1 - 12 + x) L
        rw [show 60 + (n + y1 - 12 + x) = n + y1 + (48 + x) by omega,
          show e1 + (n + y1 - 12 + x) = e1 + (n + y1 - 12) + x by omega] at a2
        refine ⟨n1 + n2, by omega, ?_⟩
        rw [show 60 + x = 12 + (48 + x) by omega]
        exact steps_seq trans a1 a2
    · refine ⟨n + 48, g', _, by omega, ?_, fun x L => ?_,
        fin _ _ (.inr ⟨r', ms', k + y1, X, is', by omega, by rw [hc]; exact free_le (by omega) f, rfl⟩)⟩
      · rw [← hg, odd_add]; show (g' ^^ (odd n ^^ false)) = _; rw [Bool.xor_false]
      · obtain ⟨n1, h1, a1⟩ := e (48 + x) L X
        refine ⟨n1, h1, ?_⟩
        rw [show 60 + x = 12 + (48 + x) by omega, show n + 48 + x = n + (48 + x) by omega]
        exact a1
    · refine ⟨n + y1 + 48, g2, X, by omega, ?_, fun x L => ?_, free_le (by omega) f⟩
      · rw [← hc, odd_add (n + y1)]; show (g2 ^^ (odd (n + y1) ^^ false)) = _; rw [Bool.xor_false]
      · obtain ⟨n1, h1, a1⟩ := e (48 + x) L X
        refine ⟨n1, h1, ?_⟩
        rw [show 60 + x = 12 + (48 + x) by omega, show n + y1 + 48 + x = n + y1 + (48 + x) by omega]
        exact a1

/-- Groups with the free cells behind each, in front of `X`.  A group is given by the lengths between its cuts. -/
def groups : Bool → List (List Nat × Nat) → Tape → Tape
  | _, [], X => X
  | g, (ns, y) :: l, X => seg (!g) (ns ++ [y]) (groups (cont (!g) (ns ++ [y])) l X)

/-- The bit in front of `X`. -/
def last : Bool → List (List Nat × Nat) → Bool
  | g, [] => g
  | g, (ns, y) :: l => last (cont (!g) (ns ++ [y])) l

/-- Every group is a form of the table, and there is room between the groups for `t` trips. -/
def Apart : Nat → Bool → List (List Nat × Nat) → Prop
  | _, _, [] => True
  | t, g, (ns, y) :: l => (∃ r, Is false g r ns) ∧ 500 * (t + 1) ≤ y ∧ Apart (8 * t) (cont (!g) (ns ++ [y])) l

/-- **A row of any number of groups** answers `t` trips, in any phases, when the tape behind it answers `8 ^ n * t`.
So the head does not halt in it. -/
theorem groups_free (l : List (List Nat × Nat)) : ∀ (t : Nat) (g : Bool) (X : Tape), Apart t g l →
    Free (8 ^ l.length * t) (last g l) X → Free t g (groups g l X) := by
  induction l with
  | nil => intro t g X _ f; exact free_le (Nat.le_of_eq (by simp)) f
  | cons a l ih =>
    obtain ⟨ns, y⟩ := a
    intro t g X h f
    obtain ⟨⟨r, is⟩, hy, h⟩ := h
    refine form_free t g r ns y _ is (ih _ _ X h ?_) hy
    have : 8 ^ l.length * (8 * t) = 8 ^ ((ns, y) :: l).length * t := by
      rw [List.length_cons, Nat.pow_succ, Nat.mul_assoc]
    rw [this]; exact f

/-! ## Which groups are in the table -/

/-- The pieces of a row: the units `111 (01)^m 00` and `111 (01)^m 0000`, the one-shot units, and lone pieces. -/
inductive Piece where
  | u (m : Nat) | v (m : Nat) | p111 | p000 | p00 | p11 | p0000

/-- The lengths between the cuts, and the bit in front of the piece. -/
def Piece.cuts : Piece → List Nat
  | .u m => [1, 2 * m + 2] | .v m => [1, 2 * m + 2, 1, 1] | .p111 => [1] | .p000 => [1]
  | .p00 => [] | .p11 => [] | .p0000 => [1, 1]
def Piece.bit : Piece → Bool
  | .u _ | .v _ | .p111 | .p11 => false
  | _ => true
def Piece.lone : Piece → Bool
  | .p00 | .p11 | .p0000 => true
  | _ => false
def Piece.shot : Piece → Bool
  | .p111 | .p000 => true
  | _ => false

/-- The cells of the units are as they should be: the first cut is behind the first cell. -/
theorem cells_u (m y : Nat) (T : Tape) : rt (.u2e m) (alt true y T) = cons true (seg true ((Piece.u (2 * m)).cuts ++ [y + 1]) T) := by
  show app [true, true, true] (alt false (4 * m) (app [false, false] _)) =
    cons true (alt true 1 (alt (beyond true 1) (2 * (2 * m) + 2) (alt (beyond (beyond true 1) (2 * (2 * m) + 2)) (y + 1) T)))
  have e1 : beyond true 1 = true := rfl
  have e2 : beyond true (2 * (2 * m) + 2) = false := by
    simp only [beyond]; rw [show 2 * (2 * m) + 2 = 2 + 4 * m by omega, odd_add_four]; rfl
  rw [e1, e2, show 2 * (2 * m) + 2 = 1 + (4 * m + 1) by omega, alt_add, alt_add]
  have e3 : (true ^^ odd 1 ^^ odd (4 * m)) = false := by rw [odd_four]; rfl
  rw [e3]; rfl

theorem cells_v (m y : Nat) (T : Tape) : rt (.u4e m) (alt true y T) = cons true (seg true ((Piece.v (2 * m)).cuts ++ [y + 1]) T) := by
  show app [true, true, true] (alt false (4 * m) (app [false, false, false, false] _)) =
    cons true (alt true 1 (alt (beyond true 1) (2 * (2 * m) + 2) (seg (beyond (beyond true 1) (2 * (2 * m) + 2)) [1, 1, y + 1] T)))
  have e1 : beyond true 1 = true := rfl
  have e2 : beyond true (2 * (2 * m) + 2) = false := by
    simp only [beyond]; rw [show 2 * (2 * m) + 2 = 2 + 4 * m by omega, odd_add_four]; rfl
  rw [e1, e2, show 2 * (2 * m) + 2 = 1 + (4 * m + 1) by omega, alt_add, alt_add]
  have e3 : (true ^^ odd 1 ^^ odd (4 * m)) = false := by rw [odd_four]; rfl
  rw [e3]; rfl

def small (m : Nat) : Nat := if m < 7 then m else 5 + (m - 5) % 2

/-- The same piece with a short middle that has the same digits. -/
def Piece.short : Piece → Piece
  | .u m => .u (small m) | .v m => .v (small m) | x => x

theorem small_lt (m : Nat) : small m < 7 := by unfold small; split <;> omega
theorem nrm_small (m : Nat) : nrm (2 * small m + 2) = nrm (2 * m + 2) := by
  unfold small; split
  · rfl
  · unfold nrm; split <;> split <;> omega

theorem short_cuts (a : Piece) : a.short.cuts.map nrm = a.cuts.map nrm := by
  cases a <;> simp [Piece.short, Piece.cuts, nrm_small]

def pieces : List Piece := [.p111, .p000, .p00, .p11, .p0000] ++ (List.range 7).map .u ++ (List.range 7).map .v

theorem short_mem (a : Piece) : a.short ∈ pieces := by
  cases a <;> simp [Piece.short, pieces, small_lt]

theorem reps_nrm : ∀ {ns : List Nat}, (∀ n ∈ ns, 1 ≤ n) → Reps ((ns.map nrm).map dg) ns
  | [], _ => .nil
  | n :: ns, h => .cons (nrm_rep (h n (by simp)) (.inl rfl)) (reps_nrm fun m hm => h m (by simp [hm]))

def inTab (g : Bool) (ds : List Nat) : Bool := fits ds && Nat.ble 1 (forms.find (enc false g ds))

theorem inTab_is {g : Bool} {ns : List Nat} (h : inTab g (ns.map nrm) = true) (p : ∀ n ∈ ns, 1 ≤ n) : ∃ r, Is false g r ns := by
  simp only [inTab, Bool.and_eq_true, Nat.ble_eq] at h
  exact ⟨_, _, rfl, h.1, h.2, reps_nrm p⟩

theorem cuts_pos (a : Piece) : ∀ n ∈ a.cuts, 1 ≤ n := by
  cases a <;> simp [Piece.cuts]

/-- Two pieces that can stand in one group: not two lone ones, and no lone one next to a one-shot unit. -/
def pairOk (a b : Piece) : Bool := !(a.lone && b.lone) && !(a.lone && b.shot) && !(a.shot && b.lone)

theorem table_one : (pieces.all fun a => inTab a.bit (a.cuts.map nrm)) = true := by decide +kernel

theorem table_two : (pieces.all fun a => pieces.all fun b => (List.range 4).all fun d => !pairOk a b ||
    !(cont (!a.bit) ((a.cuts ++ [12 + d]).map nrm) == b.bit) ||
    inTab a.bit ((a.cuts ++ [12 + d] ++ b.cuts).map nrm)) = true := by decide +kernel

/-- **Every single piece** is a form of the table. -/
theorem one_is (a : Piece) : ∃ r, Is false a.bit r a.cuts := by
  have h := List.all_eq_true.1 table_one _ (short_mem a)
  rw [short_cuts, show a.short.bit = a.bit by cases a <;> rfl] at h
  exact inTab_is h (cuts_pos a)

theorem nrm_odd (n : Nat) : odd (nrm n) = odd n := by
  unfold nrm; split
  · rfl
  · simp only [odd]; rw [show (12 + n % 4) % 2 = n % 2 by omega]

theorem cont_nrm : ∀ (ns : List Nat) (b : Bool), cont b (ns.map nrm) = cont b ns
  | [], _ => rfl
  | [n], b => by show (b ^^ odd (nrm n)) = _; rw [nrm_odd]; rfl
  | n :: m :: l, b => by
    show cont (beyond b (nrm n)) ((m :: l).map nrm) = cont (beyond b n) (m :: l)
    rw [cont_nrm (m :: l), beyond, nrm_odd]; rfl

/-- **Two pieces with at least 10 free cells between them** (`d` counts two cells more) are a form of the table.  What
they become when they run into each other is in the table too, so the theorems above follow them through it. -/
theorem two_is (a b : Piece) (h : pairOk a b = true) (d : Nat) (hd : 12 ≤ d) (hb : cont (!a.bit) (a.cuts ++ [d]) = b.bit) :
    ∃ r, Is false a.bit r (a.cuts ++ [d] ++ b.cuts) := by
  have t := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 table_two _ (short_mem a)) _ (short_mem b)) (d % 4)
    (List.mem_range.2 (Nat.mod_lt _ (by decide)))
  have ea : a.short.bit = a.bit := by cases a <;> rfl
  have eb : b.short.bit = b.bit := by cases b <;> rfl
  have ep : pairOk a.short b.short = pairOk a b := by cases a <;> cases b <;> rfl
  have ed : nrm (12 + d % 4) = nrm d := by unfold nrm; split <;> split <;> omega
  have e1 : (a.short.cuts ++ [12 + d % 4]).map nrm = (a.cuts ++ [d]).map nrm := by
    rw [List.map_append, List.map_append, short_cuts]; simp only [List.map, ed]
  have e2 : (a.short.cuts ++ [12 + d % 4] ++ b.short.cuts).map nrm = (a.cuts ++ [d] ++ b.cuts).map nrm := by
    rw [List.map_append, e1, List.map_append (l₁ := a.cuts ++ [d]), short_cuts]
  rw [ea, eb, ep, e1, e2, cont_nrm, hb, h] at t
  refine inTab_is (by simpa using t) ?_
  intro n hn
  simp only [List.mem_append, List.mem_singleton] at hn
  rcases hn with (hn | rfl) | hn
  · exact cuts_pos a n hn
  · omega
  · exact cuts_pos b n hn

end H138104
