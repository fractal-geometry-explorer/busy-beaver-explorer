import Fast

/-!
# The fast rounds are rounds

Every function of `Fast.lean` keeps its promise in the form of `Rd`.
-/

namespace H103399.Fast

open TM
open RowFast (lets Row D_add D_pow D_lt undo undo_ok shl_xor lt_le shl_lt xor_lt shr_lt subU shlU shrU maskU)

/-! ## Small rows -/

theorem y_step (y : UInt64) (s : UInt64) (hs : s.toNat < 64) : (y ^^^ (y >>> s)).toNat = y.toNat ^^^ y.toNat >>> s.toNat := by
  rw [UInt64.toNat_xor, shrU hs]

/-- One stage of `div8`. -/
theorem undoD {k X n S : Nat} {j : Nat} (h : X < 2 ^ n) (hj : n ≤ 2 ^ k * 2 ^ j) (hS : S = RowFast.D (2 ^ k) X) :
    undo j (2 ^ k) (S >>> 2 ^ k) = X := by
  rw [hS, D_pow, RowFast.shr_xor, Nat.shiftLeft_shiftRight, Nat.xor_comm]
  exact undo_ok _ _ _ (lt_le h hj)

theorem div8_ok {c S : UInt64} {n X : Nat} (hc : c.toNat ≤ 8) (hn : n + 8 ≤ 64) (hX : X < 2 ^ n)
    (hS : S.toNat = RowFast.D c.toNat X) : (div8 c S).toNat = X := by
  have s8 : ∀ (S : UInt64) (Y : Nat), Y < 2 ^ 64 → S.toNat = RowFast.D 8 Y →
      (let y := S >>> 8; let y := y ^^^ (y >>> 8); let y := y ^^^ (y >>> 16); y ^^^ (y >>> 32)).toNat = Y := by
    intro S Y hY h
    have := undoD (k := 3) (j := 3) hY (by decide) h
    simp only [y_step _ 32 (by decide), y_step _ 16 (by decide), y_step _ 8 (by decide), shrU (s := 8) (by decide)]
    exact this
  have s4 : ∀ (S : UInt64) (Y : Nat), Y < 2 ^ 64 → S.toNat = RowFast.D 4 Y →
      (let y := S >>> 4; let y := y ^^^ (y >>> 4); let y := y ^^^ (y >>> 8); let y := y ^^^ (y >>> 16); y ^^^ (y >>> 32)).toNat = Y := by
    intro S Y hY h
    have := undoD (k := 2) (j := 4) hY (by decide) h
    simp only [y_step _ 32 (by decide), y_step _ 16 (by decide), y_step _ 8 (by decide), y_step _ 4 (by decide), shrU (s := 4) (by decide)]
    exact this
  have s2 : ∀ (S : UInt64) (Y : Nat), Y < 2 ^ 64 → S.toNat = RowFast.D 2 Y →
      (let y := S >>> 2; let y := y ^^^ (y >>> 2); let y := y ^^^ (y >>> 4); let y := y ^^^ (y >>> 8); let y := y ^^^ (y >>> 16)
        y ^^^ (y >>> 32)).toNat = Y := by
    intro S Y hY h
    have := undoD (k := 1) (j := 5) hY (by decide) h
    simp only [y_step _ 32 (by decide), y_step _ 16 (by decide), y_step _ 8 (by decide), y_step _ 4 (by decide), y_step _ 2 (by decide),
      shrU (s := 2) (by decide)]
    exact this
  have s1 : ∀ (S : UInt64) (Y : Nat), Y < 2 ^ 64 → S.toNat = RowFast.D 1 Y →
      (let y := S >>> 1; let y := y ^^^ (y >>> 1); let y := y ^^^ (y >>> 2); let y := y ^^^ (y >>> 4); let y := y ^^^ (y >>> 8)
        let y := y ^^^ (y >>> 16); y ^^^ (y >>> 32)).toNat = Y := by
    intro S Y hY h
    have := undoD (k := 0) (j := 6) hY (by decide) h
    simp only [y_step _ 32 (by decide), y_step _ 16 (by decide), y_step _ 8 (by decide), y_step _ 4 (by decide), y_step _ 2 (by decide),
      y_step _ 1 (by decide), shrU (s := 1) (by decide)]
    exact this
  have b : ∀ c', c' ≤ 8 → RowFast.D c' X < 2 ^ 64 := fun c' h => lt_le (D_lt c' hX) (by omega)
  have hx : X < 2 ^ 64 := lt_le hX (by omega)
  have hc' : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8 := by
    simp only [← UInt64.toNat_inj, UInt64.reduceToNat]; omega
  rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hS
  · exact s1 _ _ hx hS
  · exact s2 _ _ hx hS
  · exact s1 _ _ hx (s2 _ _ (b 1 (by omega)) (hS.trans (D_add 2 1 X)))
  · exact s4 _ _ hx hS
  · exact s1 _ _ hx (s4 _ _ (b 1 (by omega)) (hS.trans (D_add 4 1 X)))
  · exact s2 _ _ hx (s4 _ _ (b 2 (by omega)) (hS.trans (D_add 4 2 X)))
  · exact s1 _ _ hx (s2 _ _ (b 1 (by omega)) (s4 _ _ (b 3 (by omega)) (hS.trans (D_add 4 3 X))))
  · exact s8 _ _ hx hS

theorem half_cg {x s : UInt64} {h P : Nat} (hs : s.toNat = h) (h64 : h < 64)
    (c : RowFast.Cg (2 * h) P (RowFast.low x.toNat (2 * h))) : RowFast.Cg h P (RowFast.low (x ^^^ (x >>> s)).toNat h) := by
  have : RowFast.low (x ^^^ (x >>> s)).toNat h = RowFast.fold (RowFast.low x.toNat (2 * h)) h := by
    rw [y_step _ _ (by omega), hs, RowFast.fold_eq]
    apply Nat.eq_of_testBit_eq; intro j
    simp only [RowFast.testBit_low, Nat.testBit_xor, Nat.testBit_shiftRight]
    by_cases hj : j < h
    · have h1 : j < 2 * h := by omega
      have h2 : h + j < 2 * h := by omega
      simp [hj, h1, h2]
    · have h2 : ¬ h + j < 2 * h := by omega
      simp [hj, h2]
  rw [this]
  exact c.half.trans (RowFast.Cg.fold _ _)

theorem fold8 (P : UInt64) :
    let q := P ^^^ (P >>> 32); let q := q ^^^ (q >>> 16); let q := (q ^^^ (q >>> 8)) &&& 255
    RowFast.Cg 8 P.toNat q.toNat ∧ q.toNat < 2 ^ 8 := by
  intro q1 q2 q3
  have e : q3.toNat = RowFast.low (q2 ^^^ (q2 >>> 8)).toNat 8 := maskU (h := 8) (by decide)
  rw [e]
  refine ⟨?_, RowFast.low_lt _ _⟩
  refine half_cg (h := 8) rfl (by decide) (half_cg (h := 16) rfl (by decide) (half_cg (h := 32) rfl (by decide) ?_))
  rw [RowFast.low_eq, Nat.mod_eq_of_lt P.toNat_lt]
  exact RowFast.Cg.refl _ _

theorem small_rd {c n P l : UInt64} {a : List X} (h : RC ⟨n.toNat, P.toNat⟩ a) (hn : n.toNat ≤ 48) (hc : c.toNat ≤ 8)
    (hl : l.toNat < 2 ^ c.toNat) : ∃ b, RC ⟨(small c n P l).n.toNat, (small c n P l).P.toNat⟩ b ∧
      (small c n P l).o.toNat < 2 ^ c.toNat ∧ Rd a (text c.toNat l.toNat) (text c.toNat (small c n P l).o.toNat) b ∧
      (small c n P l).n.toNat ≤ n.toNat + 8 := by
  obtain ⟨xs, ⟨h1, h2⟩, rfl⟩ := h
  have f := fold8 P
  unfold small
  simp only at f ⊢ h1 h2
  generalize (P ^^^ P >>> 32 ^^^ (P ^^^ P >>> 32) >>> 16 ^^^ (P ^^^ P >>> 32 ^^^ (P ^^^ P >>> 32) >>> 16) >>> 8) &&& 255 = q at f ⊢
  have s := RowFast.u8_ok c q n l hc f.2 hl
  generalize RowFast.u8 c q n l = r at s ⊢
  have r1 := s.run xs (by rw [h2]; exact f.1) ⟨0, 0, by rw [h1]⟩
  have o := s.out; have A := s.A; have B := s.B; have E := s.E; have Z := s.Z
  simp only [RowFast.RU.val] at r1 o A B E Z
  obtain ⟨k1, k2, k3⟩ := r1
  have hr := rows_ok (lets c.toNat l.toNat) xs
  generalize RowLaw.rows (lets c.toNat l.toNat) xs = p at k1 k2 k3 hr
  obtain ⟨w, ys⟩ := p
  simp only at k1 k2 k3 hr
  subst k1
  have hr' : Rd (xs.map ctr) (text c.toNat l.toNat) (text c.toNat r.out.toNat) (ys.map ctr) := by
    intro R W h; rw [text_eq, text_eq]; exact hr R W h
  have en : (n + r.E - r.Z).toNat = RowLaw.size ys := by
    have : (n + r.E).toNat = n.toNat + r.E.toNat := by rw [UInt64.toNat_add]; omega
    rw [subU (by omega), this]; omega
  have hP : P.toNat < 2 ^ n.toNat := by rw [← h1, ← h2]; exact RowFast.pol_lt xs
  have eS : ((P <<< r.E) ^^^ r.A ^^^ (r.B <<< (n + r.E - r.Z))).toNat = RowFast.D c.toNat (RowFast.pol ys) := by
    rw [k3, UInt64.toNat_xor, UInt64.toNat_xor, shlU hP (by omega) (by omega), shlU B (by omega) (by omega), en, h2]
  have := div8_ok hc (by omega) (RowFast.pol_lt ys) eS
  exact ⟨_, ⟨ys, ⟨en.symm, this.symm⟩, rfl⟩, o, hr', by omega⟩

theorem small_pair {n m P Q : UInt64} {a b : List X} (h : RC ⟨n.toNat, P.toNat⟩ a) (k : RC ⟨m.toNat, Q.toNat⟩ b)
    (hs : n.toNat + m.toNat ≤ 63) : RC ⟨(n + m).toNat, ((P <<< m) ^^^ Q).toNat⟩ (a ++ b) := by
  have := join_rc h k
  have e : (n + m).toNat = n.toNat + m.toNat := by rw [UInt64.toNat_add]; omega
  rw [e, UInt64.toNat_xor, shlU h.lt (by simp only; omega) (by omega)]
  exact this

theorem join_ok {a b x y : Nat} (hx : x < 2 ^ a) (hy : y < 2 ^ b) :
    join a x b y < 2 ^ (a + b) ∧ text (a + b) (join a x b y) = text a x ++ text b y := by
  unfold join
  split
  · rename_i h; subst h; rw [Nat.zero_add]; exact ⟨hy, rfl⟩
  · split
    · rename_i h; subst h; exact ⟨hx, by simp [text]⟩
    · exact ⟨xor_lt (lt_le hx (by omega)) (shl_lt hy (by omega)), text_join hx⟩

/-! ## The loop -/

/-- `cX` has read everything; `c` (small counters and `d`) has still to read `lx`; `cy` follows it; `cY` has not read `lp`; `lo` is
written. -/
def Mid (cX c cy cY : List X) (lx lp lo : List Bool) (R W : Tape) : Prop :=
  ∃ R1 V U U', COut cX R R1 ∧ COut c (app lx R1) V ∧ COut cy V U ∧ COut cY (app lp U) U' ∧ W = app lo U'

theorem Mid.flush {cX c cy cY cY' : List X} {lx lp lo a : List Bool} {R W : Tape} (h : Rd cY lp a cY')
    (k : Mid cX c cy cY' lx [] (lo ++ a) R W) : Mid cX c cy cY lx lp lo R W := by
  obtain ⟨R1, V, U, U', k1, k2, k3, k4, rfl⟩ := k
  exact ⟨R1, V, U, _, k1, k2, k3, h _ _ k4, by rw [app_app]⟩

theorem Mid.spillY {cX c b cy cY : List X} {lx lo : List Bool} {R W : Tape} (k : Mid cX c b (cy ++ cY) lx [] lo R W) :
    Mid cX c (b ++ cy) cY lx [] lo R W := by
  obtain ⟨R1, V, U, U', k1, k2, k3, k4, rfl⟩ := k
  obtain ⟨T, k5, k6⟩ := k4.append
  exact ⟨R1, V, T, _, k1, k2, k3.join k5, k6, rfl⟩

theorem Mid.spillX {cX cx cx' d cy cY : List X} {lx lx' lp lo : List Bool} {R W : Tape} (h : Rd cx lx lx' cx')
    (k : Mid (cX ++ cx') d cy cY lx' lp lo R W) : Mid cX (cx ++ d) cy cY lx lp lo R W := by
  obtain ⟨R1, V, U, U', k1, k2, k3, k4, rfl⟩ := k
  obtain ⟨T, k5, k6⟩ := k1.append
  exact ⟨T, V, U, _, k5, (h _ _ k6).join k2, k3, k4, rfl⟩

theorem Mid.step {cX c c' ey cy cy' cY : List X} {l lx m w lp lo : List Bool} {R W : Tape} (h : Rd c l m (c' ++ ey))
    (h' : Rd cy m w cy') (k : Mid cX c' (ey ++ cy') cY lx (lp ++ w) lo R W) : Mid cX c cy cY (l ++ lx) lp lo R W := by
  obtain ⟨R1, V, U, U', k1, k2, k3, k4, rfl⟩ := k
  obtain ⟨T, k5, k6⟩ := k3.append
  refine ⟨R1, app m T, app w U, U', k1, ?_, h' _ _ k6, by rw [app_app]; exact k4, rfl⟩
  rw [← app_app]; exact h _ _ (k2.join k5)

theorem Mid.take {cX c cy cy' cY : List X} {lx lp lo : List Bool} {R W : Tape} (k : Mid cX (c ++ cy) cy' cY lx lp lo R W) :
    Mid cX c (cy ++ cy') cY lx lp lo R W := by
  obtain ⟨R1, V, U, U', k1, k2, k3, k4, rfl⟩ := k
  obtain ⟨T, k5, k6⟩ := k2.append
  exact ⟨R1, T, U, U', k1, k5, k6.join k3, k4, rfl⟩

/-- The state `s` of a chain that was `c` when it began to read `u`; `a` and `b` are counters in front of `d` and behind it that `s` does
not have yet. -/
structure LOk (s : L) (c : List X) (u : List Bool) (a b : List X) : Prop where
  x : s.x.toNat < 2 ^ s.len.toNat
  len : s.len.toNat ≤ 64
  p : s.p.toNat < 2 ^ s.pl.toNat
  o : s.o < 2 ^ s.ol
  run : ∃ cX cx cy cY, RC s.X cX ∧ RC ⟨s.xn.toNat, s.xp.toNat⟩ cx ∧ RC ⟨s.yn.toNat, s.yp.toNat⟩ cy ∧ RC s.Y cY ∧
    ∀ R W, Mid cX (cx ++ (a ++ s.d.xs)) (b ++ cy) cY (text s.len.toNat s.x.toNat) (text s.pl.toNat s.p.toNat) (text s.ol s.o) R W →
      COut c (app u R) W

variable {s : L} {c a b : List X} {u : List Bool}

theorem zero_rc : RC ⟨(0 : UInt64).toNat, (0 : UInt64).toNat⟩ [] := r0_rc

theorem flush_ok (h : LOk s c u a b) : LOk s.flush c u a b := by
  obtain ⟨cX, cx, cy, cY, h1, h2, h3, h4, h5⟩ := h.run
  obtain ⟨cY', k1, k2, k3⟩ := read_rd h4 h.p
  have j := join_ok h.o k2
  refine ⟨h.x, h.len, by simp [L.flush], j.1, cX, cx, cy, cY', h1, h2, h3, k1, fun R W m => h5 R W ?_⟩
  refine Mid.flush k3 ?_
  rw [← j.2]; exact m

theorem spillY_ok (h : LOk s c u a b) : LOk s.spillY c u a b := by
  have h := flush_ok h
  obtain ⟨cX, cx, cy, cY, h1, h2, h3, h4, h5⟩ := h.run
  refine ⟨h.x, h.len, h.p, h.o, cX, cx, [], cy ++ cY, h1, h2, zero_rc, cat_rc h3 h4, fun R W m => h5 R W ?_⟩
  rw [List.append_nil] at m
  exact Mid.spillY m

theorem toU {x len : Nat} (h : x < 2 ^ len) (hl : len ≤ 64) : x.toUInt64.toNat = x := by
  have := lt_le h hl; simpa using this

theorem spillX_ok (h : LOk s c u a b) : LOk s.spillX c u a b := by
  obtain ⟨cX, cx, cy, cY, h1, h2, h3, h4, h5⟩ := h.run
  obtain ⟨cx', k1, k2, k3⟩ := read_rd h2 h.x
  have e : s.spillX.x.toNat = _ := toU k2 h.len
  refine ⟨by rw [e]; exact k2, h.len, h.p, h.o, cX ++ cx', [], cy, cY, cat_rc h1 k1, zero_rc, h3, h4, fun R W m => h5 R W ?_⟩
  refine Mid.spillX k3 ?_
  rw [e] at m; exact m

theorem n48 {n : Nat} (h : n ≤ 48) : n.toUInt64.toNat = n := by simp; omega

theorem addX_ok {e : Ent} (h : LOk s c u a b) (ha : RC e.X a) (hp : e.X.n ≤ 48 → e.Xp.toNat = e.X.P) : LOk (s.addX e) c u [] b := by
  unfold L.addX
  split
  · rename_i h0; rw [ha.empty h0] at h; exact h
  · split
    · rename_i h1 h2
      have hn := n48 (by omega : e.X.n ≤ 48)
      obtain ⟨cX, cx, cy, cY, k1, k2, k3, k4, k5⟩ := h.run
      have ha' : RC ⟨e.X.n.toUInt64.toNat, e.Xp.toNat⟩ a := by rw [hn, hp (by omega)]; exact ha
      have := small_pair k2 ha' (by omega)
      rw [UInt64.add_comm] at this
      refine ⟨h.x, h.len, h.p, h.o, cX, cx ++ a, cy, cY, k1, this, k3, k4, fun R W m => k5 R W ?_⟩
      rw [List.nil_append, List.append_assoc] at m; exact m
    · have h := spillX_ok h
      split
      · rename_i h2
        have hn := n48 h2
        obtain ⟨cX, cx, cy, cY, k1, k2, k3, k4, k5⟩ := h.run
        obtain rfl := k2.empty rfl
        exact ⟨h.x, h.len, h.p, h.o, cX, a, cy, cY, k1, by simp only; rw [hn, hp h2]; exact ha, k3, k4, fun R W m => k5 R W m⟩
      · obtain ⟨cX, cx, cy, cY, k1, k2, k3, k4, k5⟩ := h.run
        obtain rfl := k2.empty rfl
        obtain ⟨a', j1, j2, j3⟩ := read_rd ha h.x
        have e' := toU j2 h.len
        refine ⟨by simp only; rw [e']; exact j2, h.len, h.p, h.o, cX ++ a', [], cy, cY, cat_rc k1 j1, zero_rc, k3, k4, fun R W m => k5 R W ?_⟩
        refine Mid.spillX (cx := a) j3 ?_
        simp only at m; rw [e'] at m; exact m

theorem addY_ok {e : Ent} (h : LOk s c u a b) (hb : RC e.Y b) (hp : e.Y.n ≤ 48 → e.Yp.toNat = e.Y.P) : LOk (s.addY e) c u a [] := by
  unfold L.addY
  split
  · rename_i h0; rw [hb.empty h0] at h; exact h
  · split
    · rename_i h1 h2
      have hn := n48 (by omega : e.Y.n ≤ 48)
      obtain ⟨cX, cx, cy, cY, k1, k2, k3, k4, k5⟩ := h.run
      have hb' : RC ⟨e.Y.n.toUInt64.toNat, e.Yp.toNat⟩ b := by rw [hn, hp (by omega)]; exact hb
      exact ⟨h.x, h.len, h.p, h.o, cX, cx, b ++ cy, cY, k1, k2, small_pair hb' k3 (by omega), k4, k5⟩
    · have h := spillY_ok h
      obtain ⟨cX, cx, cy, cY, k1, k2, k3, k4, k5⟩ := h.run
      obtain rfl := k3.empty rfl
      split
      · rename_i h2
        have hn := n48 h2
        exact ⟨h.x, h.len, h.p, h.o, cX, cx, b, cY, k1, k2, by simp only; rw [hn, hp h2]; exact hb, k4,
          fun R W m => k5 R W (by rw [List.append_nil]; exact m)⟩
      · refine ⟨h.x, h.len, h.p, h.o, cX, cx, [], b ++ cY, k1, k2, zero_rc, cat_rc hb k4, fun R W m => k5 R W ?_⟩
        rw [List.append_nil]; exact Mid.spillY (b := []) m

theorem log2U {P n : UInt64} {a : List X} (h : RC ⟨n.toNat, P.toNat⟩ a) (hn : n.toNat ≠ 0) (h48 : n.toNat < 64) :
    P.log2.toNat < n.toNat ∧ ∃ b, RC ⟨P.log2.toNat, (P ^^^ (1 <<< P.log2)).toNat⟩ b ∧ a = ctr (n.toNat - 1 - P.log2.toNat) :: b := by
  obtain ⟨b, h1, h2⟩ := pop_rc h hn
  have h0 := h.pos hn
  simp only at h0
  have e : P.log2.toNat = P.toNat.log2 := rfl
  have hl : P.toNat.log2 < n.toNat := (Nat.log2_lt h0).2 h.lt
  refine ⟨by rw [e]; exact hl, b, ?_, by rw [e]; exact h2⟩
  have : (P ^^^ (1 <<< P.log2)).toNat = RowFast.low P.toNat P.toNat.log2 := by
    have k : (1 <<< P.log2 : UInt64).toNat = 1 <<< P.toNat.log2 := by
      rw [shlU (k := 1) (by decide) (by omega) (by omega), e]; rfl
    rw [UInt64.toNat_xor, k]
    have t := RowFast.low_add P.toNat P.toNat.log2
    have : P.toNat >>> P.toNat.log2 = 1 := by
      have k1 := Nat.log2_self_le h0
      have k2 : P.toNat < 2 ^ (P.toNat.log2 + 1) := Nat.lt_log2_self
      rw [Nat.shiftRight_eq_div_pow]
      apply Nat.div_eq_of_lt_le <;> rw [Nat.pow_succ] at k2 <;> omega
    rw [this] at t
    conv => lhs; lhs; rw [← t]
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  rw [this, e]; exact h1

theorem take_ok {s' : L} (h : LOk s c u [] []) (h48 : s.yn.toNat < 64) (e : s.take = some s') : LOk s' c u [] [] := by
  unfold L.take at e
  split at e
  · rename_i hn
    have hn : s.yn.toNat ≠ 0 := by simpa [← UInt64.toNat_inj] using hn
    obtain ⟨cX, cx, cy, cY, k1, k2, k3, k4, k5⟩ := h.run
    obtain ⟨j1, b, j2, rfl⟩ := log2U k3 hn h48
    simp only [Option.some.injEq] at e
    subst e
    refine ⟨h.x, h.len, h.p, h.o, cX, cx, b, cY, k1, k2, j2, k4, fun R W m => k5 R W ?_⟩
    simp only [more_xs, List.nil_append] at m
    rw [← List.append_assoc] at m
    exact Mid.take (cy := [_]) m
  · rename_i hn
    have hn : s.yn.toNat = 0 := by simpa [← UInt64.toNat_inj] using hn
    have h := flush_ok h
    obtain ⟨cX, cx, cy, cY, k1, k2, k3, k4, k5⟩ := h.run
    obtain rfl := k3.empty hn
    simp only at e
    split at e
    · cases e
    · rename_i hY
      split at e
      · rename_i h48
        obtain ⟨f, r, j1, j2, rfl⟩ := cut_rc 32 k4
        simp only [Option.some.injEq] at e
        subst e
        have eP : (cut s.flush.Y 32).1.P.toUInt64.toNat = (cut s.flush.Y 32).1.P := small_row j1 h48
        have en := n48 h48
        have hpos : (cut s.flush.Y 32).1.n ≠ 0 := by
          unfold cut; simp only
          split
          · exact hY
          · split
            · exact hY
            · rename_i hq
              simp only
              have := (Nat.log2_lt hq).2 (RowFast.low_lt _ _)
              omega
        have j1' : RC ⟨(cut s.flush.Y 32).1.n.toUInt64.toNat, (cut s.flush.Y 32).1.P.toUInt64.toNat⟩ f := by rw [eP, en]; exact j1
        obtain ⟨i1, b, i2, rfl⟩ := log2U j1' (by rw [en]; exact hpos) (by rw [en]; omega)
        refine ⟨h.x, h.len, h.p, h.o, cX, cx, b, r, k1, k2, i2, j2, fun R W m => k5 R W ?_⟩
        simp only [more_xs, List.nil_append] at m ⊢
        rw [← List.append_assoc] at m
        rw [← en] at m
        refine Mid.spillY (b := []) (cy := []) ?_
        have m := Mid.take (cy := [_]) m
        exact Mid.spillY (b := []) (cy := []) (cX := cX) (by
          obtain ⟨R1, V, U, U', a1, a2, a3, a4, rfl⟩ := m
          exact ⟨R1, V, V, U', a1, a2, rfl, a3.join a4, rfl⟩)
      · simp only [Option.some.injEq] at e
        subst e
        obtain ⟨b, j1, rfl⟩ := pop_rc k4 hY
        refine ⟨h.x, h.len, h.p, h.o, cX, cx, [], b, k1, k2, k3,
          j1, fun R W m => k5 R W ?_⟩
        simp only [more_xs, List.nil_append] at m ⊢
        rw [← List.append_assoc] at m
        obtain ⟨R1, V, U, U', a1, a2, rfl, a4, rfl⟩ := m
        obtain ⟨T, a5, a6⟩ := a2.append
        exact ⟨R1, T, T, U', a1, a5, rfl, a6.join (c := [_]) a4, rfl⟩

theorem fit_ok (h : LOk s c u a b) : LOk s.fit c u a b ∧ s.fit.xn.toNat ≤ 48 ∧ s.fit.yn.toNat ≤ 48 := by
  have t : ∀ x : UInt64, ¬ x > 48 → x.toNat ≤ 48 := fun x h => Nat.le_of_not_lt fun k => h (UInt64.lt_iff_toNat_lt.2 k)
  unfold L.fit
  simp only
  by_cases h1 : s.xn > 48
  · simp only [ite_eq_left h1]
    have h := spillX_ok h
    split
    · exact ⟨spillY_ok h, by simp [L.spillY, L.flush, L.spillX], by simp [L.spillY]⟩
    · rename_i h2; exact ⟨h, by simp [L.spillX], t _ h2⟩
  · simp only [ite_eq_right h1]
    split
    · exact ⟨spillY_ok h, t _ h1, by simp [L.spillY]⟩
    · rename_i h2; exact ⟨h, t _ h1, t _ h2⟩

theorem small0_rd {c n P l : UInt64} {a : List X} (h : RC ⟨n.toNat, P.toNat⟩ a) (hn : n.toNat ≤ 48) (hc : c.toNat ≤ 8)
    (hl : l.toNat < 2 ^ c.toNat) : ∃ b, RC ⟨(small0 c n P l).n.toNat, (small0 c n P l).P.toNat⟩ b ∧
      (small0 c n P l).o.toNat < 2 ^ c.toNat ∧ Rd a (text c.toNat l.toNat) (text c.toNat (small0 c n P l).o.toNat) b := by
  unfold small0
  split
  · rename_i h0
    have h0 : n.toNat = 0 := by simpa [← UInt64.toNat_inj] using h0
    obtain rfl := h.empty h0
    exact ⟨[], zero_rc, hl, Rd.nil _⟩
  · obtain ⟨b, h1, h2, h3, _⟩ := small_rd h hn hc hl
    exact ⟨b, h1, h2, h3⟩

theorem eat_ok {k l : UInt64} {o : SmO} {e : Ent} (h : LOk s c u [] []) (hy : s.yn.toNat ≤ 48) (hp : s.pl.toNat ≤ 56)
    (hk : k.toNat ≤ s.len.toNat) (hk8 : k.toNat ≤ 8) (hl : l.toNat = RowFast.low s.x.toNat k.toNat)
    (ho : ∀ cx, RC ⟨s.xn.toNat, s.xp.toNat⟩ cx → ∃ cx', RC ⟨o.n.toNat, o.P.toNat⟩ cx' ∧ o.o.toNat < 2 ^ k.toNat ∧
      Rd cx (text k.toNat l.toNat) (text k.toNat o.o.toNat) cx')
    (he : e.ok = true) (h1 : e.xs = s.d.xs) (h2 : e.c = k.toNat) (h3 : e.l = o.o) : LOk (s.eat k o e) c u [] [] := by
  obtain ⟨g1, g2, g3, g4, ea, eb, g5, g6, g7⟩ := e.good he
  rw [h1, h2, h3] at g7
  have em : e.m.toUInt64.toNat = e.m := n48 (by omega)
  obtain ⟨cX, cx, cy, cY, k1, k2, k3, k4, k5⟩ := h.run
  obtain ⟨cx', i1, i2, i3⟩ := ho cx k2
  obtain ⟨cy', j1, j2, j3⟩ := small0_rd (c := e.m.toUInt64) (l := e.o) k3 hy (by omega) (by rw [em]; exact g2)
  rw [em] at j2 j3
  unfold L.eat
  simp only
  generalize small0 e.m.toUInt64 s.yn s.yp e.o = w at *
  refine addY_ok (b := eb) (addX_ok (a := ea) ?_ g5 g3) g6 g4
  have elen : (s.len - k).toNat = s.len.toNat - k.toNat := subU hk
  have ex : (s.x >>> k).toNat = s.x.toNat >>> k.toNat := shrU (by omega)
  have epl : (s.pl + e.m.toUInt64).toNat = s.pl.toNat + e.m := by rw [UInt64.toNat_add, em]; omega
  have ep : (s.p ^^^ (w.o <<< s.pl)).toNat = s.p.toNat ^^^ w.o.toNat <<< s.pl.toNat := by
    rw [UInt64.toNat_xor, shlU j2 (by omega) (by omega)]
  have key : LOk
      { s with
        xn := o.n, xp := o.P, len := s.len - k, x := s.x >>> k, d := e.d, yn := w.n, yp := w.P,
        pl := s.pl + e.m.toUInt64, p := s.p ^^^ (w.o <<< s.pl) } c u ea eb := by
    refine ⟨?_, ?_, ?_, h.o, cX, cx', cy', cY, k1, i1, j1, k4, fun R W m => k5 R W ?_⟩
    · simp only [elen, ex]; exact shr_lt h.x (by omega)
    · simp only [elen]; have := h.len; omega
    · simp only [epl, ep]; exact xor_lt (lt_le h.p (by omega)) (shl_lt j2 (by omega))
    · simp only [elen, ex, epl, ep, text_join h.p] at m
      have t : text s.len.toNat s.x.toNat = text k.toNat l.toNat ++ text (s.len.toNat - k.toNat) (s.x.toNat >>> k.toNat) := by
        rw [hl, ← text_cut]; congr 1; omega
      rw [t]
      refine Mid.step (ey := eb) (cy' := cy') (c' := cx' ++ (ea ++ e.d.xs)) ?_ j3 m
      have := i3.par g7
      simp only [List.append_assoc] at this ⊢
      exact this
  split
  · exact flush_ok key
  · exact key

/-- `r` is what `c` does on `u`. -/
def AnsOk (c : List X) (u : List Bool) (r : Ans) : Prop :=
  ∃ a b, RC r.X a ∧ RC r.Y b ∧ r.o < 2 ^ r.len ∧ Rd c u (text r.len r.o) (a ++ (r.d.xs ++ b))

theorem flush_pl (s : L) : s.flush.pl = 0 := rfl

theorem addX_pl (s : L) (e : Ent) : (s.addX e).pl = s.pl := by
  unfold L.addX; simp only; repeat' split
  all_goals rfl

theorem addY_pl (s : L) (e : Ent) (h : s.pl.toNat ≤ 56) : (s.addY e).pl.toNat ≤ 56 := by
  unfold L.addY; simp only; repeat' split
  all_goals first | exact h | (show (0 : UInt64).toNat ≤ 56; decide)

theorem eat_pl (s : L) (k : UInt64) (o : SmO) (e : Ent) : (s.eat k o e).pl.toNat ≤ 56 := by
  unfold L.eat
  simp only
  refine addY_pl _ _ ?_
  rw [addX_pl]
  split
  · rw [flush_pl]; decide
  · rename_i h; exact Nat.le_of_not_lt fun k => h (UInt64.lt_iff_toNat_lt.2 k)

theorem fit_pl (s : L) (h : s.pl.toNat ≤ 56) : s.fit.pl.toNat ≤ 56 := by
  unfold L.fit; simp only; repeat' split
  all_goals first | exact h | (show (0 : UInt64).toNat ≤ 56; decide)

theorem take_pl {s s' : L} (h : s.pl.toNat ≤ 56) (e : s.take = some s') : s'.pl.toNat ≤ 56 := by
  unfold L.take at e
  simp only at e
  repeat' split at e
  all_goals first | (simp only [Option.some.injEq] at e; subst e; first | exact h | (show (0 : UInt64).toNat ≤ 56; decide)) | cases e

theorem loop_ok (f : Nat) : ∀ {s : L} {r : Ans}, LOk s c u [] [] → s.pl.toNat ≤ 56 → loop f s = some r → AnsOk c u r := by
  induction f with
  | zero => intro s r _ _ e; cases e
  | succ f ih =>
    intro s r h hp e
    unfold loop at e
    split at e
    · rename_i h0
      simp only [Option.some.injEq] at e
      subst e
      have h := spillY_ok h
      obtain ⟨cX, cx, cy, cY, k1, k2, k3, k4, k5⟩ := h.run
      obtain rfl := k3.empty rfl
      refine ⟨_, _, cat_rc k1 k2, k4, h.o, fun R W m => k5 R _ ?_⟩
      have h0 : s.spillY.len = 0 := h0
      rw [h0]
      rw [List.append_assoc] at m
      obtain ⟨V, m1, m2⟩ := m.append
      obtain ⟨T, m3, m4⟩ := m2.append
      obtain ⟨T', m5, m6⟩ := m4.append
      exact ⟨V, T', T', W, m1, m3.join m5, rfl, m6, rfl⟩
    · split at e
      · rename_i hd
        simp only [Option.some.injEq] at e
        subst e
        have h := spillY_ok (spillX_ok h)
        obtain ⟨cX, cx, cy, cY, k1, k2, k3, k4, k5⟩ := h.run
        obtain rfl := k3.empty rfl
        obtain rfl := k2.empty rfl
        have hd0 : s.d.xs = [] := by simpa using hd
        have hd : s.spillX.spillY.d.xs = [] := hd0
        obtain ⟨cY', j1, j2, j3⟩ := read_rd k4 h.x
        have jo := join_ok h.o j2
        refine ⟨_, [], cat_rc k1 j1, r0_rc, jo.1, fun R W m => k5 R _ ?_⟩
        rw [hd] at m ⊢
        simp only [List.append_nil, jo.2] at m ⊢
        obtain ⟨V, m1, m2⟩ := m.append
        exact ⟨V, _, _, _, m1, rfl, rfl, j3 _ _ m2, by rw [app_app]⟩
      · rename_i h0 _
        obtain ⟨h, h1, h2⟩ := fit_ok h
        have hp := fit_pl s hp
        have h0 : s.fit.len.toNat ≠ 0 := by
          have : s.fit.len = s.len := by unfold L.fit; simp only; repeat' split
                                         all_goals rfl
          rw [this]; intro k; exact h0 (UInt64.toNat_inj.1 k)
        generalize s.fit = s at *
        simp only at e
        generalize hk : (if s.len < 3 then s.len else 3) = k at e
        have hk1 : k.toNat ≤ s.len.toNat ∧ k.toNat ≤ 3 := by
          subst hk
          split
          · rename_i h; have := UInt64.lt_iff_toNat_lt.1 h; exact ⟨Nat.le_refl _, Nat.le_of_lt this⟩
          · rename_i h; exact ⟨Nat.le_of_not_lt fun k => h (UInt64.lt_iff_toNat_lt.2 k), Nat.le_refl _⟩
        have hl : (s.x &&& ((1 <<< k) - 1)).toNat = RowFast.low s.x.toNat k.toNat := maskU (by omega)
        generalize s.x &&& ((1 <<< k) - 1) = l at e hl
        have ho : ∀ cx, RC ⟨s.xn.toNat, s.xp.toNat⟩ cx → _ := fun cx hcx =>
          small0_rd (c := k) (l := l) hcx h1 (by omega) (by rw [hl]; exact RowFast.low_lt _ _)
        generalize small0 k s.xn s.xp l = o at e ho
        have hq := ask_key s.T s.d k.toNat o.o
        generalize ask s.T s.d k.toNat o.o = q at e hq
        obtain ⟨en, T⟩ := q
        simp only at e hq
        have h' : LOk { s with T := T } c u [] [] := ⟨h.x, h.len, h.p, h.o, h.run⟩
        split at e
        · rename_i hen
          exact ih (eat_ok h' h2 hp hk1.1 (by omega) hl ho hen hq.1 hq.2.1 hq.2.2) (eat_pl _ _ _ _) e
        · split at e
          · cases e
          · rename_i s' hs'
            exact ih (take_ok h' (by simp only; omega) hs') (take_pl (s := { s with T := T }) hp hs') e

/-! ## Any number of letters -/

theorem half_lt {len : Nat} (h : 64 < len) : half len < len := by
  unfold half
  have := Nat.log2_self_le (n := (len - 1) / 64) (by omega)
  rw [Nat.shiftLeft_eq]; omega

theorem dfct_ok (f : Nat) : ∀ {T : Tab} {d : D} {Y : Row} {len x : Nat} {r : Ans} {c : List X}, RC Y c → x < 2 ^ len →
    dfct f T d Y len x = some r → AnsOk (d.xs ++ c) (text len x) r := by
  induction f with
  | zero => intro T d Y len x r c _ _ e; cases e
  | succ f ih =>
    intro T d Y len x r c hY hx e
    unfold dfct at e
    split at e
    · rename_i hl
      have e1 : len.toUInt64.toNat = len := by simp; omega
      have e2 := toU hx hl
      refine loop_ok _ ⟨by simp only [e1, e2]; exact hx, by simp only [e1]; exact hl, by simp, by simp, ?_⟩ (Nat.zero_le _) e
      refine ⟨[], [], [], c, r0_rc, zero_rc, zero_rc, hY, ?_⟩
      rintro R W ⟨R1, V, U, U', rfl, a2, rfl, a4, rfl⟩
      simp only [e1, e2, List.nil_append] at a2
      exact a2.join a4
    · rename_i hl
      obtain ⟨cg, cr, g1, g2, rfl⟩ := cut_rc (2 * len + 64) hY
      simp only at e
      generalize cut Y (2 * len + 64) = gr at e g1 g2
      obtain ⟨g, rr⟩ := gr
      have hh := half_lt (by omega : 64 < len)
      generalize half len = h at e hh
      simp only at e g1 g2
      split at e
      · cases e
      · rename_i a ha
        obtain ⟨aX, aY, a1, a2, a3, a4⟩ := ih g1 (RowFast.low_lt _ _) ha
        obtain ⟨bX, b1, b2, b3⟩ := read_rd a1 (shr_lt hx (by omega) : x >>> h < 2 ^ (len - h))
        split at e
        · cases e
        · rename_i q hq
          obtain ⟨qX, qY, q1, q2, q3, q4⟩ := ih a2 b2 hq
          simp only [Option.some.injEq] at e
          subst e
          have jo := join_ok a3 q3
          obtain ⟨rY, r1, r2, r3⟩ := read_rd g2 jo.1
          refine ⟨bX ++ qX, qY ++ rY, cat_rc b1 q1, cat_rc q2 r1, r2, ?_⟩
          have key := (a4.seq (b3.par q4))
          rw [← jo.2, ← text_cut, show h + (len - h) = len by omega] at key
          have := key.par r3
          simp only [List.append_assoc] at this ⊢
          exact this

/-! ## Chains -/

/-- What a list of items stands for. -/
def IC : List It → List X → Prop
  | [], c => c = []
  | .row r :: t, c => ∃ a b, RC r a ∧ IC t b ∧ c = a ++ b
  | .df d :: t, c => ∃ b, IC t b ∧ c = d.xs ++ b

theorem IC.append {s t : List It} {a b : List X} (h : IC s a) (k : IC t b) : IC (s ++ t) (a ++ b) := by
  induction s generalizing a with
  | nil => cases h; exact k
  | cons i s ih =>
    cases i with
    | row r => obtain ⟨a1, a2, h1, h2, rfl⟩ := h; exact ⟨a1, _, h1, ih h2, List.append_assoc ..⟩
    | df d => obtain ⟨a2, h2, rfl⟩ := h; exact ⟨_, ih h2, List.append_assoc ..⟩

theorem IC.split {s t : List It} {c : List X} (h : IC (s ++ t) c) : ∃ a b, IC s a ∧ IC t b ∧ c = a ++ b := by
  induction s generalizing c with
  | nil => exact ⟨[], c, rfl, h, rfl⟩
  | cons i s ih =>
    cases i with
    | row r => obtain ⟨a1, a2, h1, h2, rfl⟩ := h; obtain ⟨a, b, k1, k2, rfl⟩ := ih h2
               exact ⟨a1 ++ a, b, ⟨a1, a, h1, k1, rfl⟩, k2, (List.append_assoc ..).symm⟩
    | df d => obtain ⟨a2, h2, rfl⟩ := h; obtain ⟨a, b, k1, k2, rfl⟩ := ih h2
              exact ⟨d.xs ++ a, b, ⟨a, k1, rfl⟩, k2, (List.append_assoc ..).symm⟩

theorem addR_ok {l : List It} {r : Row} {a b : List X} (h : IC l.reverse a) (k : RC r b) : IC (addR l r).reverse (a ++ b) := by
  unfold addR
  split
  · rename_i e; rw [k.empty e, List.append_nil]; exact h
  · split
    · rw [List.reverse_cons] at h ⊢
      obtain ⟨a1, a2, h1, ⟨q1, q2, h2, h3, rfl⟩, rfl⟩ := h.split
      cases h3
      rw [List.append_nil, List.append_assoc]
      exact h1.append ⟨_, [], cat_rc h2 k, rfl, (List.append_nil _).symm⟩
    · rw [List.reverse_cons]
      exact h.append ⟨_, [], k, rfl, (List.append_nil _).symm⟩

theorem addD_ok {l : List It} {d : D} {a : List X} (h : IC l.reverse a) : IC (addD l d).reverse (a ++ d.xs) := by
  unfold addD
  split
  · rename_i e; rw [show d.xs = [] by simpa using e, List.append_nil]; exact h
  · rw [List.reverse_cons]
    exact h.append ⟨[], rfl, (List.append_nil _).symm⟩

theorem ans_items {l : List It} {r : Ans} {a c : List X} {u : List Bool} (h : IC l.reverse a) (k : AnsOk c u r) :
    ∃ b, IC (addR (addD (addR l r.X) r.d) r.Y).reverse (a ++ b) ∧ r.o < 2 ^ r.len ∧ Rd c u (text r.len r.o) b := by
  obtain ⟨x, y, h1, h2, h3, h4⟩ := k
  refine ⟨_, ?_, h3, h4⟩
  have := addR_ok (addD_ok (d := r.d) (addR_ok h h1)) h2
  simpa only [List.append_assoc] using this

theorem chain_ok : ∀ {T : Tab} {c acc : List It} {len x : Nat} {T' : Tab} {c' : List It} {m o : Nat} {ca cc : List X},
    IC acc.reverse ca → IC c cc → x < 2 ^ len → chain T c acc len x = some (T', c', m, o) →
      ∃ b, IC c' (ca ++ b) ∧ o < 2 ^ m ∧ Rd cc (text len x) (text m o) b := by
  intro T c acc len x
  fun_induction chain T c acc len x with
  | case1 T acc len x =>
    intro T' c' m o ca cc h1 h2 hx e
    simp only [Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨_, rfl, rfl, rfl⟩ := e
    cases h2
    exact ⟨[], by rw [List.append_nil]; exact h1, hx, Rd.nil _⟩
  | case2 T r c acc len x a ih =>
    intro T' c' m o ca cc h1 h2 hx e
    obtain ⟨a1, a2, k1, k2, rfl⟩ := h2
    obtain ⟨b, j1, j2, j3⟩ := read_rd k1 hx
    obtain ⟨b', i1, i2, i3⟩ := ih (addR_ok h1 j1) k2 j2 e
    exact ⟨b ++ b', by rw [← List.append_assoc]; exact i1, i2, j3.par i3⟩
  | case3 T d r c acc len x h => intro T' c' m o ca cc h1 h2 hx e; cases e
  | case4 T d r c acc len x a h ih =>
    intro T' c' m o ca cc h1 h2 hx e
    obtain ⟨_, ⟨a1, a2, k1, k2, rfl⟩, rfl⟩ := h2
    obtain ⟨b, j1, j2, j3⟩ := ans_items h1 (dfct_ok 64 k1 hx h)
    obtain ⟨b', i1, i2, i3⟩ := ih j1 k2 j2 e
    exact ⟨b ++ b', by rw [← List.append_assoc]; exact i1, i2, by rw [← List.append_assoc]; exact j3.par i3⟩
  | case5 T d c acc len x _ h => intro T' c' m o ca cc h1 h2 hx e; cases e
  | case6 T d c acc len x _ a h ih =>
    intro T' c' m o ca cc h1 h2 hx e
    obtain ⟨a2, k2, rfl⟩ := h2
    have := dfct_ok 64 r0_rc hx h
    rw [List.append_nil] at this
    obtain ⟨b, j1, j2, j3⟩ := ans_items h1 this
    obtain ⟨b', i1, i2, i3⟩ := ih j1 k2 j2 e
    exact ⟨b ++ b', by rw [← List.append_assoc]; exact i1, i2, j3.par i3⟩

theorem group_ok : ∀ {T : Tab} {l cur : List X} {run : List Nat} {acc : List It} {a : List X}, IC acc.reverse a →
    IC (group T l cur run acc).2.reverse (a ++ (cur.reverse ++ (run.reverse.map ctr ++ l))) := by
  intro T l cur run acc
  fun_induction group T l cur run acc with
  | case1 T cur run acc d T' h =>
    intro a h1
    have := addR_ok (addD_ok (d := d) h1) (ofList_rc run.reverse)
    have hd : d.xs = cur.reverse := by have := intern_xs T cur.reverse; rw [h] at this; exact this
    rw [hd] at this
    simpa only [List.append_assoc, List.append_nil] using this
  | case2 T x t cur run acc k hk ih =>
    intro a h1
    have := ih h1
    rw [isCtr_ok hk]
    simpa only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append] using this
  | case3 T x t cur run acc hk hc d T' h ih =>
    intro a h1
    have := ih (addR_ok (addD_ok (d := d) h1) (ofList_rc run.reverse))
    have hd : d.xs = cur.reverse := by have := intern_xs T cur.reverse; rw [h] at this; exact this
    rw [hd] at this
    simpa only [List.append_assoc, List.reverse_cons, List.reverse_nil, List.map_nil, List.nil_append, List.cons_append] using this
  | case4 T x t cur run acc hk hc ih =>
    intro a h1
    have := ih h1
    simpa only [List.append_assoc, List.reverse_cons, List.reverse_append, List.reverse_nil, List.map_nil, List.nil_append, List.cons_append,
      List.map_reverse] using this

theorem wide_ok (f : Nat) : ∀ (n : Nat) {xs : List X} {r : Row} {want : Nat} {u o : List Bool} {ys : List X} {r' : Row} {c : List X},
    RC r c → wide f n xs r want u = some (o, ys, r') → ∃ c', RC r' c' ∧ Rd (xs ++ c) u o (ys ++ c') := by
  intro n
  induction n with
  | zero => intro xs r want u o ys r' c _ e; cases e
  | succ n ih =>
    intro xs r want u o ys r' c h e
    unfold wide at e
    obtain ⟨cg, cr, g1, g2, rfl⟩ := cut_rc want h
    simp only at e
    generalize cut r want = gr at e g1 g2
    obtain ⟨g, rr⟩ := gr
    simp only at e g1 g2
    rw [unrow_rc _ g1 (Nat.le_refl _)] at e
    split at e
    · cases e
    · rename_i o' ys' hf
      have hf := feedC_rd hf
      split at e
      · rename_i h0
        simp only [Option.some.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl⟩ := e
        exact ⟨[], r0_rc, by rw [g2.empty h0]; simpa using hf⟩
      · split at e
        · rename_i m w hp
          simp only [Option.some.injEq, Prod.mk.injEq] at e
          obtain ⟨rfl, rfl, rfl⟩ := e
          obtain ⟨p1, rfl⟩ := parse_ok hp
          obtain ⟨c', k1, k2, k3⟩ := read_rd g2 p1
          exact ⟨c', k1, by rw [← List.append_assoc]; exact hf.par k3⟩
        · exact ih h e

theorem raw_ok : ∀ {T : Tab} {c acc : List It} {u : List Bool} {T' : Tab} {c' : List It} {o : List Bool} {ca cc : List X},
    IC acc.reverse ca → IC c cc → raw T c acc u = some (T', c', o) → ∃ b, IC c' (ca ++ b) ∧ Rd cc u o b := by
  intro T c acc u
  have step : ∀ {T T1 : Tab} {acc l : List It} {ys : List X} {r : Row} {ca c' : List X}, IC acc.reverse ca → RC r c' →
      group T ys [] [] acc = (T1, l) → IC (addR l r).reverse (ca ++ (ys ++ c')) := by
    intro T T1 acc l ys r ca c' h k e
    have := group_ok (T := T) (l := ys) (cur := []) (run := []) h
    rw [e] at this
    have := addR_ok this k
    simpa using this
  fun_induction raw T c acc u with
  | case1 T acc u =>
    intro T' c' o ca cc h1 h2 e
    simp only [Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨_, rfl, rfl⟩ := e
    cases h2
    exact ⟨[], by rw [List.append_nil]; exact h1, Rd.nil _⟩
  | case2 T r c acc u m w hp a ih =>
    intro T' c' o ca cc h1 h2 e
    obtain ⟨a1, a2, k1, k2, rfl⟩ := h2
    obtain ⟨p1, rfl⟩ := parse_ok hp
    obtain ⟨b, j1, j2, j3⟩ := read_rd k1 p1
    obtain ⟨b', i1, i3⟩ := ih (addR_ok h1 j1) k2 e
    exact ⟨b ++ b', by rw [← List.append_assoc]; exact i1, j3.par i3⟩
  | case3 T r c acc u _ h => intro T' c' o ca cc h1 h2 e; cases e
  | case4 T r c acc u _ o' ys r' h T1 l hg ih =>
    intro T' c' o ca cc h1 h2 e
    obtain ⟨a1, a2, k1, k2, rfl⟩ := h2
    obtain ⟨b, j1, j3⟩ := wide_ok _ _ k1 h
    obtain ⟨b', i1, i3⟩ := ih (step h1 j1 hg) k2 e
    exact ⟨(ys ++ b) ++ b', by rw [← List.append_assoc]; exact i1, j3.par i3⟩
  | case5 T d r c acc u h => intro T' c' o ca cc h1 h2 e; cases e
  | case6 T d r c acc u o' ys r' h T1 l hg ih =>
    intro T' c' o ca cc h1 h2 e
    obtain ⟨_, ⟨a1, a2, k1, k2, rfl⟩, rfl⟩ := h2
    obtain ⟨b, j1, j3⟩ := wide_ok _ _ k1 h
    obtain ⟨b', i1, i3⟩ := ih (step h1 j1 hg) k2 e
    exact ⟨(ys ++ b) ++ b', by rw [← List.append_assoc]; exact i1, by rw [← List.append_assoc]; exact j3.par i3⟩
  | case7 T d c acc u _ h => intro T' c' o ca cc h1 h2 e; cases e
  | case8 T d c acc u _ o' ys r' h T1 l hg ih =>
    intro T' c' o ca cc h1 h2 e
    obtain ⟨a2, k2, rfl⟩ := h2
    obtain ⟨b, j1, j3⟩ := wide_ok _ _ r0_rc h
    rw [List.append_nil] at j3
    obtain ⟨b', i1, i3⟩ := ih (step h1 j1 hg) k2 e
    exact ⟨(ys ++ b) ++ b', by rw [← List.append_assoc]; exact i1, j3.par i3⟩

end H103399.Fast
