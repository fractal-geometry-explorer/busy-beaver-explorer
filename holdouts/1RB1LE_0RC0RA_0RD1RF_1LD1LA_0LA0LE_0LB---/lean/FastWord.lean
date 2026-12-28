import FastRound

/-!
# Whole rounds with the fast program, and from one word to another

`iter_ok`: if `n` rounds from the stream `w` come out without a failure, the machine makes them.
-/

namespace H103399.Fast

open TM

/-- The word of a stream, with blank tape behind it. -/
def tp : Str → Tape
  | .nil => blank
  | .bad => blank
  | .cons g t => app (bitsS g) (tp t.get)

/-- No round failed. -/
def Nb : Str → Prop
  | .nil => True
  | .bad => False
  | .cons _ t => Nb t.get

/-- Every number has as many letters as it says. -/
def Ok : Str → Prop
  | .nil => True
  | .bad => True
  | .cons g t => okS g ∧ Ok t.get

/-! ## Blank tape -/

theorem zeros_blank : ∀ u : List Bool, (∀ b ∈ u, b = false) → app u blank = blank := by
  intro u
  induction u with
  | nil => intro _; rfl
  | cons b u ih =>
    intro h
    rw [app_cons, ih fun c hc => h c (by simp [hc]), h b (by simp)]
    funext n; cases n <;> rfl

theorem text_zero (m : Nat) : app (text m 0) blank = blank := by
  refine zeros_blank _ ?_
  induction m with
  | zero => simp [text]
  | succ m ih => intro b hb; simp only [text, Nat.zero_mod, Nat.zero_div] at hb; simp at hb; exact hb.elim id (ih b)

theorem trim_ok : ∀ l : List Sg, okS l → okS (trim l) ∧ app (bitsS (trim l).reverse) blank = app (bitsS l.reverse) blank := by
  intro l
  induction l with
  | nil => intro h; exact ⟨h, rfl⟩
  | cons g t ih =>
    intro h
    rw [okS_cons] at h
    cases g with
    | reg m v =>
      unfold trim
      rw [bitsS_rev, ← app_app, Sg.bits]
      split
      · rename_i h0; subst h0
        rw [text_zero]; exact ih h.2
      · rename_i h0
        have hv : v < 2 ^ m := h.1
        have h1 : v < 2 ^ (v.log2 + 1) := Nat.lt_log2_self
        have hk : v < 2 ^ min m (v.log2 + 1) := by rcases Nat.le_total m (v.log2 + 1) with k | k <;> simp [Nat.min_eq_left, Nat.min_eq_right, k, hv, h1]
        refine ⟨okS_cons.2 ⟨hk, h.2⟩, ?_⟩
        rw [bitsS_rev, ← app_app, Sg.bits]
        have hm : m = min m (v.log2 + 1) + (m - min m (v.log2 + 1)) := by omega
        generalize min m (v.log2 + 1) = k at hk hm ⊢
        rw [hm, text_cut, RowFast.low_eq, Nat.mod_eq_of_lt hk, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hk, ← app_app, text_zero]
    | raw u =>
      have e : app (u.reverse.dropWhile (!·)).reverse blank = app u blank := by
        have := List.takeWhile_append_dropWhile (p := (!·)) (l := u.reverse)
        have k : u = (u.reverse.dropWhile (!·)).reverse ++ (u.reverse.takeWhile (!·)).reverse := by
          rw [← List.reverse_append, this, List.reverse_reverse]
        conv => rhs; rw [k]
        rw [← app_app, zeros_blank (u.reverse.takeWhile (!·)).reverse]
        intro b hb
        have := List.all_takeWhile (p := (!·)) (l := u.reverse)
        rw [List.all_eq_true] at this
        simpa using this b (by simpa using hb)
      unfold trim
      rw [bitsS_rev, ← app_app, Sg.bits]
      simp only
      split
      · rename_i h0
        rw [← e, show (u.reverse.dropWhile (!·)).reverse = [] by simpa using h0]; exact ih h.2
      · exact ⟨okS_cons.2 ⟨trivial, h.2⟩, by rw [bitsS_rev, ← app_app, Sg.bits, e]⟩

theorem tailZ_ok (f : Nat) : ∀ {s : S} {acc : List Sg} {k : Nat} {acc' : List Sg} {c : List X}, IC s.c c → okS acc →
    tailZ f s acc k = some acc' → okS acc' ∧ ∃ o, bitsS acc'.reverse = bitsS acc.reverse ++ o ∧ COut c blank (app o blank) := by
  induction f with
  | zero => intro s acc k acc' c _ _ e; cases e
  | succ f ih =>
    intro s acc k acc' c hc ha e
    unfold tailZ at e
    split at e
    · rename_i h0
      simp only [Option.some.injEq] at e
      subst e
      have : s.c = [] := by simpa using h0
      rw [this] at hc
      cases hc
      exact ⟨ha, [], by simp, rfl⟩
    · split at e
      · cases e
      · rename_i s1 acc1 h1
        obtain ⟨b, o, r1, r2, r3, r4⟩ := runL_ok _ hc ha (Nat.two_pow_pos k) h1
        obtain ⟨i1, o', i2, i3⟩ := ih r1 r2 e
        refine ⟨i1, o ++ o', by rw [i2, r3, List.append_assoc], ?_⟩
        have := r4 _ _ i3
        rwa [text_zero, app_app] at this

/-! ## One round -/

theorem again_ok : ∀ {l : List It} {T : Tab} {c : List X}, IC l c → IC (again T l).2 c := by
  intro l
  induction l with
  | nil => intro T c h; exact h
  | cons i t ih =>
    intro T c h
    cases i with
    | row r => obtain ⟨a, b, h1, h2, rfl⟩ := h; exact ⟨a, b, h1, ih h2, rfl⟩
    | df d => obtain ⟨b, h2, rfl⟩ := h; exact ⟨b, ih h2, by rw [intern_xs]⟩

theorem fresh_ok {s : S} {c : List X} (h : IC s.c c) : IC (fresh s).c c := by
  unfold fresh
  split
  · exact h
  · exact again_ok h

theorem go_ok (f : Nat) : ∀ {s : S} {acc : List Sg} {w : Str} {c : List X}, IC s.c c → okS acc → Ok w →
    Ok (go f s acc w) ∧ (Nb (go f s acc w) → Nb w ∧ ∃ V, COut c (tp w) V ∧ tp (go f s acc w) = app (bitsS acc.reverse) V) := by
  induction f with
  | zero => intro s acc w c _ _ _; exact ⟨trivial, fun h => h.elim⟩
  | succ f ih =>
    intro s acc w c hc ha hw
    cases w with
    | bad => exact ⟨trivial, fun h => h.elim⟩
    | nil =>
      unfold go
      split
      · exact ⟨trivial, fun h => h.elim⟩
      · rename_i acc1 h1
        obtain ⟨t1, o, t2, t3⟩ := tailZ_ok _ hc ha h1
        obtain ⟨k1, k2⟩ := trim_ok _ t1
        obtain ⟨j1, j2⟩ := tidy_ok (trim acc1) [] [] [] k1 (by simp [okP]) (by simp [okS]) (.inl rfl)
        refine ⟨⟨j1, trivial⟩, fun _ => ⟨trivial, _, t3, ?_⟩⟩
        show app (bitsS (tidy (trim acc1) [] [] [])) blank = _
        rw [j2, app_app, ← t2, ← k2]
        simp [bitsP, bitsS]
    | cons g t =>
      unfold go
      split
      · exact ⟨trivial, fun h => h.elim⟩
      · rename_i s1 acc1 h1
        obtain ⟨b, o, r1, r2, r3, r4⟩ := runG_ok hc ha hw.1 h1
        obtain ⟨j1, j2⟩ := tidy_ok acc1 [] [] [] r2 (by simp [okP]) (by simp [okS]) (.inl rfl)
        obtain ⟨l1, l2, l3⟩ := hold_ok _ j1
        obtain ⟨i1, i2⟩ := ih (w := t.get) (fresh_ok r1) (okS_rev.2 l1) hw.2
        refine ⟨⟨l2, i1⟩, fun h => ?_⟩
        obtain ⟨n1, V, n2, n3⟩ := i2 h
        refine ⟨n1, _, r4 _ _ n2, ?_⟩
        show app (bitsS (hold (tidy acc1 [] [] [])).2) (tp (go f (fresh s1) _ t.get)) = _
        rw [n3, List.reverse_reverse, app_app, l3, j2, app_app, ← r3]
        simp [bitsP, bitsS]

theorem round_start {R V : Tape} (h : COut [x0] R V) : Rch (Start R) (Start (cons false V)) := by
  obtain ⟨_, h, rfl⟩ := h
  have := h 0 0 ⟨rfl, fun _ => rfl⟩ 0 blank fun _ => ⟨rfl, rfl⟩
  rw [← place_start]; exact this

theorem round_run {w : Str} (hw : Ok w) : Ok (round w) ∧ (Nb (round w) → Nb w ∧ Rch (Start (tp w)) (Start (tp (round w)))) := by
  have hs : IC (start {}).c [x0] := by
    unfold start
    have := intern_xs {} [x0]
    generalize intern {} [x0] = a at this
    exact ⟨[], rfl, by simpa using this.symm⟩
  obtain ⟨h1, h2⟩ := go_ok 1000000000 (acc := [.raw [false]]) hs (okS_cons.2 ⟨trivial, by simp [okS]⟩) hw
  refine ⟨h1, fun h => ?_⟩
  obtain ⟨h3, V, h4, h5⟩ := h2 h
  refine ⟨h3, ?_⟩
  have := round_start h4
  unfold round
  rw [h5]; exact this

theorem iter_ok (n : Nat) : ∀ {w : Str}, Ok w → Nb (iter n w) → Nb w ∧ Rch (Start (tp w)) (Start (tp (iter n w))) := by
  induction n with
  | zero => intro w _ h; exact ⟨h, Rch.refl _⟩
  | succ n ih =>
    intro w hw h
    obtain ⟨h1, h2⟩ := round_run hw
    obtain ⟨h3, h4⟩ := ih h1 h
    obtain ⟨h5, h6⟩ := h2 h3
    exact ⟨h5, h6.trans h4⟩

theorem collect_ok (f : Nat) : ∀ {w : Str} {acc l : List (List Sg)}, collect f w acc = some l →
    Nb w ∧ ∃ m, l = acc.reverse ++ m ∧ tp w = app (bitsS m.flatten) blank := by
  induction f with
  | zero => intro w acc l e; cases e
  | succ f ih =>
    intro w acc l e
    cases w with
    | bad => cases e
    | nil => simp only [collect, Option.some.injEq] at e; exact ⟨trivial, [], by simp [e], rfl⟩
    | cons g t =>
      obtain ⟨h1, m, h2, h3⟩ := ih (w := t.get) e
      refine ⟨h1, g :: m, by simp [h2], ?_⟩
      rw [List.flatten_cons, bitsS_append, ← app_app, ← h3]; rfl

/-! ## Words as lists of pieces -/

/-- Bits from a number. -/
def unb (n v : Nat) : List Bool := (List.range n).map v.testBit

/-- A long number in pieces of at most `2^20` letters. -/
def chop : Nat → Nat → Nat → List (List Sg)
  | 0, m, v => [[.reg m v]]
  | f + 1, m, v => if m ≤ 1048576 then [[.reg m v]] else
    let h := 1 <<< (m - 1).log2
    chop f h (RowFast.low v h) ++ chop f (m - h) (v >>> h)

def cutUp : List Sg → List (List Sg)
  | [] => []
  | .reg m v :: t => chop 64 m v ++ cutUp t
  | .raw u :: t => [.raw u] :: cutUp t

def okB (l : List Sg) : Bool := l.all fun | .reg m v => v = 0 || v.log2 < m | .raw _ => true

theorem okB_ok {l : List Sg} (h : okB l = true) : okS l := by
  intro g hg
  have := List.all_eq_true.1 h g hg
  cases g with
  | raw u => trivial
  | reg m v =>
    simp only [Bool.or_eq_true, decide_eq_true_eq] at this
    rcases this with h | h
    · subst h; exact Nat.two_pow_pos m
    · by_cases hv : v = 0
      · subst hv; exact Nat.two_pow_pos m
      · exact (Nat.log2_lt hv).1 h

theorem chop_ok (f : Nat) : ∀ {m v : Nat}, v < 2 ^ m → (∀ g ∈ chop f m v, okS g) ∧ bitsS (chop f m v).flatten = text m v := by
  induction f with
  | zero => intro m v h; simp [chop, bitsS, okS, Sg.bits, Sg.ok, h]
  | succ f ih =>
    intro m v h
    unfold chop
    split
    · simp [bitsS, okS, Sg.bits, Sg.ok, h]
    · rename_i hm
      have h1 : 1 <<< (m - 1).log2 ≤ m := by
        rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.le_trans (Nat.log2_self_le (by omega)) (by omega)
      generalize 1 <<< (m - 1).log2 = k at h1
      obtain ⟨a1, a2⟩ := ih (RowFast.low_lt v k)
      obtain ⟨b1, b2⟩ := ih (RowFast.shr_lt h (by omega) : v >>> k < 2 ^ (m - k))
      constructor
      · intro g hg
        rcases List.mem_append.1 hg with hg | hg
        · exact a1 g hg
        · exact b1 g hg
      · show bitsS (chop f k _ ++ chop f (m - k) _).flatten = _
        rw [List.flatten_append, bitsS_append, a2, b2, ← text_cut]; congr 1; omega

theorem cutUp_ok : ∀ {l : List Sg}, okS l → (∀ g ∈ cutUp l, okS g) ∧ bitsS (cutUp l).flatten = bitsS l := by
  intro l
  induction l with
  | nil => intro _; exact ⟨by simp [cutUp], rfl⟩
  | cons g t ih =>
    intro h
    rw [okS_cons] at h
    obtain ⟨i1, i2⟩ := ih h.2
    cases g with
    | reg m v =>
      obtain ⟨a1, a2⟩ := chop_ok 64 h.1
      constructor
      · intro g hg
        rcases List.mem_append.1 hg with hg | hg
        · exact a1 g hg
        · exact i1 g hg
      · rw [cutUp, List.flatten_append, bitsS_append, a2, i2]; rfl
    | raw u =>
      constructor
      · intro g hg
        rcases List.mem_cons.1 hg with rfl | hg
        · simp [okS, Sg.ok]
        · exact i1 g hg
      · rw [cutUp, List.flatten_cons, bitsS_append, i2]; simp [bitsS]

theorem ofPieces_ok : ∀ {l : List (List Sg)}, (∀ g ∈ l, okS g) → Ok (ofPieces l) ∧ tp (ofPieces l) = app (bitsS l.flatten) blank := by
  intro l
  induction l with
  | nil => intro _; exact ⟨trivial, rfl⟩
  | cons g t ih =>
    intro h
    obtain ⟨i1, i2⟩ := ih fun x hx => h x (by simp [hx])
    refine ⟨⟨h g (by simp), i1⟩, ?_⟩
    show app (bitsS g) (tp (ofPieces t)) = _
    rw [i2, app_app, List.flatten_cons, bitsS_append]

/-- Do two lists of pieces have the same bits? -/
def agree : Nat → List Sg → List Sg → Bool
  | 0, _, _ => false
  | _ + 1, [], [] => true
  | f + 1, .raw [] :: s, t => agree f s t
  | f + 1, .reg 0 _ :: s, t => agree f s t
  | f + 1, s, .raw [] :: t => agree f s t
  | f + 1, s, .reg 0 _ :: t => agree f s t
  | f + 1, .raw (a :: u) :: s, .raw (b :: v) :: t => a == b && agree f (.raw u :: s) (.raw v :: t)
  | f + 1, .reg m a :: s, .reg n b :: t =>
    let k := min m n
    RowFast.low a k == RowFast.low b k && agree f (.reg (m - k) (a >>> k) :: s) (.reg (n - k) (b >>> k) :: t)
  | f + 1, .reg (m + 1) a :: s, t => agree f (.raw (text 1 (RowFast.low a 1)) :: .reg m (a >>> 1) :: s) t
  | f + 1, s, .reg (n + 1) b :: t => agree f s (.raw (text 1 (RowFast.low b 1)) :: .reg n (b >>> 1) :: t)
  | _, _, _ => false

theorem cut_reg (k m a : Nat) (h : k ≤ m) (s : List Sg) :
    bitsS (.reg m a :: s) = text k (RowFast.low a k) ++ bitsS (.reg (m - k) (a >>> k) :: s) := by
  rw [bitsS_cons, bitsS_cons, ← List.append_assoc, Sg.bits, Sg.bits, ← text_cut, Nat.add_sub_cancel' h]

theorem agree_ok (f : Nat) (s t : List Sg) : agree f s t = true → bitsS s = bitsS t := by
  fun_induction agree f s t with
  | case1 => intro h; cases h
  | case2 => intro _; rfl
  | case3 f s t ih => intro h; simpa [bitsS_cons, Sg.bits] using ih h
  | case4 f a s t ih => intro h; simpa [bitsS_cons, Sg.bits, text] using ih h
  | case5 f s t _ _ ih => intro h; simpa [bitsS_cons, Sg.bits] using ih h
  | case6 f s a t _ _ ih => intro h; simpa [bitsS_cons, Sg.bits, text] using ih h
  | case7 f a u s b v t ih =>
    intro h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    have := ih h.2
    simp only [bitsS_cons, Sg.bits, List.cons_append] at this ⊢
    rw [h.1, this]
  | case8 f m a s n b t _ _ k ih =>
    intro h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [cut_reg k m a (Nat.min_le_left ..), cut_reg k n b (Nat.min_le_right ..), h.1, ih h.2]
  | case9 f m a s t _ _ _ ih =>
    intro h
    rw [cut_reg 1 (m + 1) a (by omega)]; exact ih h
  | case10 f s n b t _ _ _ ih =>
    intro h
    rw [cut_reg 1 (n + 1) b (by omega)]; exact ih h
  | case11 => intro h; cases h

/-! ## From one word to another -/

/-- `n` rounds from the word `a` give the word `b`. -/
def run (n : Nat) (a b : List Sg) : Bool :=
  okB a && okB b && match collect 1000000000 (iter n (ofPieces (cutUp a))) [] with
    | some l => agree 1000000000000 l.flatten (cutUp b).flatten
    | none => false

def At (a : List Sg) : Config := Start (app (bitsS a) blank)

theorem run_ok {n : Nat} {a b : List Sg} (h : run n a b = true) : Rch (At a) (At b) := by
  unfold run at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨h1, hb⟩, h2⟩ := h
  split at h2
  · rename_i l hl
    obtain ⟨c1, m, c2, c3⟩ := collect_ok _ hl
    obtain ⟨u1, u2⟩ := cutUp_ok (okB_ok h1)
    obtain ⟨o1, o2⟩ := ofPieces_ok u1
    have k := (iter_ok n o1 c1).2
    rw [o2, u2, c3] at k
    rw [show l = m by simpa using c2] at h2
    rw [agree_ok _ _ _ h2, (cutUp_ok (okB_ok hb)).2] at k
    exact k
  · cases h2

/-! ## The round that halts -/

/-- `x` reads `u`, and the machine halts once the elements that are given back have read the rest. -/
def feedH : Nat → X → List Bool → Option (List X)
  | _, _, [] => none
  | 0, _, _ => none
  | f + 1, x, b :: u =>
    match act x b with
    | .put x' => feedH f (norm x') u
    | .halt => some []
    | .push x' y =>
      match feedX f (norm x') u with
      | .ok v c => (feedH f (norm y) (zs (due x') ++ v)).map (c ++ ·)
      | _ => feedH f (norm x') u
    | _ => none

theorem feedH_ok (f : Nat) : ∀ {x : X} {u : List Bool} {c : List X}, feedH f x u = some c → ∀ R V, COut c R V → XH x (app u R) := by
  induction f with
  | zero => intro x u c e; cases u <;> cases e
  | succ f ih =>
    intro x u c e R V h
    cases u with
    | nil => cases e
    | cons b u =>
      have ha := act_ok x b
      unfold feedH at e
      split at e
      · rename_i x' e1; rw [e1] at ha
        exact ha.2 _ (norm_H (ih e R V h))
      · rename_i e1; rw [e1] at ha
        exact ha _
      · rename_i x' y e1; rw [e1] at ha
        split at e
        · rename_i v c1 e2
          have h1 := feed_ok f (norm x') u
          rw [e2] at h1
          rw [Option.map_eq_some_iff] at e
          obtain ⟨c2, e3, rfl⟩ := e
          obtain ⟨U, k1, k2⟩ := h.append
          refine ha.2.2 _ _ (norm_out (h1 R U k1)) (norm_H ?_)
          have := ih e3 U V k2
          rwa [← app_app] at this
        · exact ha.2.1 _ (norm_H (ih e R V h))
      · cases e

/-- The first bits, from at most `n` pieces and at most 64 letters of a number. -/
def first : Nat → List Sg → List Bool × List Sg
  | 0, l => ([], l)
  | _, [] => ([], [])
  | n + 1, .raw u :: t => let r := first n t; (u ++ r.1, r.2)
  | _ + 1, .reg m v :: t => let k := min m 64; (text k (RowFast.low v k), .reg (m - k) (v >>> k) :: t)

theorem first_ok (n : Nat) (l : List Sg) (h : okS l) : okS (first n l).2 ∧ bitsS l = (first n l).1 ++ bitsS (first n l).2 := by
  fun_induction first n l with
  | case1 l => exact ⟨h, rfl⟩
  | case2 n => exact ⟨h, rfl⟩
  | case3 n u t r ih =>
    rw [okS_cons] at h
    obtain ⟨i1, i2⟩ := ih h.2
    exact ⟨i1, by rw [bitsS_cons, i2, List.append_assoc]; rfl⟩
  | case4 n m v t k =>
    rw [okS_cons] at h
    exact ⟨okS_cons.2 ⟨RowFast.shr_lt h.1 (by omega), h.2⟩, cut_reg k m v (Nat.min_le_left ..) t⟩

/-- Does the round from the word `l` halt?  `n` pieces are read by the slow program to find the halt. -/
def halts (n : Nat) (l : List Sg) : Bool :=
  match feedH 1000000 x0 (first n l).1 with
  | some c =>
    let (d, T) := intern {} c
    (collect 1000000000 (go 1000000000 ⟨T, [.df d], 64, 0⟩ [] (ofPieces (cutUp (first n l).2))) []).isSome
  | none => false

theorem halts_ok {n : Nat} {l : List Sg} (hl : okS l) (h : halts n l = true) : Halts trans (At l) := by
  unfold halts at h
  split at h
  · rename_i c hc
    obtain ⟨f1, f2⟩ := first_ok n l hl
    generalize first n l = p at hc h f1 f2
    simp only at h
    have hs := intern_xs {} c
    generalize intern {} c = a at h hs
    rw [Option.isSome_iff_exists] at h
    obtain ⟨m, hm⟩ := h
    obtain ⟨u1, u2⟩ := cutUp_ok f1
    obtain ⟨o1, o2⟩ := ofPieces_ok u1
    have hi : IC [.df a.1] c := ⟨[], rfl, by simpa using hs.symm⟩
    obtain ⟨-, V, g1, -⟩ := (go_ok 1000000000 (s := ⟨a.2, [.df a.1], 64, 0⟩) (acc := []) hi (by simp [okS]) o1).2 (collect_ok _ hm).1
    rw [o2, u2] at g1
    have := feedH_ok _ hc _ _ g1 0 0 ⟨rfl, fun _ => rfl⟩ 0 blank fun _ => ⟨rfl, rfl⟩
    rw [At, ← place_start, f2, ← app_app]; exact this
  · cases h

/-- `n` rounds from the word `a`, and then one that halts. -/
def last (n k : Nat) (a : List Sg) : Bool :=
  okB a && match collect 1000000000 (iter n (ofPieces (cutUp a))) [] with
    | some l => okB l.flatten && halts k l.flatten
    | none => false

theorem last_ok {n k : Nat} {a : List Sg} (h : last n k a = true) : Halts trans (At a) := by
  unfold last at h
  rw [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  split at h2
  · rename_i l hl
    rw [Bool.and_eq_true] at h2
    obtain ⟨c1, m, c2, c3⟩ := collect_ok _ hl
    obtain ⟨u1, u2⟩ := cutUp_ok (okB_ok h1)
    obtain ⟨o1, o2⟩ := ofPieces_ok u1
    have j := (iter_ok n o1 c1).2
    rw [o2, u2, c3, ← show l = m by simpa using c2] at j
    exact j.halts (halts_ok (okB_ok h2.1) h2.2)
  · cases h2

theorem blank_halts (h : Halts trans (At [])) : HaltsFromBlank := Rch.halts (d := Start blank) ⟨1, rfl⟩ h

end H103399.Fast
