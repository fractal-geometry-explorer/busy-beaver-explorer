import Far
import TM.CommonWalk

/-!
# 1RB1LC_1LC0RD_0LE1LA_0RF1RA_1LA0LA_---0RB: the event map as a walk on one number

An event only looks at the last two binary digits of the blocks and at whether they are small.  So all blocks can be kept as `m n + b` with
one common number `n`, whose digits are read from the end (`TM/CommonWalk.lean`), and many events are made at once.  `evL` is `evT` on such
pairs; it stops where digits are missing.
-/

set_option autoImplicit false

namespace H134427.Walk

open TM TM.CommonWalk

/-- `arr` on pairs. -/
def arrL : SideL → SideL → Option (SideL × SideL)
  | l, [] => some (l, [(1, cst 3)])
  | l, (1, b) :: Z => if ge 2 b then (push1L b (push0L 1 l)).bind fun l => arrL l Z else none
  | l, (2, b) :: Z => some (l, (1, ⟨b.m, b.b + 3⟩) :: Z)
  | l, (g + 3, b) :: Z => some (l, (1, cst 3) :: (g + 1, b) :: Z)
  | _, _ => none

/-- `Y 1^a 0 1^c`, then the carrier. -/
def hop (Y : SideL) (a : L) (g : Nat) (c : L) (Z : SideL) : Option (SideL × SideL) :=
  (push1L a Y).bind fun l => (push1L c (push0L g l)).bind fun l => arrL l Z

/-- `evT` on pairs: the anchor `Y 1^m C> 0 1^c Z`. -/
def evL (Y : SideL) (m c : L) (Z : SideL) : Option (SideL × SideL) :=
  if hdL Y = some false then
    if m = cst 0 then
      (popL Y).bind fun p =>
      if hdL p = some true then
        match p with
        | (0, a) :: Y' =>
          if hdL Y' = some false ∧ a.m % 2 = 0 then
            if a.b % 2 = 0 then if ge 2 a ∧ ge 2 c then (popL Y').bind fun q => hop q a 1 c Z else none
            else (popL Y').map fun q => (q, (1, ⟨a.m, a.b + 1⟩) :: (1, c) :: Z)
          else none
        | _ => none
      else if hdL p = some false then
        if ge 3 c then (popL p).bind fun q => hop q (cst 1) 3 ⟨c.m, c.b - 3⟩ Z else none
      else none
    else if m = cst 1 then
      (popL Y).bind fun p =>
      if hdL p = some true then
        match p with
        | (0, a) :: Y' =>
          if hdL Y' = some false ∧ a.m % 2 = 0 then
            if a.b % 2 = 0 then if ge 2 a ∧ ge 2 c then (popL Y').bind fun q => hop q ⟨a.m, a.b + 1⟩ 1 c Z else none
            else (popL Y').map fun q => (q, (1, ⟨a.m, a.b + 2⟩) :: (1, c) :: Z)
          else none
        | _ => none
      else if hdL p = some false then
        if ge 2 c then (popL p).bind fun q => hop q (cst 1) 1 c Z else none
      else none
    else if ge 2 m ∧ m.m % 2 = 0 then
      if m.b % 2 = 1 then
        match Y with
        | [] => some ([(0, cst 1)], (1, add c ⟨3 * (m.m / 2), 3 * (m.b / 2)⟩ 0) :: Z)
        | y :: Y' => (popL (y :: Y')).bind fun p => (push1L ⟨m.m, m.b - 2⟩ p).map fun l => (l, (1, ⟨c.m, c.b + 3⟩) :: Z)
      else
        (popL Y).bind fun p =>
        (popL p).bind fun q =>
        if hdL p = some true ∨ hdL q = some true then some (p, (1, ⟨m.m, m.b - 1⟩) :: (2, c) :: Z)
        else if hdL p = some false ∧ hdL q = some false then
          (popL q).bind fun q =>
          if m = cst 2 then (push1L (cst 2) q).map fun l => (push0L 2 l, (1, ⟨c.m, c.b + 1⟩) :: Z)
          else if m.m % 4 = 0 then
            (push1L ⟨m.m / 4, m.b / 4⟩ q).bind fun l => (push1L (cst (m.b % 4)) (push0L 3 l)).map fun l =>
              (l, (1, add c ⟨3 * (m.m / 4), 3 * (m.b / 4)⟩ 0) :: Z)
          else none
        else none
    else none
  else none

def trL : SideL × SideL → Option (SideL × SideL)
  | ((0, m) :: Y, (1, c) :: Z) => evL Y m c Z
  | (Y, (1, c) :: Z) => evL Y (cst 0) c Z
  | _ => none

def M : Model (SideL × SideL) where
  tr := trL
  map g s := (s.1.map fun p => (p.1, g p.2), s.2.map fun p => (p.1, g p.2))
  all g s := s.1.all (fun p => g p.2) && s.2.all (fun p => g p.2)
  least s := s.2.foldl (fun w p => low w p.2) (s.1.foldl (fun w p => low w p.2) (cst 0))

/-! ## The pairs follow the map -/

theorem hd_eq : ∀ s : Side, H134427.hd s = CommonWalk.hd s
  | [] => rfl
  | (_ + 1, _) :: _ => rfl
  | (0, _ + 1) :: _ => rfl
  | (0, 0) :: s => hd_eq s

theorem pop_eq : ∀ s : Side, H134427.pop s = CommonWalk.pop s
  | [] => rfl
  | (_ + 1, _) :: _ => rfl
  | (0, _ + 2) :: _ => rfl
  | (0, 1) :: _ => rfl
  | (0, 0) :: s => pop_eq s

theorem push1_eq (n : Nat) : ∀ s : Side, H134427.push1s n s = CommonWalk.push1s n s
  | [] => rfl
  | (_ + 1, _) :: _ => rfl
  | (0, _) :: _ => rfl

theorem push0_eq (n : Nat) : ∀ s : Side, H134427.push0s n s = CommonWalk.push0s n s
  | [] => rfl
  | _ :: _ => rfl

theorem dec_eq : ∀ s : Side, H134427.dec s = CommonWalk.dec s
  | [] => rfl
  | (g, b) :: s => by show rep g [false] (rep b [true] (H134427.dec s)) = _; rw [dec_eq s]; rfl

/-- The state behind a pair of sides. -/
def Is (n : Nat) (s : SideL × SideL) (f : RS) : Prop := Each n s.1 f.l ∧ Each n s.2 f.r ∧ f.q = .C

variable {n : Nat} {s : SideL × SideL}

theorem hdF (hn : 2 ^ 27 ≤ n) {l : SideL} {x : Side} (e : Each n l x) {b : Bool} (h : hdL l = some b) : H134427.hd x = b := by
  rw [hd_eq]; exact hd_ok hn e h

theorem popF (hn : 2 ^ 27 ≤ n) {l l' : SideL} {x : Side} (e : Each n l x) (h : popL l = some l') : Each n l' (H134427.pop x) := by
  rw [pop_eq]; exact pop_ok hn e h

theorem push1F (hn : 2 ^ 27 ≤ n) {l l' : SideL} {x : Side} (e : Each n l x) {w : L} {k : Nat} (hw : V n w k) (h : push1L w l = some l') :
    Each n l' (H134427.push1s k x) := by
  rw [push1_eq]; exact push1_ok hn e hw h

theorem push0F (k : Nat) {l : SideL} {x : Side} (e : Each n l x) : Each n (push0L k l) (H134427.push0s k x) := by
  rw [push0_eq]; exact push0_ok k e

theorem arr_ok (hn : 2 ^ 27 ≤ n) : ∀ (Z l : SideL) (z x : Side), Each n Z z → Each n l x → arrL l Z = some s → ∃ f, arr x z = some f ∧ Is n s f := by
  intro Z
  induction Z with
  | nil => intro l z x hz hl h; cases hz; cases h; exact ⟨_, rfl, hl, .cons (v_cst.mpr rfl) .nil, rfl⟩
  | cons p Z ih =>
    intro l z x hz hl h
    cases hz with
    | @cons g b y _ zs v hz =>
    match g with
    | 0 => cases h
    | 1 =>
      simp only [arrL] at h
      split at h
      case isFalse => cases h
      next hb =>
      obtain ⟨l', h1, h2⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨k, rfl⟩ : ∃ k, y = k + 2 := ⟨y - 2, by have := ge_ok hn (by omega) v hb; omega⟩
      exact ih l' zs _ hz (push1F hn (push0F 1 hl) v h1) h2
    | 2 => cases h; exact ⟨_, rfl, hl, .cons (by unfold V at *; push_cast; omega) hz, rfl⟩
    | g + 3 => cases h; exact ⟨_, rfl, hl, .cons (v_cst.mpr rfl) (.cons v hz), rfl⟩

theorem hop_ok (hn : 2 ^ 27 ≤ n) {Y Z : SideL} {y z : Side} {a c : L} {a' c' g : Nat} (hY : Each n Y y) (hZ : Each n Z z) (ha : V n a a')
    (hc : V n c c') (h : hop Y a g c Z = some s) :
    ∃ f, arr (H134427.push1s c' (H134427.push0s g (H134427.push1s a' y))) z = some f ∧ Is n s f := by
  obtain ⟨l, h1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨l', h2, h⟩ := Option.bind_eq_some_iff.mp h
  exact arr_ok hn _ _ _ _ hZ (push1F hn (push0F g (push1F hn hY ha h1)) hc h2) h

theorem not_true {b : Bool} (h : b = false) : ¬ b = true := by simp [h]

theorem two_of {m : L} (v : ((2 : Nat) : Int) = m.m * n + m.b) (hg : ge 2 m = true) (hn : 2 ^ 27 ≤ n) : m = cst 2 := by
  simp only [ge, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hg
  rcases hg with hg | hg
  · obtain ⟨m, b⟩ := m
    simp only at hg v
    obtain ⟨rfl, -⟩ := hg
    simp at v
    unfold cst; rw [← v]
  · have := big_ge hn v hg; omega

theorem ev_ok (hn : 2 ^ 27 ≤ n) {Y Z : SideL} {y z : Side} {m c : L} {m' c' : Nat} (hY : Each n Y y) (hZ : Each n Z z) (vm : V n m m')
    (vc : V n c c') (h : evL Y m c Z = some s) : ∃ f, evT y m' c' z = some f ∧ Is n s f := by
  have c1 : V n (cst 1) 1 := v_cst.mpr rfl
  unfold evL at h
  unfold evT
  split at h
  case isFalse => cases h
  next h0 =>
  rw [ite_eq_right (not_true (hdF hn hY h0))]
  split at h
  · next h1 =>
    have := v_k (k := 0) vm h1
    subst this
    rw [ite_eq_left rfl]
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    have ep := popF hn hY hp
    split at h
    · next h2 =>
      rw [ite_eq_left (hdF hn ep h2)]
      split at h
      case h_2 => cases h
      next a Y' =>
      generalize H134427.pop y = w at *
      cases ep with
      | @cons _ _ a' _ ys va eY =>
      simp only
      split at h
      case isFalse => cases h
      next h3 =>
      have ha := (v_two va h3.2).1
      rw [ite_eq_right (not_true (hdF hn eY h3.1))]
      split at h
      · next h4 =>
        split at h
        case isFalse => cases h
        next h5 =>
        obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
        rw [ite_eq_left (by omega), ite_eq_left ⟨ge_ok hn (by omega) va h5.1, ge_ok hn (by omega) vc h5.2⟩]
        exact hop_ok hn (popF hn eY hq) hZ va vc h
      · next h4 =>
        obtain ⟨q, hq, h⟩ := Option.map_eq_some_iff.mp h
        cases h
        rw [ite_eq_right (by omega)]
        exact ⟨_, rfl, popF hn eY hq, .cons (by unfold V at *; push_cast; omega) (.cons vc hZ), rfl⟩
    split at h
    · next h2 =>
      rw [ite_eq_right (not_true (hdF hn ep h2))]
      split at h
      case isFalse => cases h
      next h5 =>
      obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
      have hc := ge_ok hn (by omega) vc h5
      rw [ite_eq_left hc]
      exact hop_ok hn (popF hn ep hq) hZ c1 (v_sub vc 3 hc) h
    · cases h
  split at h
  · next h1 =>
    have := v_k (k := 1) vm h1
    subst this
    rw [ite_eq_right (by decide), ite_eq_left rfl]
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    have ep := popF hn hY hp
    split at h
    · next h2 =>
      rw [ite_eq_left (hdF hn ep h2)]
      split at h
      case h_2 => cases h
      next a Y' =>
      generalize H134427.pop y = w at *
      cases ep with
      | @cons _ _ a' _ ys va eY =>
      simp only
      split at h
      case isFalse => cases h
      next h3 =>
      have ha := (v_two va h3.2).1
      rw [ite_eq_right (not_true (hdF hn eY h3.1))]
      split at h
      · next h4 =>
        split at h
        case isFalse => cases h
        next h5 =>
        obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
        rw [ite_eq_left (by omega), ite_eq_left ⟨ge_ok hn (by omega) va h5.1, ge_ok hn (by omega) vc h5.2⟩]
        exact hop_ok hn (popF hn eY hq) hZ (by unfold V at *; push_cast; omega) vc h
      · next h4 =>
        obtain ⟨q, hq, h⟩ := Option.map_eq_some_iff.mp h
        cases h
        rw [ite_eq_right (by omega)]
        exact ⟨_, rfl, popF hn eY hq, .cons (by unfold V at *; push_cast; omega) (.cons vc hZ), rfl⟩
    split at h
    · next h2 =>
      rw [ite_eq_right (not_true (hdF hn ep h2))]
      split at h
      case isFalse => cases h
      next h5 =>
      obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
      rw [ite_eq_left (ge_ok hn (by omega) vc h5)]
      exact hop_ok hn (popF hn ep hq) hZ c1 vc h
    · cases h
  split at h
  case isFalse => cases h
  next h2 =>
  have hm := ge_ok hn (by omega) vm h2.1
  have h3 := v_two vm h2.2
  rw [ite_eq_right (show ¬ m' = 0 by omega), ite_eq_right (show ¬ m' = 1 by omega)]
  split at h
  · next h4 =>
    rw [ite_eq_left (show m' % 2 = 1 by omega)]
    split at h
    · cases h; cases hY
      exact ⟨_, rfl, .cons c1 .nil, .cons (v_add vc (v_mul h3.2 3) 0) hZ, rfl⟩
    · obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨l, hl, h⟩ := Option.map_eq_some_iff.mp h
      cases h
      have ep := popF hn hY hp
      cases hY
      exact ⟨_, rfl, push1F hn ep (v_sub vm 2 hm) hl, .cons (by unfold V at *; push_cast; omega) hZ, rfl⟩
  · next h4 =>
    rw [ite_eq_right (show ¬ m' % 2 = 1 by omega)]
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    have ep := popF hn hY hp
    obtain ⟨p', hp', h⟩ := Option.bind_eq_some_iff.mp h
    have ep' := popF hn ep hp'
    split at h
    · next h5 =>
      cases h
      rw [ite_eq_left (h5.imp (hdF hn ep) (hdF hn ep'))]
      exact ⟨_, rfl, ep, .cons (v_sub vm 1 (by omega)) (.cons vc hZ), rfl⟩
    split at h
    · next h5 =>
      rw [ite_eq_right (by have h1 := hdF hn ep h5.1; have h2 := hdF hn ep' h5.2; simp [h1, h2])]
      obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
      have eq := popF hn ep' hq
      split at h
      · next h6 =>
        obtain ⟨l, hl, h⟩ := Option.map_eq_some_iff.mp h
        cases h
        have := v_k (k := 2) vm h6
        subst this
        rw [ite_eq_left rfl]
        exact ⟨_, rfl, push0F 2 (push1F hn eq (v_cst.mpr rfl) hl), .cons (by unfold V at *; push_cast; omega) hZ, rfl⟩
      next h6 =>
      split at h
      case isFalse => cases h
      next h7 =>
      have h8 := v_four vm h7
      obtain ⟨l, hl, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨l', hl', h⟩ := Option.map_eq_some_iff.mp h
      cases h
      rw [ite_eq_right (by intro e; subst e; unfold V at vm; exact h6 (two_of vm h2.1 hn))]
      exact ⟨_, rfl, push1F hn (push0F 3 (push1F hn eq h8.2 hl)) (v_cst.mpr h8.1) hl', .cons (v_add vc (v_mul h8.2 3) 0) hZ, rfl⟩
    · cases h

theorem laws : Laws M Is fun f g => Reaches (cfg f) (cfg g) where
  map_is := by
    intro n n' g k s f hg hi hk
    simp only [M, Bool.and_eq_true] at hk
    exact ⟨hi.1.map hg hk.1, hi.2.1.map hg hk.2, hi.2.2⟩
  all_true s := by simp [M]
  tr_ok := by
    intro n s s' f hn hi ht
    obtain ⟨x, q, z⟩ := f
    obtain ⟨hl, hr, hq⟩ := hi
    simp only at hl hr hq
    subst hq
    suffices ∃ f', event ⟨x, .C, z⟩ = some f' ∧ Is n s' f' by
      obtain ⟨f', h1, h2⟩ := this
      exact ⟨f', (event_sem _ _ h1).reaches, h2⟩
    simp only [M] at ht
    unfold trL at ht
    split at ht
    · cases hl with
      | cons vm hY =>
      cases hr with
      | cons vc hZ => exact ev_ok hn hY hZ vm vc ht
    · next h0 =>
      cases hr with
      | cons vc hZ =>
      obtain ⟨f', h1, h2⟩ := ev_ok hn hl hZ (v_cst.mpr rfl : V n (cst 0) 0) vc ht
      refine ⟨f', ?_, h2⟩
      cases hl with
      | nil => exact h1
      | @cons g _ _ _ _ v e =>
        cases g with
        | zero => simp at h0
        | succ g => exact h1
    · cases ht

/-- The largest block is the number. -/
def lift (f : RS) : (SideL × SideL) × Nat :=
  let N := top f.l (top f.r 0)
  ((f.l.map fun p => (p.1, symb N p.2), f.r.map fun p => (p.1, symb N p.2)), N)

/-- `m` events one by one, then jumps until the unread number has more than `B` binary digits; some block is then longer than `10^e`. -/
def far (e B m f : Nat) : Bool := match evOrbit first m with
  | some ⟨l, .C, r⟩ => match FallWalk.run (walk M) B f (.go (lift ⟨l, .C, r⟩).1) (lift ⟨l, .C, r⟩).2 with
    | none => false
    | some (s, n) => above (10 ^ e) n s.st.1 || above (10 ^ e) n s.st.2
  | _ => false

/-- **Bounded run.** If `far e B m f` evaluates to `true`, the machine does not halt in its first `10^e` steps. -/
theorem far_sound {e B m f : Nat} (h : far e B m f = true) : ∀ t, t ≤ 10 ^ e → ∃ c, steps t init = some c := by
  unfold far at h
  split at h
  case h_2 => cases h
  next l r h0 =>
  split at h
  · cases h
  next s n hw =>
  have hR := rule laws (A := fun f => Reaches init (cfg f)) (fun _ _ h1 h2 => h1.trans h2)
  obtain ⟨⟨f', hi, t, ht⟩, -⟩ := FallWalk.run_sound mul_pos hR B f _ _ _ _ hw
    ⟨⟨l, .C, r⟩, ⟨symb_all _ _, symb_all _ _, rfl⟩, blank_first.trans (evOrbit_reaches m first _ h0)⟩
  obtain ⟨hl, hr, -⟩ := hi
  have : 10 ^ e ≤ t := by
    rcases Bool.or_eq_true _ _ |>.mp h with h | h
    · obtain ⟨i, h1, h2⟩ := above_far hl h
      exact Nat.le_trans h1 (TM.PowSieve.time_ge ht (.inl (by show H134427.dec f'.l i = true; rw [dec_eq]; exact h2)))
    · obtain ⟨i, h1, h2⟩ := above_far hr h
      exact Nat.le_trans h1 (TM.PowSieve.time_ge ht (.inr (by show H134427.dec f'.r i = true; rw [dec_eq]; exact h2)))
  exact TM.PowSieve.runs_to fun _ => ⟨t, _, this, ht⟩

end H134427.Walk

#print axioms H134427.Walk.far_sound
