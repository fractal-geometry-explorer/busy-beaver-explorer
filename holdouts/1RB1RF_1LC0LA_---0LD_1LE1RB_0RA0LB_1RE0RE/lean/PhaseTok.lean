/-! The token rules of 1RB1RF_1LC0LA_---0LD_1LE1RB_0RA0LB_1RE0RE (DeepMind's proved rules) as a function,
and the counter cycles inside a phase. Lists are written nearest the head first. -/
namespace Phase
inductive T | z | o | t | h | f deriving DecidableEq, Repr
inductive Md | R | A | B deriving DecidableEq, Repr
open T Md
abbrev W := List T
structure C where
  m : Md
  l : W
  r : W
def up : T → Option T | z => some o | o => some t | t => some h | _ => none
def step : C → Option C
  | ⟨R, l, []⟩ => some ⟨B, l, [o, o]⟩
  | ⟨R, z :: l, z :: o :: r⟩ => some ⟨R, z :: t :: l, r⟩
  | ⟨R, z :: l, z :: z :: o :: r⟩ => some ⟨B, o :: l, t :: r⟩
  | ⟨R, l, [o]⟩ => some ⟨B, z :: l, []⟩
  | ⟨R, l, o :: b :: r⟩ => (up b).map fun b' => ⟨B, z :: l, b' :: r⟩
  | ⟨R, l, t :: r⟩ => some ⟨R, z :: o :: l, r⟩
  | ⟨R, l, [h]⟩ => some ⟨A, z :: o :: l, []⟩
  | ⟨R, l, h :: b :: r⟩ => (up b).map fun b' => ⟨A, z :: o :: l, b' :: r⟩
  | ⟨R, l, f :: r⟩ => some ⟨B, l, o :: o :: z :: r⟩
  | ⟨A, z :: l, r⟩ => some ⟨R, z :: l, r⟩
  | ⟨A, [], t :: r⟩ => some ⟨R, [z], o :: o :: r⟩
  | ⟨A, t :: l, t :: r⟩ => some ⟨B, l, o :: o :: o :: r⟩
  | ⟨A, [o, z], t :: r⟩ => some ⟨R, [z], o :: z :: z :: o :: r⟩
  | ⟨A, o :: z :: o :: l, t :: r⟩ => some ⟨B, l, o :: o :: z :: z :: o :: r⟩
  | ⟨A, o :: z :: t :: l, t :: r⟩ => some ⟨R, z :: o :: l, o :: z :: z :: o :: r⟩
  | ⟨A, o :: o :: l, t :: r⟩ => some ⟨B, l, o :: o :: z :: o :: r⟩
  | ⟨A, o :: t :: l, t :: r⟩ => some ⟨R, z :: o :: l, o :: z :: o :: r⟩
  | ⟨B, z :: l, []⟩ => some ⟨A, l, []⟩
  | ⟨B, z :: l, o :: r⟩ => some ⟨A, l, t :: r⟩
  | ⟨B, z :: l, t :: r⟩ => some ⟨A, l, h :: r⟩
  | ⟨B, z :: l, h :: r⟩ => some ⟨A, l, f :: r⟩
  | ⟨B, [o, z], r⟩ => some ⟨R, [z], o :: z :: r⟩
  | ⟨B, o :: z :: o :: l, r⟩ => some ⟨B, l, o :: o :: z :: r⟩
  | ⟨B, o :: z :: t :: l, r⟩ => some ⟨R, z :: o :: l, o :: z :: r⟩
  | ⟨B, o :: o :: l, r⟩ => some ⟨B, l, o :: o :: r⟩
  | ⟨B, o :: t :: l, r⟩ => some ⟨R, z :: o :: l, o :: r⟩
  | _ => none
def it : Nat → C → Option C | 0, c => some c | n+1, c => (step c).bind (it n)
def To (a b : C) : Prop := ∃ n, it n a = some b
theorem it_add (m n) (a : C) : it (m+n) a = (it m a).bind (it n) := by
  induction m generalizing a with
  | zero => simp [it]
  | succ m ih => rw [Nat.succ_add]; simp only [it]; cases step a <;> simp [ih]
theorem To.trans {a b c} (h : To a b) (g : To b c) : To a c := by
  obtain ⟨m, h⟩ := h; obtain ⟨n, g⟩ := g; exact ⟨m+n, by rw [it_add, h]; exact g⟩
theorem To.refl (a) : To a a := ⟨0, rfl⟩
/-- `(w)^n l` -/
def rep (w : W) : Nat → W → W | 0, l => l | n+1, l => w ++ rep w n l
theorem rep_comm (w n l) : rep w n (w ++ l) = w ++ rep w n l := by
  induction n with | zero => rfl | succ n ih => simp [rep, ih]
theorem rep_add (w m n l) : rep w (m+n) l = rep w m (rep w n l) := by
  induction m with | zero => simp [rep] | succ m ih => rw [Nat.succ_add]; simp [rep, ih]
abbrev a := rep [o, z, t]      -- A^n = (102)^n
abbrev b := rep [o, z]         -- B^n = (10)^n
abbrev u := rep [z, z, o, o]   -- U^n, nearest first
/-- sweep over B^(2n) in mode B -/
theorem sweepB (n l r) : To ⟨B, z :: b (2*n) l, o :: o :: r⟩ ⟨B, z :: l, o :: o :: u n r⟩ := by
  induction n generalizing r with
  | zero => exact .refl _
  | succ n ih =>
    have h : To ⟨B, z :: b (2*(n+1)) l, o :: o :: r⟩ ⟨B, z :: b (2*n) l, o :: o :: z :: z :: o :: o :: r⟩ := by
      rw [show 2*(n+1) = 2*n+1+1 by omega]
      show To ⟨B, z :: o :: z :: o :: z :: b (2*n) l, _⟩ _
      exact ⟨2, rfl⟩
    have g := ih (z :: z :: o :: o :: r)
    rw [show u n (z :: z :: o :: o :: r) = u (n+1) r from rep_comm [z,z,o,o] n r] at g
    exact h.trans g
macro "go" : tactic => `(tactic| first | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩ | exact ⟨6, rfl⟩ | exact ⟨7, rfl⟩ | exact ⟨8, rfl⟩ | exact ⟨9, rfl⟩ | exact ⟨10, rfl⟩ | exact ⟨11, rfl⟩ | exact ⟨12, rfl⟩ | exact ⟨13, rfl⟩ | exact ⟨14, rfl⟩ | exact ⟨15, rfl⟩ | exact ⟨16, rfl⟩ | exact ⟨17, rfl⟩ | exact ⟨18, rfl⟩ | exact ⟨19, rfl⟩ | exact ⟨20, rfl⟩ | exact ⟨21, rfl⟩ | exact ⟨22, rfl⟩ | exact ⟨23, rfl⟩ | exact ⟨24, rfl⟩ | exact ⟨25, rfl⟩ | exact ⟨26, rfl⟩ | exact ⟨27, rfl⟩ | exact ⟨28, rfl⟩ | exact ⟨29, rfl⟩ | exact ⟨30, rfl⟩ | exact ⟨31, rfl⟩ | exact ⟨32, rfl⟩ | exact ⟨33, rfl⟩ | exact ⟨34, rfl⟩ | exact ⟨35, rfl⟩ | exact ⟨36, rfl⟩ | exact ⟨37, rfl⟩ | exact ⟨38, rfl⟩ | exact ⟨39, rfl⟩ | exact ⟨40, rfl⟩)
theorem b_two (n l) : b (2*(n+1)) l = o :: z :: o :: z :: b (2*n) l := by
  rw [show 2*(n+1) = 2*n+1+1 by omega]; rfl
theorem b_two' (n l) : b (2*n) (o :: z :: o :: z :: l) = b (2*(n+1)) l := by
  rw [show 2*(n+1) = 2*n+2 by omega, b, rep_add]; rfl
theorem u_one' (n r) : u n (z :: z :: o :: o :: r) = u (n+1) r := rep_comm [z,z,o,o] n r
/-- coming back over U^n in mode R: `T0 U^n | 0 X` becomes `T0 | 0 B^(2n) X` -/
theorem backR (n l r) : To ⟨R, z :: l, o :: z :: o :: o :: u n r⟩ ⟨R, z :: b (2*n) l, o :: z :: o :: o :: r⟩ := by
  induction n generalizing l with
  | zero => exact .refl _
  | succ n ih =>
    have h : To ⟨R, z :: l, o :: z :: o :: o :: u (n+1) r⟩ ⟨R, z :: o :: z :: o :: z :: l, o :: z :: o :: o :: u n r⟩ := by
      show To ⟨R, z :: l, o :: z :: o :: o :: z :: z :: o :: o :: u n r⟩ _
      go
    have g := ih (o :: z :: o :: z :: l)
    rw [b_two'] at g; exact h.trans g
/-- the state between two inner cycles: `U^p | 0 B^N 1 X` in mode R -/
def V (N p : Nat) (X S : W) : C := ⟨R, z :: b N (o :: X), u p S⟩
/-- a visit with N even sweeps the counter back into U's -/
theorem inD (m p X S) : To (V (2*(m+1)) (p+1) X S) ⟨B, X, o :: o :: u (m+1) (t :: o :: u p S)⟩ := by
  have h : To (V (2*(m+1)) (p+1) X S) ⟨B, z :: b (2*m) (o :: z :: o :: X), o :: o :: t :: o :: u p S⟩ := by
    unfold V; rw [show 2*(m+1) = 2*m+1+1 by omega]
    show To ⟨R, z :: o :: z :: b (2*m+1) (o :: X), z :: z :: o :: o :: u p S⟩ _
    have : b (2*m+1) (o :: X) = b (2*m) (o :: z :: o :: X) := by rw [b, rep_add]; rfl
    rw [this]; go
  refine (h.trans (sweepB m _ _)).trans ?_
  show To _ ⟨B, X, o :: o :: z :: z :: o :: o :: u m (t :: o :: u p S)⟩
  go
theorem inH (m p X S) : To (V (2*m+1) (p+1) X S) ⟨B, z :: o :: X, o :: o :: u m (t :: o :: u p S)⟩ := by
  have h : To (V (2*m+1) (p+1) X S) ⟨B, z :: b (2*m) (o :: X), o :: o :: t :: o :: u p S⟩ := by
    show To ⟨R, z :: o :: z :: b (2*m) (o :: X), z :: z :: o :: o :: u p S⟩ _
    go
  exact h.trans (sweepB m _ _)
/-- mode D: one word A against one U of the outer counter, the counter grows by 2 -/
theorem cycD (m p k X S) : To (V (2*(m+1)) (p+1) (a (k+1) X) S) (V (2*(m+3)) p (a k X) S) := by
  refine (inD m p _ S).trans ?_
  have h : To ⟨B, a (k+1) X, o :: o :: u (m+1) (t :: o :: u p S)⟩ ⟨R, z :: o :: a k X, o :: z :: o :: o :: u (m+1) (t :: o :: u p S)⟩ := by
    show To ⟨B, o :: z :: t :: a k X, _⟩ _
    go
  refine (h.trans (backR _ _ _)).trans ?_
  show To _ ⟨R, z :: b (2*(m+3)) (o :: a k X), u p S⟩
  rw [show 2*(m+3) = 2*(m+1+1+1) by omega, b_two, b_two]; go
/-- mode H: two words A against one U, the counter grows by 3 -/
theorem cycH (m p k X S) : To (V (2*m+1) (p+1) (a (k+2) X) S) (V (2*(m+3)+1) p (a k X) S) := by
  refine (inH m p _ S).trans ?_
  have h : To ⟨B, z :: o :: a (k+2) X, o :: o :: u m (t :: o :: u p S)⟩
      ⟨R, z :: o :: z :: o :: z :: o :: z :: o :: a k X, o :: z :: o :: o :: u m (t :: o :: u p S)⟩ := by
    show To ⟨B, z :: o :: o :: z :: t :: o :: z :: t :: a k X, _⟩ _
    go
  refine (h.trans (backR _ _ _)).trans ?_
  show To _ ⟨R, z :: b (2*(m+3)+1) (o :: a k X), u p S⟩
  have e : b (2*m) (o :: z :: o :: z :: o :: z :: o :: a k X) = b (2*(m+1)+1) (o :: a k X) := by
    rw [show 2*(m+1)+1 = 2*m+3 by omega, b, rep_add]; rfl
  rw [e, show 2*(m+3)+1 = 2*(m+1)+1+1+1+1+1 by omega]
  show To _ ⟨R, z :: o :: z :: o :: z :: o :: z :: o :: z :: b (2*(m+1)+1) (o :: a k X), _⟩
  go
/-- many cycles at once -/
theorem cycsD (j m p k X S) : To (V (2*(m+1)) (p+j) (a (k+j) X) S) (V (2*(m+1+2*j)) p (a k X) S) := by
  induction j generalizing m with
  | zero => exact .refl _
  | succ j ih =>
    have := (cycD m (p+j) (k+j) X S).trans (ih (m+2))
    rw [show m+1+2*(j+1) = m+2+1+2*j by omega]; exact this
theorem cycsH (j m p k X S) : To (V (2*m+1) (p+j) (a (k+2*j) X) S) (V (2*(m+3*j)+1) p (a k X) S) := by
  induction j generalizing m with
  | zero => exact .refl _
  | succ j ih =>
    have := (cycH m (p+j) (k+2*j) X S).trans (ih (m+3))
    rw [show m+3*(j+1) = m+3+3*j by omega]; exact this
/-! ### Entering the next block. `r` is the rest of the stack: a new counter is put in front of it. -/
theorem b_odd (q l) : b (2*q+1) l = b (2*q) (o :: z :: l) := by rw [b, rep_add]; rfl
theorem bback (j i l) : b (2*j) (b i l) = b (2*j+i) l := (rep_add _ _ _ _).symm
theorem ahead (k X) : a (k+1) X = o :: z :: t :: a k X := rfl
/-- fresh counter, mode D -/
theorem freshD (j k Z r) : To ⟨B, a (k+1) Z, o :: o :: u j (z :: o :: o :: r)⟩ ⟨R, z :: b (2*j+4) (o :: a k Z), r⟩ := by
  have h : To ⟨B, a (k+1) Z, o :: o :: u j (z :: o :: o :: r)⟩ ⟨R, z :: o :: a k Z, o :: z :: o :: o :: u j (z :: o :: o :: r)⟩ := by
    rw [ahead]; go
  refine (h.trans (backR _ _ _)).trans ?_
  rw [show 2*j+4 = 2*j+1+1+1+1 by omega]
  show To _ ⟨R, z :: o :: z :: o :: z :: o :: z :: o :: z :: b (2*j) (o :: a k Z), r⟩
  go
/-- fresh counter, mode H -/
theorem freshH (j k Z r) : To ⟨B, z :: o :: a (k+2) Z, o :: o :: u j (z :: o :: o :: r)⟩ ⟨R, z :: b (2*j+7) (o :: a k Z), r⟩ := by
  have h : To ⟨B, z :: o :: a (k+2) Z, o :: o :: u j (z :: o :: o :: r)⟩
      ⟨R, z :: b 3 (o :: a k Z), o :: z :: o :: o :: u j (z :: o :: o :: r)⟩ := by
    rw [ahead, ahead]; show To _ ⟨R, z :: o :: z :: o :: z :: o :: z :: o :: a k Z, _⟩; go
  refine (h.trans (backR _ _ _)).trans ?_
  rw [bback, show 2*j+7 = 2*j+3+1+1+1+1 by omega]
  show To _ ⟨R, z :: o :: z :: o :: z :: o :: z :: o :: z :: b (2*j+3) (o :: a k Z), r⟩
  go
/-- mode H with one word A left over (carry 1): the next counter starts on top of `o o z o o r` ... -/
theorem carryIn (X r) : To ⟨B, z :: o :: a 1 X, o :: o :: r⟩ ⟨B, X, o :: o :: o :: o :: z :: o :: o :: r⟩ := by
  show To ⟨B, z :: o :: o :: z :: t :: X, _⟩ _; go
/-- ... and gains 3 B's when it comes back -/
theorem carryOut (n W r) : To ⟨R, z :: b n W, o :: o :: z :: o :: o :: r⟩ ⟨R, z :: b (n+3) W, r⟩ := by
  show To _ ⟨R, z :: o :: z :: o :: z :: o :: z :: b n W, r⟩; go
/-- after `G n`: sweep over the separator -/
theorem sepEven (q Y r) : To ⟨B, z :: b (2*q) (o :: Y), o :: o :: r⟩ ⟨B, z :: o :: Y, o :: o :: u q r⟩ := sweepB _ _ _
theorem sepOdd (q Y r) : To ⟨B, z :: b (2*q+1) (o :: Y), o :: o :: r⟩ ⟨B, Y, o :: o :: u (q+1) r⟩ := by
  rw [b_odd]; refine (sweepB _ _ _).trans ?_
  show To _ ⟨B, Y, o :: o :: z :: z :: o :: o :: u q r⟩
  show To ⟨B, z :: o :: z :: o :: Y, _⟩ _; go
/-- mode D, separator B^(2c+1), b odd: mode D -/
theorem sepD1 (c k Z r) : To ⟨B, b (2*c+1) (o :: a (k+1) Z), o :: o :: r⟩ ⟨R, z :: b (2*c+4) (o :: a k Z), r⟩ := by
  cases c with
  | zero =>
    have h : To ⟨B, b 1 (o :: a (k+1) Z), o :: o :: r⟩ ⟨B, a (k+1) Z, o :: o :: u 0 (z :: o :: o :: r)⟩ := by
      show To ⟨B, o :: z :: o :: a (k+1) Z, _⟩ _; go
    exact h.trans (freshD 0 _ _ _)
  | succ c =>
    have h : To ⟨B, b (2*(c+1)+1) (o :: a (k+1) Z), o :: o :: r⟩ ⟨B, z :: b (2*c+1) (o :: a (k+1) Z), o :: o :: z :: o :: o :: r⟩ := by
      rw [show 2*(c+1)+1 = 2*c+1+1+1 by omega]
      show To ⟨B, o :: z :: o :: z :: b (2*c+1) (o :: a (k+1) Z), _⟩ _; go
    exact (h.trans (sepOdd _ _ _)).trans (freshD (c+1) _ _ _)
/-- mode D, separator B^(2c+2): mode H -/
theorem sepD0 (c k Z r) : To ⟨B, b (2*c+2) (o :: a (k+2) Z), o :: o :: r⟩ ⟨R, z :: b (2*c+7) (o :: a k Z), r⟩ := by
  have h : To ⟨B, b (2*c+2) (o :: a (k+2) Z), o :: o :: r⟩ ⟨B, z :: b (2*c) (o :: a (k+2) Z), o :: o :: z :: o :: o :: r⟩ := by
    show To ⟨B, o :: z :: o :: z :: b (2*c) (o :: a (k+2) Z), _⟩ _; go
  exact (h.trans (sepEven _ _ _)).trans (freshH c _ _ _)
/-- mode H without carry, separator B^(n+1): the same with one B less -/
theorem sepH (n Y r) : To ⟨B, z :: o :: b (n+1) (o :: Y), o :: o :: r⟩ ⟨B, z :: b n (o :: Y), o :: o :: z :: o :: o :: r⟩ := by
  cases n with
  | zero => show To ⟨B, z :: o :: o :: z :: o :: Y, _⟩ ⟨B, z :: o :: Y, _⟩; go
  | succ n => show To ⟨B, z :: o :: o :: z :: o :: z :: b n (o :: Y), _⟩ ⟨B, z :: o :: z :: b n (o :: Y), _⟩; go
theorem sepH1 (c k Z r) : To ⟨B, z :: o :: b (2*c+1) (o :: a (k+2) Z), o :: o :: r⟩ ⟨R, z :: b (2*c+7) (o :: a k Z), r⟩ :=
  ((sepH _ _ _).trans (sepEven _ _ _)).trans (freshH c _ _ _)
theorem sepH0 (c k Z r) : To ⟨B, z :: o :: b (2*c+2) (o :: a (k+1) Z), o :: o :: r⟩ ⟨R, z :: b (2*c+6) (o :: a k Z), r⟩ :=
  ((sepH _ _ _).trans (sepOdd _ _ _)).trans (freshD (c+1) _ _ _)
/-- mode H, carry 1: separator odd stays in H, separator even goes to D -/
theorem sepC1 (c k Z r) : To ⟨B, z :: o :: a 1 (b (2*c+1) (o :: a (k+1) Z)), o :: o :: r⟩ ⟨R, z :: b (2*c+7) (o :: a k Z), r⟩ :=
  ((carryIn _ _).trans (sepD1 c k Z _)).trans (carryOut _ _ _)
theorem sepC0 (c k Z r) : To ⟨B, z :: o :: a 1 (b (2*c+2) (o :: a (k+2) Z)), o :: o :: r⟩ ⟨R, z :: b (2*c+10) (o :: a k Z), r⟩ :=
  ((carryIn _ _).trans (sepD0 c k Z _)).trans (carryOut _ _ _)
/-! ### The way back: every counter is written out as a block -/
theorem aback (n X) : a n (o :: z :: t :: X) = a (n+1) X := rep_comm [o, z, t] n X
theorem writeA (p X s) : To ⟨R, z :: t :: X, o :: u p s⟩ ⟨R, z :: t :: a p X, o :: s⟩ := by
  induction p generalizing X with
  | zero => exact .refl _
  | succ p ih =>
    have h : To ⟨R, z :: t :: X, o :: u (p+1) s⟩ ⟨R, z :: t :: o :: z :: t :: X, o :: u p s⟩ := by
      show To ⟨R, z :: t :: X, o :: z :: z :: o :: o :: u p s⟩ _
      go
    have g := ih (o :: z :: t :: X); rw [aback] at g; exact h.trans g
/-- a counter p+1 becomes a block A^p, and the counter outside it pays 1 -/
theorem back (p q X r) : To ⟨R, z :: t :: X, o :: u (p+1) (t :: o :: u (q+1) r)⟩
    ⟨R, z :: t :: b 5 (o :: a p X), o :: u q r⟩ := by
  refine (writeA _ _ _).trans ?_
  show To ⟨R, z :: t :: o :: z :: t :: a p X, o :: t :: o :: z :: z :: o :: o :: u q r⟩
    ⟨R, z :: t :: o :: z :: o :: z :: o :: z :: o :: z :: o :: z :: o :: a p X, _⟩
  go
/-- the outermost counter becomes the first block of the next phase -/
theorem backLast (p X) : To ⟨R, z :: t :: X, o :: u (p+1) []⟩ ⟨R, z :: b 3 (o :: a p X), []⟩ := by
  refine (writeA _ _ _).trans ?_
  show To ⟨R, z :: t :: o :: z :: t :: a p X, [o]⟩ ⟨R, z :: o :: z :: o :: z :: o :: z :: o :: a p X, []⟩
  go
/-! ### The first block: three words A give four -/
theorem headIn (X) : To ⟨R, z :: b 3 (o :: X), []⟩ ⟨B, X, o :: o :: u 2 []⟩ := by
  show To ⟨R, z :: o :: z :: o :: z :: o :: z :: o :: X, []⟩ ⟨B, X, [o, o, z, z, o, o, z, z, o, o]⟩; go
/-- the first block, words A at the front: one word starts the cycle ... -/
theorem headOne (n X) : To ⟨B, a 1 X, o :: o :: u (n+1) []⟩ ⟨B, z :: o :: X, o :: o :: u (n+2) []⟩ := by
  have h : To ⟨B, a 1 X, o :: o :: u (n+1) []⟩ ⟨R, z :: o :: X, o :: z :: o :: o :: u (n+1) []⟩ := by
    show To ⟨B, o :: z :: t :: X, _⟩ _; go
  have g := h.trans (backR _ _ _)
  refine g.trans ?_
  have k : To ⟨R, z :: b (2*(n+1)) (o :: X), [o, z, o, o]⟩ ⟨B, z :: b (2*(n+2)) (o :: X), [o, o]⟩ := by
    rw [b_two (n+1)]; go
  exact k.trans (sweepB (n+2) _ _)
/-- ... and two more end it with 3 more on the counter: together 3 words A for 4 U's -/
theorem headTwo (n X) : To ⟨B, z :: o :: a 2 X, o :: o :: u n []⟩ ⟨B, X, o :: o :: u (n+3) []⟩ := by
  have h : To ⟨B, z :: o :: a 2 X, o :: o :: u n []⟩ ⟨R, z :: b 3 (o :: X), o :: z :: o :: o :: u n []⟩ := by
    show To ⟨B, z :: o :: o :: z :: t :: o :: z :: t :: X, _⟩ ⟨R, z :: o :: z :: o :: z :: o :: z :: o :: X, _⟩; go
  refine (h.trans (backR _ _ _)).trans ?_
  rw [bback]
  have k : To ⟨R, z :: b (2*n+3) (o :: X), [o, z, o, o]⟩ ⟨B, z :: b (2*(n+2)+1) (o :: X), [o, o]⟩ := by
    rw [show 2*(n+2)+1 = 2*n+3+1+1 by omega]
    show To _ ⟨B, z :: o :: z :: o :: z :: b (2*n+3) (o :: X), [o, o]⟩; go
  exact k.trans (sepOdd (n+2) X [])
theorem headCyc (n k X) : To ⟨B, a (k+3) X, o :: o :: u (n+1) []⟩ ⟨B, a k X, o :: o :: u (n+5) []⟩ :=
  (headOne n _).trans (headTwo (n+2) _)
/-! ### The three jumps of `phase/macro.py` and `phase/proved.py` that start in the middle of a cycle
(the others are `sweepB`, `writeA` and `backR`) -/
theorem jumpD (m p k X S) : To ⟨R, z :: o :: a (k+1) X, o :: z :: o :: o :: u (m+1) (t :: o :: u (p+1) S)⟩
    ⟨R, z :: o :: a k X, o :: z :: o :: o :: u (m+3) (t :: o :: u p S)⟩ := by
  refine (backR _ _ _).trans ?_
  have h : To ⟨R, z :: b (2*(m+1)) (o :: a (k+1) X), o :: z :: o :: o :: t :: o :: u (p+1) S⟩ (V (2*(m+2+1)) (p+1) (a (k+1) X) S) := by
    unfold V; rw [show 2*(m+2+1) = 2*(m+1+1+1) by omega, b_two, b_two]; go
  refine (h.trans (inD (m+2) p _ S)).trans ?_
  show To ⟨B, o :: z :: t :: a k X, _⟩ _
  go
theorem jumpH (m p k X S) :
    To ⟨R, z :: o :: a (k+2) X, o :: z :: o :: o :: o :: o :: z :: o :: o :: u m (t :: o :: u (p+1) S)⟩
      ⟨R, z :: o :: a k X, o :: z :: o :: o :: o :: o :: z :: o :: o :: u (m+3) (t :: o :: u p S)⟩ := by
  have h : To ⟨R, z :: o :: a (k+2) X, o :: z :: o :: o :: o :: o :: z :: o :: o :: u m (t :: o :: u (p+1) S)⟩
      ⟨R, z :: o :: z :: o :: z :: o :: z :: o :: a (k+2) X, o :: z :: o :: o :: u m (t :: o :: u (p+1) S)⟩ := by go
  refine (h.trans (backR _ _ _)).trans ?_
  have e : b (2*m) (o :: z :: o :: z :: o :: z :: o :: a (k+2) X) = b (2*(m+1)+1) (o :: a (k+2) X) := by
    rw [show 2*(m+1)+1 = 2*m+3 by omega, b, rep_add]; rfl
  have g : To ⟨R, z :: b (2*(m+1)+1) (o :: a (k+2) X), o :: z :: o :: o :: t :: o :: u (p+1) S⟩ (V (2*(m+3)+1) (p+1) (a (k+2) X) S) := by
    unfold V; rw [show 2*(m+3)+1 = 2*(m+1)+1+1+1+1+1 by omega]
    show To _ ⟨R, z :: o :: z :: o :: z :: o :: z :: o :: z :: b (2*(m+1)+1) (o :: a (k+2) X), _⟩
    go
  rw [e]; refine (g.trans (inH (m+3) p _ S)).trans ?_
  show To ⟨B, z :: o :: o :: z :: t :: o :: z :: t :: a k X, _⟩ _
  go
theorem jumpHead (n k X) : To ⟨R, z :: o :: a (k+3) X, o :: z :: o :: o :: u (n+1) []⟩
    ⟨R, z :: o :: a k X, o :: z :: o :: o :: u (n+5) []⟩ := by
  refine (backR _ _ _).trans ?_
  have h : To ⟨R, z :: b (2*(n+1)) (o :: a (k+3) X), [o, z, o, o]⟩ ⟨B, z :: b (2*(n+2)) (o :: a (k+3) X), [o, o]⟩ := by
    rw [b_two (n+1)]; go
  refine ((h.trans (sweepB (n+2) _ _)).trans (headTwo (n+2) (a (k+1) X))).trans ?_
  show To ⟨B, o :: z :: t :: a k X, _⟩ _
  go
/-! ### A counter runs out -/
/-- The counter outside is empty when it should pay: the phase stops, the separator grows to B^(N+2),
and the way back starts. The block whose counter was empty is gone. -/
theorem runOut (N q W r) : To ⟨R, z :: b N W, t :: o :: u (q+1) r⟩ ⟨R, z :: t :: b (N+2) W, o :: u q r⟩ := by
  show To ⟨R, z :: b N W, t :: o :: z :: z :: o :: o :: u q r⟩ ⟨R, z :: t :: o :: z :: o :: z :: b N W, _⟩
  go
/-- The first block's counter runs out: the rest goes on as a first block with a counter from the B's. -/
theorem headOutEven (n X) : To ⟨R, z :: b (2*n) (o :: X), []⟩ ⟨B, z :: o :: X, o :: o :: u n []⟩ :=
  To.trans ⟨1, rfl⟩ (sweepB n _ _)
theorem headOutOdd (n X) : To ⟨R, z :: b (2*n+1) (o :: X), []⟩ ⟨B, X, o :: o :: u (n+1) []⟩ :=
  To.trans ⟨1, rfl⟩ (sepOdd n _ _)
/-- the halt: mode B on token 2 -/
theorem haltB (l r) : step ⟨B, t :: l, r⟩ = none := rfl
/-! ### One whole block. `F` is what lies under the counter `g` of the block before. The block takes `c` from that counter and
leaves with its own counter `G` on top. Leaving in mode D the head reads `X`, in mode H with carry `e` it reads `z o A^e X`. -/
theorem To.of_eq {x y : C} (h : x = y) : To x y := h ▸ .refl _
/-- finish in mode D: from the first visit with counter value 2(m+1) and k words A left -/
theorem finD (m k g X F) : To (V (2*(m+1)) (g+(k+1)) (a k X) F) ⟨B, X, o :: o :: u (m+1+2*k) (t :: o :: u g F)⟩ := by
  have h := cycsD k m (g+1) 0 X F
  rw [Nat.zero_add] at h
  have e : g+1+k = g+(k+1) := by omega
  rw [e] at h
  have f := inD (m+2*k) g X F
  rw [show 2*(m+2*k+1) = 2*(m+1+2*k) by omega, show m+2*k+1 = m+1+2*k by omega] at f
  exact h.trans f
/-- finish in mode H with e words A left over -/
theorem finH (m j e g X F) : To (V (2*m+1) (g+(j+1)) (a (e+2*j) X) F)
    ⟨B, z :: o :: a e X, o :: o :: u (m+3*j) (t :: o :: u g F)⟩ := by
  have h := cycsH j m (g+1) e X F
  rw [show g+1+j = g+(j+1) by omega] at h
  exact h.trans (inH (m+3*j) g (a e X) F)
/-- D, separator odd: stays in D, takes k, gains 2k + (b-1)/2 (k = k'+1) -/
theorem blkD1 (c k g X F) : To ⟨B, b (2*c+1) (o :: a (k+1) X), o :: o :: u (g+(k+1)) F⟩
    ⟨B, X, o :: o :: u (2*(k+1)+c) (t :: o :: u g F)⟩ := by
  have h := (sepD1 c k X (u (g+(k+1)) F)).trans (finD (c+1) k g X F)
  rw [show c+1+1+2*k = 2*(k+1)+c by omega] at h; exact h
/-- D, separator even: to H; k = 2(j+1)+e takes j+1, gains 3(j+1)+c -/
theorem blkD0 (c j e g X F) : To ⟨B, b (2*c+2) (o :: a (2*(j+1)+e) X), o :: o :: u (g+(j+1)) F⟩
    ⟨B, z :: o :: a e X, o :: o :: u (3*(j+1)+c) (t :: o :: u g F)⟩ := by
  have h := (sepD0 c (e+2*j) X (u (g+(j+1)) F)).trans (finH (c+3) j e g X F)
  rw [show c+3+3*j = 3*(j+1)+c by omega, show e+2*j+2 = 2*(j+1)+e by omega] at h; exact h
/-- H carry 0, odd: stays in H -/
theorem blkH1 (c j e g X F) : To ⟨B, z :: o :: b (2*c+1) (o :: a (2*(j+1)+e) X), o :: o :: u (g+(j+1)) F⟩
    ⟨B, z :: o :: a e X, o :: o :: u (3*(j+1)+c) (t :: o :: u g F)⟩ := by
  have h := (sepH1 c (e+2*j) X (u (g+(j+1)) F)).trans (finH (c+3) j e g X F)
  rw [show c+3+3*j = 3*(j+1)+c by omega, show e+2*j+2 = 2*(j+1)+e by omega] at h; exact h
/-- H carry 1, odd: stays in H; k+1 = 2(j+1)+e -/
theorem blkC1 (c j e g X F) : To ⟨B, z :: o :: a 1 (b (2*c+1) (o :: a (2*j+1+e) X)), o :: o :: u (g+(j+1)) F⟩
    ⟨B, z :: o :: a e X, o :: o :: u (3*(j+1)+c) (t :: o :: u g F)⟩ := by
  have h := (sepC1 c (e+2*j) X (u (g+(j+1)) F)).trans (finH (c+3) j e g X F)
  rw [show c+3+3*j = 3*(j+1)+c by omega, show e+2*j+1 = 2*j+1+e by omega] at h; exact h
/-- H carry 0, even: to D -/
theorem blkH0 (c k g X F) : To ⟨B, z :: o :: b (2*c+2) (o :: a (k+1) X), o :: o :: u (g+(k+1)) F⟩
    ⟨B, X, o :: o :: u (2*(k+1)+c+1) (t :: o :: u g F)⟩ := by
  have h := (sepH0 c k X (u (g+(k+1)) F)).trans (finD (c+2) k g X F)
  rw [show c+2+1+2*k = 2*(k+1)+c+1 by omega] at h; exact h
/-- H carry 1, even: to D, the block before gets the carry (it pays k-1) -/
theorem blkC0 (c k g X F) : To ⟨B, z :: o :: a 1 (b (2*c+2) (o :: a (k+2) X)), o :: o :: u (g+(k+1)) F⟩
    ⟨B, X, o :: o :: u (2*(k+2)+c+1) (t :: o :: u g F)⟩ := by
  have h := (sepC0 c k X (u (g+(k+1)) F)).trans (finD (c+4) k g X F)
  rw [show c+4+1+2*k = 2*(k+2)+c+1 by omega] at h; exact h
/-! ### The counter before runs out inside a block: the phase stops there -/
theorem outD (m g k q X r) : To (V (2*(m+1)) g (a (k+g) X) (t :: o :: u (q+1) r))
    ⟨R, z :: t :: b (2*(m+1+2*g)+2) (o :: a k X), o :: u q r⟩ := by
  have h := cycsD g m 0 k X (t :: o :: u (q+1) r)
  rw [Nat.zero_add] at h; exact h.trans (runOut _ _ _ _)
theorem outH (m g k q X r) : To (V (2*m+1) g (a (k+2*g) X) (t :: o :: u (q+1) r))
    ⟨R, z :: t :: b (2*(m+3*g)+3) (o :: a k X), o :: u q r⟩ := by
  have h := cycsH g m 0 k X (t :: o :: u (q+1) r)
  rw [Nat.zero_add] at h; exact h.trans (runOut _ _ _ _)
/-- the first block's counter runs out: from the empty stack -/
theorem outD0 (m g k X) : To (V (2*(m+1)) g (a (k+g) X) []) ⟨B, z :: o :: a k X, o :: o :: u (m+1+2*g) []⟩ := by
  have h := cycsD g m 0 k X []
  rw [Nat.zero_add] at h; exact h.trans (headOutEven _ _)
theorem outH0 (m g k X) : To (V (2*m+1) g (a (k+2*g) X) []) ⟨B, a k X, o :: o :: u (m+3*g+1) []⟩ := by
  have h := cycsH g m 0 k X []
  rw [Nat.zero_add] at h; exact h.trans (headOutOdd _ _)
/-! ### The first block and the way back over all counters -/
theorem headCycs (j n k X) : To ⟨B, a (k+3*j) X, o :: o :: u (n+1) []⟩ ⟨B, a k X, o :: o :: u (n+1+4*j) []⟩ := by
  induction j generalizing n with
  | zero => exact .refl _
  | succ j ih =>
    have := (headCyc n (k+3*j) X).trans (ih (n+4))
    rw [show n+1+4*(j+1) = n+4+1+4*j by omega]; exact this
/-- first block 3j: mode D, counter 4j+2 -/
theorem headD (j X) : To ⟨R, z :: b 3 (o :: a (3*j) X), []⟩ ⟨B, X, o :: o :: u (4*j+2) []⟩ := by
  have h := (headIn (a (3*j) X)).trans (by have := headCycs j 1 0 X; rwa [Nat.zero_add] at this)
  rw [show 1+1+4*j = 4*j+2 by omega] at h; exact h
/-- first block 3j+1+e: mode H with carry e (0 or 1), counter 4j+3 -/
theorem headH (j e X) : To ⟨R, z :: b 3 (o :: a (3*j+1+e) X), []⟩ ⟨B, z :: o :: a e X, o :: o :: u (4*j+3) []⟩ := by
  have h := (headIn (a (3*j+1+e) X)).trans (by have := headCycs j 1 (1+e) X; rwa [show 1+e+3*j = 3*j+1+e by omega] at this)
  have g := headOne (4*j+1) (a e X)
  have ha : a (1+e) X = a 1 (a e X) := rep_add _ _ _ _
  rw [ha, show 1+1+4*j = 4*j+1+1 by omega] at h
  exact h.trans g
/-- the stack of the counters: `g` next to the head, each with 2 more than what the block keeps -/
def stk : List Nat → W | [] => [] | [g] => u (g+2) [] | g :: gs => u (g+2) (t :: o :: stk gs)
/-- the blocks written on the way back -/
def blocks : List Nat → W → W | [], X => X | [k], X => z :: b 3 (o :: a k X) | k :: ks, X => blocks ks (b 5 (o :: a k X))
def stk' : List Nat → W | [] => [] | [g] => u (g+1) [] | g :: gs => u (g+1) (t :: o :: stk gs)
theorem unwind (k ks Y) : To ⟨R, z :: t :: Y, o :: stk' (k :: ks)⟩ ⟨R, blocks (k :: ks) Y, []⟩ := by
  induction ks generalizing k Y with
  | nil => exact backLast k Y
  | cons k' ks ih =>
    have e : stk (k' :: ks) = z :: z :: o :: o :: stk' (k' :: ks) := by cases ks <;> rfl
    have h : To ⟨R, z :: t :: Y, o :: stk' (k :: k' :: ks)⟩ ⟨R, z :: t :: b 5 (o :: a k Y), o :: stk' (k' :: ks)⟩ := by
      have e2 : ∃ r, stk' (k' :: ks) = u (k'+1) r := by cases ks <;> exact ⟨_, rfl⟩
      obtain ⟨r, e2⟩ := e2
      have := back k (k'+1) Y r
      show To ⟨R, z :: t :: Y, o :: u (k+1) (t :: o :: stk (k' :: ks))⟩ _
      rw [e, e2]; exact this
    exact h.trans (ih k' (b 5 (o :: a k Y)))
/-! ### The rule on lists of numbers -/
theorem bit (e) (h : e < 2) : (decide (e = 1)).toNat = e := by
  match e, h with | 0, _ => rfl | 1, _ => rfl
/-- how a block is left: mode D, or mode H with carry 0 or 1 -/
inductive S | D | H (e : Bool) deriving DecidableEq, Repr
def S.e : S → Nat | .D => 0 | .H e => e.toNat
def out : S → W → W | .D, X => X | .H false, X => z :: o :: X | .H true, X => z :: o :: a 1 X
/-- entering a block over the separator B^n: the mode there, the carry it brings, and what the carry adds to the block before -/
def enter : S → Nat → S × Nat
  | .D, n => if n % 2 = 1 then (.D, 0) else (.H false, 0)
  | .H e, n => if n % 2 = 1 then (.H e, 0) else (.D, e.toNat)
/-- the counter's start value for a separator B^n (2 more than law.py's bonus) -/
def bonus (s : S) (n : Nat) : Nat := if n % 2 = 1 then n / 2 else match s with | .D => n / 2 - 1 | .H _ => n / 2
/-- taken from the block before / gained / state when leaving, for a block k entered in mode s -/
def takes : S → Nat → Nat | .D, k => k | .H e, k => (k + e.toNat) / 2
def gains : S → Nat → Nat | .D, k => 2 * k | .H e, k => 3 * ((k + e.toNat) / 2)
def leaves : S → Nat → S | .D, _ => .D | .H e, k => .H ((k + e.toNat) % 2 = 1)
theorem out_e (e : Bool) (X) : out (.H e) X = z :: o :: a e.toNat X := by cases e <;> rfl
/-- one block that does not empty the counter before it -/
theorem block (s n k g X F) (hn : 1 ≤ n) (hk : 2 ≤ k)
    (hg : takes (enter s n).1 k ≤ g + (enter s n).2) :
    To ⟨B, out s (b n (o :: a k X)), o :: o :: u g F⟩
       ⟨B, out (leaves (enter s n).1 k) X, o :: o :: u (gains (enter s n).1 k + bonus s n)
          (t :: o :: u (g + (enter s n).2 - takes (enter s n).1 k) F)⟩ := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · obtain ⟨c, rfl⟩ : ∃ c, n = 2*c+2 := ⟨n/2-1, by omega⟩
    cases s with
    | D =>
      simp only [enter, h, bonus, takes, gains, leaves, Bool.toNat_false, Nat.add_zero, ite_eq_right (show ¬ (0:Nat) = 1 by omega)] at hg ⊢
      obtain ⟨j, e, he, rfl⟩ : ∃ j e, e < 2 ∧ k = 2*(j+1)+e := ⟨k/2-1, k%2, Nat.mod_lt _ (by omega), by omega⟩
      obtain ⟨g', rfl⟩ : ∃ g', g = g'+(j+1) := ⟨g-(j+1), by omega⟩
      have := blkD0 c j e g' X F
      rw [show (2*(j+1)+e)/2 = j+1 by omega, show (2*c+2)/2-1 = c by omega, show g'+(j+1)-(j+1) = g' by omega, out_e]
      have hd : (decide ((2*(j+1)+e)%2 = 1)).toNat = e := by
        have : (2*(j+1)+e)%2 = e := by omega
        rw [this]; exact bit e he
      rw [hd]; exact this
    | H e =>
      simp only [enter, h, bonus, takes, gains, leaves, ite_eq_right (show ¬ (0:Nat) = 1 by omega)] at hg ⊢
      cases e with
      | false =>
        simp only [Bool.toNat_false, Nat.add_zero] at hg ⊢
        obtain ⟨k, rfl⟩ : ∃ k', k = k'+1 := ⟨k-1, by omega⟩
        obtain ⟨g', rfl⟩ : ∃ g', g = g'+(k+1) := ⟨g-(k+1), by omega⟩
        have := blkH0 c k g' X F
        rw [show (2*c+2)/2 = c+1 by omega, show g'+(k+1)-(k+1) = g' by omega]; exact this
      | true =>
        simp only [Bool.toNat_true] at hg ⊢
        obtain ⟨k, rfl⟩ : ∃ k', k = k'+2 := ⟨k-2, by omega⟩
        obtain ⟨g', rfl⟩ : ∃ g', g = g'+(k+1) := ⟨g-(k+1), by omega⟩
        have := blkC0 c k g' X F
        rw [show (2*c+2)/2 = c+1 by omega, show g'+(k+1)+1-(k+2) = g' by omega]; exact this
  · obtain ⟨c, rfl⟩ : ∃ c, n = 2*c+1 := ⟨n/2, by omega⟩
    cases s with
    | D =>
      simp only [enter, h, bonus, takes, gains, leaves, Nat.add_zero, ite_true] at hg ⊢
      obtain ⟨k, rfl⟩ : ∃ k', k = k'+1 := ⟨k-1, by omega⟩
      obtain ⟨g', rfl⟩ : ∃ g', g = g'+(k+1) := ⟨g-(k+1), by omega⟩
      have := blkD1 c k g' X F
      rw [show (2*c+1)/2 = c by omega, show g'+(k+1)-(k+1) = g' by omega]; exact this
    | H e =>
      simp only [enter, h, bonus, takes, gains, leaves, Nat.add_zero, ite_true] at hg ⊢
      cases e with
      | false =>
        simp only [Bool.toNat_false, Nat.add_zero] at hg ⊢
        obtain ⟨j, e, he, rfl⟩ : ∃ j e, e < 2 ∧ k = 2*(j+1)+e := ⟨k/2-1, k%2, Nat.mod_lt _ (by omega), by omega⟩
        obtain ⟨g', rfl⟩ : ∃ g', g = g'+(j+1) := ⟨g-(j+1), by omega⟩
        have := blkH1 c j e g' X F
        rw [show (2*(j+1)+e)/2 = j+1 by omega, show (2*c+1)/2 = c by omega, show g'+(j+1)-(j+1) = g' by omega, out_e (decide ((2*(j+1)+e)%2 = 1))]
        have hd : (decide ((2*(j+1)+e)%2 = 1)).toNat = e := by
          have : (2*(j+1)+e)%2 = e := by omega
          rw [this]; exact bit e he
        rw [hd]; exact this
      | true =>
        simp only [Bool.toNat_true] at hg ⊢
        obtain ⟨j, e, he, rfl⟩ : ∃ j e, e < 2 ∧ k = 2*j+1+e := ⟨(k-1)/2, (k-1)%2, Nat.mod_lt _ (by omega), by omega⟩
        obtain ⟨g', rfl⟩ : ∃ g', g = g'+(j+1) := ⟨g-(j+1), by omega⟩
        have := blkC1 c j e g' X F
        rw [show (2*j+1+e+1)/2 = j+1 by omega, show (2*c+1)/2 = c by omega, show g'+(j+1)-(j+1) = g' by omega, out_e (decide ((2*j+1+e+1)%2 = 1))]
        have hd : (decide ((2*j+1+e+1)%2 = 1)).toNat = e := by
          have : (2*j+1+e+1)%2 = e := by omega
          rw [this]; exact bit e he
        rw [hd]; exact this
/-- the list as a tape: a block k behind its separator B^n, the words `X` at the end -/
def tape : List (Nat × Nat) → W → W | [], X => X | (n, k) :: l, X => b n (o :: a k (tape l X))
/-- forward through a list of blocks: `gs` are the counters so far (nearest first); none when a counter runs out -/
def fwd : S → List Nat → List (Nat × Nat) → Option (S × List Nat)
  | s, gs, [] => some (s, gs)
  | s, g :: gs, (n, k) :: l =>
    let (s', x) := enter s n
    if takes s' k ≤ g + x ∧ 1 ≤ n ∧ 2 ≤ k then fwd (leaves s' k) ((gains s' k + bonus s n) :: (g + x - takes s' k) :: gs) l else none
  | _, [], _ :: _ => none
/-- the counters as they lie on the right of the head -/
def pile : List Nat → W | [] => [] | [g] => u g [] | g :: gs => u g (t :: o :: pile gs)
theorem pile_top (g gs) : ∃ F, pile (g :: gs) = u g F ∧ ∀ g', pile (g' :: gs) = u g' F := by
  cases gs with | nil => exact ⟨[], rfl, fun _ => rfl⟩ | cons x xs => exact ⟨t :: o :: pile (x :: xs), rfl, fun _ => rfl⟩
/-- all blocks of a phase, when no counter runs out -/
theorem forward (l : List (Nat × Nat)) (s gs X s' gs') (h : fwd s gs l = some (s', gs')) :
    To ⟨B, out s (tape l X), o :: o :: pile gs⟩ ⟨B, out s' X, o :: o :: pile gs'⟩ := by
  induction l generalizing s gs with
  | nil => simp only [fwd, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact .refl _
  | cons nk l ih =>
    obtain ⟨n, k⟩ := nk
    cases gs with
    | nil => cases h
    | cons g gs =>
      simp only [fwd] at h; split at h
      · rename_i hc
        obtain ⟨F, e1, e2⟩ := pile_top g gs
        have := block s n k g (tape l X) F hc.2.1 hc.2.2 hc.1
        rw [e1]; refine this.trans ?_
        rw [← e2]; exact ih _ _ h
      · cases h
/-! ### The end of the list does not see the counters below the one it pays from -/
theorem step_local {m l r c} (s : W) (hr : 3 ≤ r.length) (h : step ⟨m, l, r⟩ = some c) :
    step ⟨m, l, r ++ s⟩ = some ⟨c.m, c.l, c.r ++ s⟩ := by
  match r, hr with
  | x :: y :: w :: r, _ =>
    cases m with
    | R =>
      rcases l with _ | ⟨q, l⟩
      · cases x <;> cases y <;> first | (cases h; rfl) | (cases w <;> cases h <;> rfl)
      · cases x with
        | z => cases q <;> cases y <;> first | (cases h; done) | (cases h; rfl) | (cases w <;> first | (cases h; done) | (cases h; rfl))
        | _ => cases y <;> first | (cases h; done) | (cases h; rfl)
    | A =>
      rcases l with _ | ⟨q, _ | ⟨q', _ | ⟨q'', l⟩⟩⟩
      · cases x <;> first | (cases h; done) | (cases h; rfl)
      · cases q <;> cases x <;> first | (cases h; done) | (cases h; rfl)
      · cases q <;> cases q' <;> cases x <;> first | (cases h; done) | (cases h; rfl)
      · cases q <;> cases q' <;> cases q'' <;> cases x <;> first | (cases h; done) | (cases h; rfl)
    | B =>
      rcases l with _ | ⟨q, _ | ⟨q', _ | ⟨q'', l⟩⟩⟩
      · cases h
      · cases q <;> cases x <;> first | (cases h; done) | (cases h; rfl)
      · cases q <;> cases q' <;> cases x <;> first | (cases h; done) | (cases h; rfl)
      · cases q <;> cases q' <;> cases q'' <;> cases x <;> first | (cases h; done) | (cases h; rfl)
/-- a run that never has fewer than 3 tokens on the right is the same on top of any stack -/
theorem run_local (s : W) (n) {c d : C} (hr : ∀ i < n, ∀ x, it i c = some x → 3 ≤ x.r.length) (h : it n c = some d) :
    it n ⟨c.m, c.l, c.r ++ s⟩ = some ⟨d.m, d.l, d.r ++ s⟩ := by
  induction n generalizing c with
  | zero => cases h; rfl
  | succ n ih =>
    simp only [it] at h ⊢
    cases hc : step c with
    | none => rw [hc] at h; cases h
    | some c' =>
      rw [hc] at h
      have := step_local s (m := c.m) (l := c.l) (r := c.r) (hr 0 (by omega) c rfl) hc
      rw [this]
      exact ih (fun i hi x hx => hr (i+1) (by omega) x (by simp only [it, hc]; exact hx)) h
/-! ### A counter runs out, as a formula -/
/-- separator and rest of the block when the counter `g` before it is too small -/
def outB : S → Nat → Nat → Nat | s, n, g => match (enter s n).1 with
  | .D => 4 * g + n + (match s with | .D => 5 | .H false => 6 | .H true => 10)
  | .H _ => 6 * g + n + (match s with | .D => 7 | .H _ => 8)
def outK : S → Nat → Nat → Nat → Nat | s, n, k, g => match (enter s n).1 with
  | .D => k - g - 1 - (enter s n).2
  | .H e => k + e.toNat - 2 * g - 2
theorem outB_ge (s n g) (hn : 1 ≤ n) : 6 ≤ outB s n g := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> rcases s with _ | (_ | _) <;> simp [outB, enter, h] <;> omega
/-- the state in which the counter is used up -/
theorem toV (s n k g X F) (hn : 1 ≤ n) (hk : 2 ≤ k) (hg : g + (enter s n).2 < takes (enter s n).1 k) :
    To ⟨B, out s (b n (o :: a k X)), o :: o :: u g F⟩ (V (outB s n g - 2) 0 (a (outK s n k g) X) F) := by
  have key : ∀ (m j N : Nat) (Z : W), N = 2*(m+1) → To ⟨B, Z, o :: o :: u g F⟩ (V N g (a (j+g) X) F) →
      To ⟨B, Z, o :: o :: u g F⟩ (V (N + 4*g) 0 (a j X) F) := by
    intro m j N Z hN h
    subst hN
    have := cycsD g m 0 j X F
    rw [Nat.zero_add] at this
    rw [show 2*(m+1) + 4*g = 2*(m+1+2*g) by omega]; exact h.trans this
  have keyH : ∀ (m j N : Nat) (Z : W), N = 2*m+1 → To ⟨B, Z, o :: o :: u g F⟩ (V N g (a (j+2*g) X) F) →
      To ⟨B, Z, o :: o :: u g F⟩ (V (N + 6*g) 0 (a j X) F) := by
    intro m j N Z hN h
    subst hN
    have := cycsH g m 0 j X F
    rw [Nat.zero_add] at this
    rw [show 2*m+1 + 6*g = 2*(m+3*g)+1 by omega]; exact h.trans this
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · obtain ⟨c, rfl⟩ : ∃ c, n = 2*c+2 := ⟨n/2-1, by omega⟩
    cases s with
    | D =>
      simp only [enter, h, takes, outB, outK, Bool.toNat_false, Nat.add_zero, ite_eq_right (show ¬ (0:Nat) = 1 by omega)] at hg ⊢
      obtain ⟨j, rfl⟩ : ∃ j, k = j+2*g+2 := ⟨k-2*g-2, by omega⟩
      rw [show 6*g+(2*c+2)+7-2 = 2*c+7+6*g by omega, show j+2*g+2-2*g-2 = j by omega]
      exact keyH (c+3) j _ _ (by omega) (sepD0 c _ X _)
    | H e =>
      cases e with
      | false =>
        simp only [enter, h, takes, outB, outK, Bool.toNat_false, Nat.add_zero, Nat.sub_zero, ite_eq_right (show ¬ (0:Nat) = 1 by omega)] at hg ⊢
        obtain ⟨j, rfl⟩ : ∃ j, k = j+g+1 := ⟨k-g-1, by omega⟩
        rw [show 4*g+(2*c+2)+6-2 = 2*c+6+4*g by omega, show j+g+1-g-1 = j by omega]
        exact key (c+2) j _ _ (by omega) (sepH0 c _ X _)
      | true =>
        simp only [enter, h, takes, outB, outK, Bool.toNat_true, ite_eq_right (show ¬ (0:Nat) = 1 by omega)] at hg ⊢
        obtain ⟨j, rfl⟩ : ∃ j, k = j+g+2 := ⟨k-g-2, by omega⟩
        rw [show 4*g+(2*c+2)+10-2 = 2*c+10+4*g by omega, show j+g+2-g-1-1 = j by omega]
        exact key (c+4) j _ _ (by omega) (sepC0 c _ X _)
  · obtain ⟨c, rfl⟩ : ∃ c, n = 2*c+1 := ⟨n/2, by omega⟩
    cases s with
    | D =>
      simp only [enter, h, takes, outB, outK, Nat.add_zero, Nat.sub_zero, ite_true] at hg ⊢
      obtain ⟨j, rfl⟩ : ∃ j, k = j+g+1 := ⟨k-g-1, by omega⟩
      rw [show 4*g+(2*c+1)+5-2 = 2*c+4+4*g by omega, show j+g+1-g-1 = j by omega]
      exact key (c+1) j _ _ (by omega) (sepD1 c _ X _)
    | H e =>
      cases e with
      | false =>
        simp only [enter, h, takes, outB, outK, Bool.toNat_false, Nat.add_zero, ite_true] at hg ⊢
        obtain ⟨j, rfl⟩ : ∃ j, k = j+2*g+2 := ⟨k-2*g-2, by omega⟩
        rw [show 6*g+(2*c+1)+8-2 = 2*c+7+6*g by omega, show j+2*g+2-2*g-2 = j by omega]
        exact keyH (c+3) j _ _ (by omega) (sepH1 c _ X _)
      | true =>
        simp only [enter, h, takes, outB, outK, Bool.toNat_true, Nat.add_zero, ite_true] at hg ⊢
        obtain ⟨j, rfl⟩ : ∃ j, k = j+2*g+1 := ⟨k-2*g-1, by omega⟩
        rw [show 6*g+(2*c+1)+8-2 = 2*c+7+6*g by omega, show j+2*g+1+1-2*g-2 = j by omega]
        exact keyH (c+3) j _ _ (by omega) (sepC1 c _ X _)
/-- the way back starts at the counter before the empty one, which pays 1 -/
theorem event (s n k g q X r) (hn : 1 ≤ n) (hk : 2 ≤ k) (hg : g + (enter s n).2 < takes (enter s n).1 k) :
    To ⟨B, out s (b n (o :: a k X)), o :: o :: u g (t :: o :: u (q+1) r)⟩
       ⟨R, z :: t :: b (outB s n g) (o :: a (outK s n k g) X), o :: u q r⟩ := by
  have h := (toV s n k g X (t :: o :: u (q+1) r) hn hk hg).trans (runOut _ q _ r)
  have := outB_ge s n g hn
  rw [show outB s n g - 2 + 2 = outB s n g by omega] at h; exact h
/-- the first block runs out: what is left of block 2 goes on as a first block with this counter -/
theorem headEvent (s n k g X) (hn : 1 ≤ n) (hk : 2 ≤ k) (hg : g + (enter s n).2 < takes (enter s n).1 k) :
    To ⟨B, out s (b n (o :: a k X)), o :: o :: u g []⟩
       (if outB s n g % 2 = 0 then ⟨B, z :: o :: a (outK s n k g) X, o :: o :: u (outB s n g / 2 - 1) []⟩
        else ⟨B, a (outK s n k g) X, o :: o :: u (outB s n g / 2) []⟩) := by
  have h := toV s n k g X [] hn hk hg
  have h2 := outB_ge s n g hn
  split
  · rename_i e
    have := headOutEven (outB s n g / 2 - 1) (a (outK s n k g) X)
    rw [show 2*(outB s n g / 2 - 1) = outB s n g - 2 by omega] at this; exact h.trans this
  · rename_i e
    have := headOutOdd (outB s n g / 2 - 1) (a (outK s n k g) X)
    rw [show 2*(outB s n g / 2 - 1)+1 = outB s n g - 2 by omega, show outB s n g / 2 - 1 + 1 = outB s n g / 2 by omega] at this
    exact h.trans this
/-! ### One theorem for a whole phase -/
/-- the tape between two phases: the first block `k`, the blocks `l`, then the words `X` -/
def ph (k : Nat) (l : List (Nat × Nat)) (X : W) : C := ⟨R, z :: b 3 (o :: a k (tape l X)), []⟩
/-- a first block of k words with counter m: how it is left, and the counter then -/
def headGo (m k : Nat) : S × Nat := if k % 3 = 0 then (.D, m + 4 * (k / 3)) else (.H (k % 3 = 2), m + 4 * (k / 3) + 1)
theorem headGo_ok (m k X) (hm : 1 ≤ m) :
    To ⟨B, a k X, o :: o :: u m []⟩ ⟨B, out (headGo m k).1 X, o :: o :: u (headGo m k).2 []⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m'+1 := ⟨m-1, by omega⟩
  have h := headCycs (k/3) m (k%3) X
  rw [show k%3+3*(k/3) = k by omega] at h
  unfold headGo; split
  · rename_i e; rw [e] at h; exact h
  · rename_i e
    refine h.trans ?_
    have g := headOne (m+4*(k/3)) (a (k%3-1) X)
    have : a (k%3) X = a 1 (a (k%3-1) X) := by
      have := rep_add [o, z, t] 1 (k%3-1) X
      rw [show 1+(k%3-1) = k%3 by omega] at this; exact this
    rw [this, out_e, show (decide (k%3 = 2)).toNat = k%3-1 by
      rcases (show k%3 = 1 ∨ k%3 = 2 by omega) with e | e <;> rw [e] <;> rfl]
    rw [show m+1+4*(k/3) = m+4*(k/3)+1 by omega]; exact g
/-- the same when the first block goes on in mode H (after an even number of B's) -/
def headGo' (m k : Nat) : S × Nat := if k < 2 then (.H (k = 1), m) else headGo (m + 3) (k - 2)
theorem headGo'_ok (m k X) :
    To ⟨B, z :: o :: a k X, o :: o :: u m []⟩ ⟨B, out (headGo' m k).1 X, o :: o :: u (headGo' m k).2 []⟩ := by
  unfold headGo'; split
  · rw [out_e, bit k (by assumption)]; exact .refl _
  · obtain ⟨k, rfl⟩ : ∃ k', k = 2+k' := ⟨k-2, by omega⟩
    have : a (2+k) X = a 2 (a k X) := rep_add _ _ _ _
    rw [this, show 2+k-2 = k by omega]
    exact (headTwo m _).trans (headGo_ok (m+3) k X (by omega))
/-- what a phase does: it reaches the end of the list with some counters, or stops at a counter that runs out -/
inductive Res | tail (s : S) (gs : List Nat) | stop (gs : List Nat) (l : List (Nat × Nat)) | bad deriving Repr
def go : S → List Nat → List (Nat × Nat) → Res
  | s, gs, [] => .tail s gs
  | _, [], _ :: _ => .bad
  | s, g :: gs, (n, k) :: l =>
    if n = 0 ∨ k < 2 then .bad
    else if takes (enter s n).1 k ≤ g + (enter s n).2 then
      go (leaves (enter s n).1 k) ((gains (enter s n).1 k + bonus s n) :: (g + (enter s n).2 - takes (enter s n).1 k) :: gs) l
    else match gs with
      | [] => let N := outB s n g; let K := outK s n k g
        let q := if N % 2 = 0 then headGo' (N / 2 - 1) K else headGo (N / 2) K
        go q.1 [q.2] l
      | g2 :: gs => if g2 = 0 then .bad else .stop ((g2 - 1) :: gs) ((outB s n g, outK s n k g) :: l)
theorem go_tail (l s gs X s' gs') (h : go s gs l = .tail s' gs') :
    To ⟨B, out s (tape l X), o :: o :: pile gs⟩ ⟨B, out s' X, o :: o :: pile gs'⟩ := by
  induction l generalizing s gs with
  | nil => simp only [go, Res.tail.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact .refl _
  | cons nk l ih =>
    obtain ⟨n, k⟩ := nk
    cases gs with
    | nil => cases h
    | cons g gs =>
      simp only [go] at h; split at h
      · cases h
      · rename_i hnk; split at h
        · rename_i hc
          obtain ⟨F, e1, e2⟩ := pile_top g gs
          rw [e1]; refine (block s n k g (tape l X) F (by omega) (by omega) hc).trans ?_
          rw [← e2]; exact ih _ _ h
        · rename_i hc; cases gs with
          | cons g2 gs => dsimp only at h; split at h <;> cases h
          | nil =>
            dsimp only at h
            refine (headEvent s n k g (tape l X) (by omega) (by omega) (by omega)).trans ?_
            have hB := outB_ge s n g (by omega)
            by_cases hN : outB s n g % 2 = 0
            · simp only [hN, ite_true] at h ⊢; exact (headGo'_ok _ _ _).trans (ih _ _ h)
            · simp only [hN, ite_false] at h ⊢; exact (headGo_ok _ _ _ (by omega)).trans (ih _ _ h)
theorem go_stop (l s gs X gs' l') (h : go s gs l = .stop gs' l') :
    ∃ Y, tape l' X = Y ∧ To ⟨B, out s (tape l X), o :: o :: pile gs⟩ ⟨R, z :: t :: Y, o :: pile gs'⟩ := by
  refine ⟨_, rfl, ?_⟩
  induction l generalizing s gs with
  | nil => cases h
  | cons nk l ih =>
    obtain ⟨n, k⟩ := nk
    cases gs with
    | nil => cases h
    | cons g gs =>
      simp only [go] at h; split at h
      · cases h
      · rename_i hnk; split at h
        · rename_i hc
          obtain ⟨F, e1, e2⟩ := pile_top g gs
          rw [e1]; refine (block s n k g (tape l X) F (by omega) (by omega) hc).trans ?_
          rw [← e2]; exact ih _ _ h
        · rename_i hc; cases gs with
          | cons g2 gs =>
            dsimp only at h; split at h
            · cases h
            · rename_i h2; cases h
              obtain ⟨q, rfl⟩ : ∃ q, g2 = q+1 := ⟨g2-1, by omega⟩
              obtain ⟨F, e1, e2⟩ := pile_top (q+1) gs
              have := event s n k g q (tape l X) F (by omega) (by omega) (by omega)
              rw [show q+1-1 = q by omega, e2]
              show To ⟨B, _, o :: o :: u g (t :: o :: pile ((q+1) :: gs))⟩ _
              rw [e1]; exact this
          | nil =>
            dsimp only at h
            refine (headEvent s n k g (tape l X) (by omega) (by omega) (by omega)).trans ?_
            have hB := outB_ge s n g (by omega)
            by_cases hN : outB s n g % 2 = 0
            · simp only [hN, ite_true] at h ⊢; exact (headGo'_ok _ _ _).trans (ih _ _ h)
            · simp only [hN, ite_false] at h ⊢; exact (headGo_ok _ _ _ (by omega)).trans (ih _ _ h)
/-- the counters written out: the nearest gives g-1, the others g-2 -/
def res : List Nat → List (Nat × Nat) → Nat × List (Nat × Nat)
  | [], l => (0, l) | [k], l => (k, l) | k :: ks, l => res ks ((5, k) :: l)
theorem res_ok (k ks l X) : (⟨R, blocks (k :: ks) (tape l X), []⟩ : C) = ph (res (k :: ks) l).1 (res (k :: ks) l).2 X := by
  induction ks generalizing k l with
  | nil => rfl
  | cons k' ks ih => exact ih k' ((5, k) :: l)
theorem stk_pile (gs : List Nat) (h : ∀ g ∈ gs, 2 ≤ g) : stk (gs.map (· - 2)) = pile gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have hg := h g (by simp)
    have := ih (fun x hx => h x (by simp [hx]))
    cases gs with
    | nil => show u (g-2+2) [] = _; rw [show g-2+2 = g by omega]; rfl
    | cons g' gs => show u (g-2+2) (t :: o :: stk ((g' :: gs).map (· - 2))) = _; rw [this, show g-2+2 = g by omega]; rfl
theorem home (g gs l X) (hg : 1 ≤ g) (h : ∀ g ∈ gs, 2 ≤ g) :
    To ⟨R, z :: t :: tape l X, o :: pile (g :: gs)⟩
       (ph (res ((g-1) :: gs.map (· - 2)) l).1 (res ((g-1) :: gs.map (· - 2)) l).2 X) := by
  have e : pile (g :: gs) = stk' ((g-1) :: gs.map (· - 2)) := by
    cases gs with
    | nil => show _ = u (g-1+1) []; rw [show g-1+1 = g by omega]; rfl
    | cons g' gs =>
      show _ = u (g-1+1) (t :: o :: stk ((g' :: gs).map (· - 2)))
      rw [stk_pile _ h, show g-1+1 = g by omega]; rfl
  rw [e, ← res_ok]; exact unwind _ _ _
def begin' (k : Nat) : S × Nat := if k % 3 = 0 then (.D, 4 * (k / 3) + 2) else (.H (k % 3 = 2), 4 * (k / 3) + 3)
theorem begin_ok (k X) : To ⟨R, z :: b 3 (o :: a k X), []⟩ ⟨B, out (begin' k).1 X, o :: o :: pile [(begin' k).2]⟩ := by
  have := (headIn (a k X)).trans (headGo_ok 2 k X (by omega))
  have e : headGo 2 k = begin' k := by unfold headGo begin'; split <;> simp <;> omega
  rw [e] at this; exact this
/-- **A phase in which a counter runs out**: the next list, for all lengths and any end X -/
theorem phase_stop (k l X g gs l') (h : go (begin' k).1 [(begin' k).2] l = .stop (g :: gs) l') (hg : 1 ≤ g) (hs : ∀ g ∈ gs, 2 ≤ g) :
    To (ph k l X) (ph (res ((g-1) :: gs.map (· - 2)) l').1 (res ((g-1) :: gs.map (· - 2)) l').2 X) := by
  obtain ⟨_, rfl, r⟩ := go_stop _ _ _ X _ _ h
  exact ((begin_ok k _).trans r).trans (home _ _ _ _ hg hs)
/-- the token run at the end of the list: from the end X, entered in state s, it takes c from the last counter and leaves Y -/
def EndRun (s : S) (X : W) (c : Nat) (Y : W) : Prop :=
  ∀ r, To ⟨B, out s X, o :: o :: u c (u 1 r)⟩ ⟨R, z :: t :: Y, o :: u 1 r⟩
/-- **A phase that reaches the end of the list** -/
theorem phase_tail (k l X s g gs c Y) (h : go (begin' k).1 [(begin' k).2] l = .tail s (g :: gs)) (he : EndRun s X c Y)
    (hg : c + 1 ≤ g) (hs : ∀ g ∈ gs, 2 ≤ g) :
    To (ph k l X) (ph (res ((g-c-1) :: gs.map (· - 2)) []).1 (res ((g-c-1) :: gs.map (· - 2)) []).2 Y) := by
  refine ((begin_ok k _).trans (go_tail _ _ _ X _ _ h)).trans ?_
  obtain ⟨F, e1, e2⟩ := pile_top g gs
  have : u g F = u c (u 1 (u (g-c-1) F)) := by
    have h1 := rep_add [z, z, o, o] 1 (g-c-1) F
    have h2 := rep_add [z, z, o, o] c (1+(g-c-1)) F
    rw [show c+(1+(g-c-1)) = g by omega, h1] at h2; exact h2
  rw [e1, this]; refine (he _).trans ?_
  have h1 : u 1 (u (g-c-1) F) = u (g-c) F := by
    have h1 := rep_add [z, z, o, o] 1 (g-c-1) F
    rw [show 1+(g-c-1) = g-c by omega] at h1; exact h1.symm
  rw [h1, ← e2]; exact home (g-c) gs [] Y (by omega) hs
/-- an end run follows from one run on a finite stack that never comes near its bottom -/
theorem endRun (s X c Y n) (h : it n ⟨B, out s X, o :: o :: u c (u 1 [])⟩ = some ⟨R, z :: t :: Y, o :: u 1 []⟩)
    (hr : ∀ i < n, ∀ x, it i ⟨B, out s X, o :: o :: u c (u 1 [])⟩ = some x → 3 ≤ x.r.length) : EndRun s X c Y := by
  intro r
  have := run_local r n hr h
  have e : ∀ c, u c (u 1 []) ++ r = u c (u 1 r) := by
    intro c; induction c with | zero => rfl | succ c ih => exact congrArg ([z, z, o, o] ++ ·) ih
  refine ⟨n, ?_⟩
  rw [← e c]; exact this
/-- the same for the halt: if the end run stops on token 2 in mode B, so does the whole phase -/
theorem halt_local (r : W) {c : C} (n l r0) (h : it n c = some ⟨B, t :: l, r0⟩)
    (hr : ∀ i < n, ∀ x, it i c = some x → 3 ≤ x.r.length) : it n ⟨c.m, c.l, c.r ++ r⟩ = some ⟨B, t :: l, r0 ++ r⟩ :=
  run_local r n hr h
end Phase
#print axioms Phase.event
#print axioms Phase.headEvent
#print axioms Phase.phase_stop
#print axioms Phase.phase_tail
#print axioms Phase.endRun
#print axioms Phase.jumpD
#print axioms Phase.jumpH
#print axioms Phase.jumpHead
