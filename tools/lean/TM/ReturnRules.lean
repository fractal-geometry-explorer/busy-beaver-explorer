import TM.ReturnSym

/-! # The rules behind the evaluator's plans, each checked symbolically -/

namespace TM.ReturnWalk

open TM St

abbrev as (s : Tape) : Tape := app [false, false, true] s

namespace R
/-- `01^(c0*ρ 0 + .. + c3*ρ 3 + c)`, and the same for `0111`. -/
def x (c0 c1 c2 c3 c : Nat) (t : SW) : SW := .cx ⟨[c0, c1, c2, c3], c⟩ t
def d (c0 c1 c2 c3 c : Nat) (t : SW) : SW := .cd ⟨[c0, c1, c2, c3], c⟩ t
def k (n : Nat) (t : SW) : SW := .cx ⟨[], n⟩ t
def a (t : SW) : SW := .b false (k 1 t)
def s : SW := .tl 0
def xa (t : SW) : SW := k 1 (a t)
def ma (t : SW) : SW := xa (a t)

-- `ρ 0`, `ρ 1`: halves of the lengths of the gaps; `ρ 2`, `ρ 3`: blocks done and to go
def middleX (p q : Nat) : SW := xa (x 2 0 2 0 (1+2*p) (a (.u (x 0 2 0 4 (1+4*q) (a (d 0 0 2 0 (2*p) s))))))
def middleD0 (p q : Nat) : SW := xa (x 2 0 2 0 (1+2*p) (a (.u (x 0 2 12 0 (12*p) (d 0 0 0 6 (6*q) s)))))
def middleD1 (p q : Nat) : SW := xa (x 2 0 2 0 (1+2*p) (a (.u (x 0 2 4 0 (1+4*p) (d 0 0 0 2 (2*q) s)))))
def afterD0 (p q : Nat) : SW := ma (x 2 0 2 0 (1+2*p) (a (x 0 2 18 0 (18*p) (d 0 0 0 8 (8*q) s))))
def afterD1 (p q : Nat) : SW := ma (x 2 0 2 0 (1+2*p) (a (x 0 2 18 0 (1+18*p) (d 0 0 0 8 (8*q) s))))
def maX (p q : Nat) : SW := ma (x 2 0 0 2 (2+2*q) (a (.cd ⟨[], 1⟩ (x 0 0 6 0 (6*p) s))))
def maD0 (p q : Nat) : SW := ma (x 2 0 16 0 (16*p) (d 0 0 0 6 (6*q) s))
def maD1 (p q : Nat) : SW := ma (x 2 0 24 0 (1+24*p) (d 0 0 0 10 (10*q) s))
def xaX (p q : Nat) : SW := xa (x 2 0 0 2 (2*q) (a (d 0 0 2 0 (2*p) s)))
def xaD0 (p q : Nat) : SW := xa (x 2 0 6 0 (6*p) (d 0 0 0 2 (2*q) s))
def xaD1 (p q : Nat) : SW := xa (x 2 0 14 0 (1+14*p) (d 0 0 0 6 (6*q) s))
def topD (p q : Nat) : SW := x 0 0 10 0 (10*p) (d 0 0 0 4 (4*q) s)
def block0 (p q r i : Nat) : SW := ma (x 2 0 0 0 (1+2*p) (a (x 0 2 0 0 (3+2*q) (a (k r (.tl i))))))
def block1 (p q r i : Nat) : SW := ma (x 2 0 0 0 (1+2*p) (a (x 0 2 0 0 (2*q) (a (.cd ⟨[], 2⟩ (k r (.tl i)))))))

end R

theorem xs_congr {n m s t} (h : n = m) (k : s = t) : xs n s = xs m t := by rw [h, k]
theorem ds_congr {n m s t} (h : n = m) (k : s = t) : ds n s = ds m t := by rw [h, k]
theorem as_congr {s t} (k : s = t) : as s = as t := by rw [k]

theorem xs_add (a b : Nat) (s : Tape) : xs (a + b) s = xs a (xs b s) := rep_add ..
theorem ds_add (a b : Nat) (s : Tape) : ds (a + b) s = ds a (ds b s) := rep_add ..

/-- `s`, `t` equal word by word, the lengths by linear arithmetic. -/
macro "words" : tactic => `(tactic| repeat first
  | with_reducible rfl | omega | with_reducible apply xs_congr | with_reducible apply ds_congr
  | with_reducible apply as_congr | with_reducible apply congrArg)

/-- A middle part that lets the head through both ways: A to the right, then F to the left, leave it as it was. -/
structure Mid (f : Tape → Tape) where
  g : Tape → Tape
  r : ∀ l r, Rch (RH A l (f r)) (RH A (g l) r)
  l : ∀ l r, Rch (LH F (g l) r) (LH F l (f r))

def Mid.id : Mid (fun s => s) := ⟨fun s => s, fun _ _ => .refl _, fun _ _ => .refl _⟩

theorem crossA2 (i : Nat) (l r : Tape) : Rch (RH A l (xs (2 * i) r)) (RH A (xs (2 * i) l) r) := by
  have := crossAB (2 * i) A (.inl rfl) l r
  rwa [show (2 * i % 2 == 1) = false by rw [Nat.mul_mod_right]; rfl] at this

/-- An even gap and `001` are such a part. -/
def Mid.gap {f} (m : Mid f) (i : Nat) : Mid (fun s => f (xs (2 * i) (as s))) where
  g s := app [false, true, true] (xs (2 * i) (m.g s))
  r l r := ((m.r l _).trans (crossA2 i _ _)).trans
    (show Rch (RH A (xs (2 * i) (m.g l)) (as r)) (RH A (app [false, true, true] (xs (2 * i) (m.g l))) r) from ⟨5, rfl⟩)
  l l r := ((show Rch (LH F (app [false, true, true] (xs (2 * i) (m.g l))) r) (LH F (xs (2 * i) (m.g l)) (as r)) from
    ⟨3, rfl⟩).trans (crossF _ _ _)).trans (m.l l _)

def nums (a b c d : Nat) : Nat → Nat
  | 0 => a | 1 => b | 2 => c | _ => d

/-- The unknowns: four numbers, a middle part and three tails. -/
def env (a b c d : Nat) {f} (m : Mid f) (s0 s1 s2 : Tape) : Env :=
  ⟨nums a b c d, fun | 0 => s0 | 1 => s1 | _ => s2, f, m.g⟩

theorem env_ok0 (a b c d f) (m : Mid f) (s) : (env a b c d m s s s).Ok 0 :=
  ⟨fun _ h => absurd h (Nat.not_lt_zero _), m.r, m.l⟩
theorem env_ok2 (a b c d f) (m : Mid f) {s0 s1 s2} (h : Ret s0 s1) (k : Ret s1 s2) : (env a b c d m s0 s1 s2).Ok 2 :=
  ⟨fun i hi => match i, hi with | 0, _ => h | 1, _ => k, m.r, m.l⟩

theorem ev_a (e s) : (R.a s).ev e false blank = as (s.ev e false blank) := by
  simp only [R.a, R.k, SW.ev, SW.cx_ok]; rfl

macro "rule" h:term : tactic => `(tactic| (
  have := $h
  simp only [R.middleX, R.middleD0, R.middleD1, R.afterD0, R.afterD1, R.maX, R.maD0, R.maD1, R.xaX, R.xaD0, R.xaD1,
    R.topD, R.block0, R.block1, R.xa, R.ma, R.x, R.d, R.k, R.s, ev_a, SW.cx_ok, SW.cd_ok, SW.ev, SN.val, lin, env, nums, Bool.false_eq_true, ite_false] at this
  refine this.congr rfl ?_ ?_ <;> words))

/-- `m` blocks one after the other. -/
theorem batch (c : Nat) (W : Nat → Nat → Tape) (h : ∀ p q, Pw c (W p (q + 1)) (W (p + 1) q)) (m : Nat) :
    Pw (c * m) (W 0 m) (W m 0) := by
  have : ∀ m i, Pw (c * m) (W i m) (W (i + m) 0) := by
    intro m
    induction m with
    | zero => intro i; exact .zero _
    | succ m ih =>
      intro i
      refine ((h i m).add (ih (i + 1))).congr ?_ rfl ?_
      · rw [Nat.mul_succ, Nat.add_comm]
      · rw [show i + 1 + m = i + (m + 1) by omega]
  have := this m 0
  rwa [Nat.zero_add] at this

abbrev xas (s : Tape) : Tape := xs 1 (as s)
abbrev mas (s : Tape) : Tape := xs 1 (as (as s))

section
variable (i j : Nat) (s : Tape)

theorem middleX {f} (M : Mid f) (m : Nat) :
    Pw (2 * m) (xas (xs (1 + 2 * i) (as (f (xs (1 + 2 * j + 4 * m) (as s))))))
      (xas (xs (1 + 2 * (i + m)) (as (f (xs (1 + 2 * j) (as (ds (2 * m) s))))))) := by
  refine batch 2 (fun p q => xas (xs (1 + 2 * (i + p)) (as (f (xs (1 + 2 * j + 4 * q) (as (ds (2 * p) s))))))) ?_ m
  intro p q
  rule sret_ok (show sret 0 2 (R.middleX 0 1) (R.middleX 1 0) = true by decide) (env_ok0 i j p q f M s)


theorem middleD0 {f} (M : Mid f) (m : Nat) :
    Pw (2 * m) (xas (xs (1 + 2 * (i + 0)) (as (f (xs (2 * j + 12 * 0) (ds (6 * m) s))))))
      (xas (xs (1 + 2 * (i + m)) (as (f (xs (2 * j + 12 * m) (ds (6 * 0) s)))))) := by
  refine (batch 2 (fun p q => xas (xs (1 + 2 * (i + p)) (as (f (xs (2 * j + 12 * p) (ds (6 * q) s)))))) ?_ m).congr rfl ?_ ?_
  · intro p q
    rule sret_ok (show sret 0 2 (R.middleD0 0 1) (R.middleD0 1 0) = true by decide) (env_ok0 i j p q f M s)
  all_goals words

theorem middleD1 {f} (M : Mid f) (m : Nat) :
    Pw (2 * m) (xas (xs (1 + 2 * (i + 0)) (as (f (xs (1 + 2 * j + 4 * 0) (ds (2 * m) s))))))
      (xas (xs (1 + 2 * (i + m)) (as (f (xs (1 + 2 * j + 4 * m) (ds (2 * 0) s)))))) := by
  refine (batch 2 (fun p q => xas (xs (1 + 2 * (i + p)) (as (f (xs (1 + 2 * j + 4 * p) (ds (2 * q) s)))))) ?_ m).congr rfl ?_ ?_
  · intro p q
    rule sret_ok (show sret 0 2 (R.middleD1 0 1) (R.middleD1 1 0) = true by decide) (env_ok0 i j p q f M s)
  all_goals words

theorem afterD0 (m : Nat) :
    Pw (4 * m) (mas (xs (1 + 2 * (i + 0)) (as (xs (2 * j + 18 * 0) (ds (8 * m) s)))))
      (mas (xs (1 + 2 * (i + m)) (as (xs (2 * j + 18 * m) (ds (8 * 0) s))))) := by
  refine (batch 4 (fun p q => mas (xs (1 + 2 * (i + p)) (as (xs (2 * j + 18 * p) (ds (8 * q) s))))) ?_ m).congr rfl ?_ ?_
  · intro p q
    rule sret_ok (show sret 0 4 (R.afterD0 0 1) (R.afterD0 1 0) = true by decide) (env_ok0 i j p q _ Mid.id s)
  all_goals words

theorem afterD1 (m : Nat) :
    Pw (4 * m) (mas (xs (1 + 2 * (i + 0)) (as (xs (1 + 2 * j + 18 * 0) (ds (8 * m) s)))))
      (mas (xs (1 + 2 * (i + m)) (as (xs (1 + 2 * j + 18 * m) (ds (8 * 0) s))))) := by
  refine (batch 4 (fun p q => mas (xs (1 + 2 * (i + p)) (as (xs (1 + 2 * j + 18 * p) (ds (8 * q) s))))) ?_ m).congr rfl ?_ ?_
  · intro p q
    rule sret_ok (show sret 0 4 (R.afterD1 0 1) (R.afterD1 1 0) = true by decide) (env_ok0 i j p q _ Mid.id s)
  all_goals words

theorem maX (m : Nat) :
    Pw (4 * m) (mas (xs (2 + 2 * i + 2 * m) (as (ds 1 (xs (6 * 0) s)))))
      (mas (xs (2 + 2 * i + 2 * 0) (as (ds 1 (xs (6 * m) s))))) := by
  refine (batch 4 (fun p q => mas (xs (2 + 2 * i + 2 * q) (as (ds 1 (xs (6 * p) s))))) ?_ m).congr rfl ?_ ?_
  · intro p q
    rule sret_ok (show sret 0 4 (R.maX 0 1) (R.maX 1 0) = true by decide) (env_ok0 i 0 p q _ Mid.id s)
  all_goals words

theorem maD0 (m : Nat) :
    Pw (4 * m) (mas (xs (2 * i + 16 * 0) (ds (6 * m) s)))
      (mas (xs (2 * i + 16 * m) (ds (6 * 0) s))) := by
  refine (batch 4 (fun p q => mas (xs (2 * i + 16 * p) (ds (6 * q) s))) ?_ m).congr rfl ?_ ?_
  · intro p q
    rule sret_ok (show sret 0 4 (R.maD0 0 1) (R.maD0 1 0) = true by decide) (env_ok0 i 0 p q _ Mid.id s)
  all_goals words

theorem maD1 (m : Nat) :
    Pw (4 * m) (mas (xs (1 + 2 * i + 24 * 0) (ds (10 * m) s)))
      (mas (xs (1 + 2 * i + 24 * m) (ds (10 * 0) s))) := by
  refine (batch 4 (fun p q => mas (xs (1 + 2 * i + 24 * p) (ds (10 * q) s))) ?_ m).congr rfl ?_ ?_
  · intro p q
    rule sret_ok (show sret 0 4 (R.maD1 0 1) (R.maD1 1 0) = true by decide) (env_ok0 i 0 p q _ Mid.id s)
  all_goals words

theorem xaX (m : Nat) :
    Pw (2 * m) (xas (xs (2 * i + 2 * m) (as (ds (2 * 0) s))))
      (xas (xs (2 * i + 2 * 0) (as (ds (2 * m) s)))) := by
  refine (batch 2 (fun p q => xas (xs (2 * i + 2 * q) (as (ds (2 * p) s)))) ?_ m).congr rfl ?_ ?_
  · intro p q
    rule sret_ok (show sret 0 2 (R.xaX 0 1) (R.xaX 1 0) = true by decide) (env_ok0 i 0 p q _ Mid.id s)
  all_goals words

theorem xaD0 (m : Nat) :
    Pw (2 * m) (xas (xs (2 * i + 6 * 0) (ds (2 * m) s)))
      (xas (xs (2 * i + 6 * m) (ds (2 * 0) s))) := by
  refine (batch 2 (fun p q => xas (xs (2 * i + 6 * p) (ds (2 * q) s))) ?_ m).congr rfl ?_ ?_
  · intro p q
    rule sret_ok (show sret 0 2 (R.xaD0 0 1) (R.xaD0 1 0) = true by decide) (env_ok0 i 0 p q _ Mid.id s)
  all_goals words

theorem xaD1 (m : Nat) :
    Pw (2 * m) (xas (xs (1 + 2 * i + 14 * 0) (ds (6 * m) s)))
      (xas (xs (1 + 2 * i + 14 * m) (ds (6 * 0) s))) := by
  refine (batch 2 (fun p q => xas (xs (1 + 2 * i + 14 * p) (ds (6 * q) s))) ?_ m).congr rfl ?_ ?_
  · intro p q
    rule sret_ok (show sret 0 2 (R.xaD1 0 1) (R.xaD1 1 0) = true by decide) (env_ok0 i 0 p q _ Mid.id s)
  all_goals words

theorem topD (m : Nat) :
    Pw (2 * m) (xs (10 * 0) (ds (4 * m) s))
      (xs (10 * m) (ds (4 * 0) s)) := by
  refine (batch 2 (fun p q => xs (10 * p) (ds (4 * q) s)) ?_ m).congr rfl ?_ ?_
  · intro p q
    rule sret_ok (show sret 0 2 (R.topD 0 1) (R.topD 1 0) = true by decide) (env_ok0 0 0 p q _ Mid.id s)
  all_goals words

end

theorem pass1 {s t} (h : Ret s t) : Ret (xs 2 s) (xs 2 t) := by
  have h' := sret_ok (show sret 1 1 (R.k 2 (.tl 0)) (R.k 2 (.tl 1)) = true by decide)
    (e := env 0 0 0 0 Mid.id s t t) ⟨fun i hi => match i, hi with | 0, _ => h, Mid.id.r, Mid.id.l⟩
  cases h' with | succ a b => cases b; exact a

/-- An even gap in front does not change the number of returns. -/
theorem pass (i : Nat) {n s t} (h : Pw n s t) : Pw n (xs (2 * i) s) (xs (2 * i) t) := by
  have two : ∀ {n s t}, Pw n s t → Pw n (xs 2 s) (xs 2 t) := by
    intro n s t h
    induction h with
    | zero => exact .zero _
    | succ r _ ih => exact .succ (pass1 r) ih
  induction i with
  | zero => exact h
  | succ i ih =>
    refine (two ih).congr rfl ?_ ?_ <;> rw [← xs_add] <;> words

/-- The prefix of the two rules that visit the tail twice in four returns. -/
def block (b : Bool) (i j k : Nat) (s : Tape) : Tape :=
  mas (xs (1 + 2 * i) (as (xs ((if b then 0 else 3) + 2 * j) (as (ds (if b then 2 else 0) (xs k s))))))

theorem block0 (i j k s) : block false i j k s = mas (xs (1 + 2 * i) (as (xs (3 + 2 * j) (as (xs k s))))) := rfl
theorem block1 (i j k s) : block true i j k s = mas (xs (1 + 2 * i) (as (xs (0 + 2 * j) (as (ds 2 (xs k s)))))) := rfl

theorem transfer1 (b : Bool) (i j : Nat) {s t} (h : Pw 2 s t) :
    Pw 4 (block b i (j + 1) 1 s) (block b (i + 1) j 3 t) := by
  obtain ⟨u, h, k⟩ := h.two
  cases b
  · rw [block0, block0]
    rule sret_ok (show sret 2 4 (R.block0 0 1 1 0) (R.block0 1 0 3 2) = true by decide) (env_ok2 i j 0 0 _ Mid.id h k)
  · rw [block1, block1]
    rule sret_ok (show sret 2 4 (R.block1 0 1 1 0) (R.block1 1 0 3 2) = true by decide) (env_ok2 i j 0 0 _ Mid.id h k)

/-- `2m` returns of the tail make `4m` returns of the whole. -/
theorem transfer (b : Bool) (m : Nat) : ∀ (i j : Nat) {s t}, Pw (2 * m) s t →
    Pw (4 * m) (block b i (j + m) 1 s) (block b (i + m) j (1 + 2 * m) t) := by
  induction m with
  | zero => intro i j s t h; cases h; exact .zero _
  | succ m ih =>
    intro i j s t h
    rw [show 2 * (m + 1) = 2 + 2 * m by omega] at h
    obtain ⟨u, h, k⟩ := h.split
    have a := transfer1 b i (j + m) h
    have c := ih (i + 1) j (pass 1 k)
    have e : ∀ i j k (s : Tape), block b i j k (xs (2 * 1) s) = block b i j (k + 2) s := by
      intro i j k s; simp only [block, xs_add]
    rw [e, e] at c
    refine (a.add c).congr (by omega) rfl ?_
    rw [show i + 1 + m = i + (m + 1) by omega, show 1 + 2 * m + 2 = 1 + 2 * (m + 1) by omega]

end TM.ReturnWalk
