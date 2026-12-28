import TM.ReturnRules

/-!
# The evaluator

Half tapes as words of run-length tokens, one return by simulation (`pass`), many returns by a plan (`planFor`), and
the recursion `run`.  `run_ok`: if `run f n w = some t`, then `n` returns turn `w` into `t`.  The plans are those of
busycoq's `Return436.v`; numbers are GMP numbers in compiled code.
-/

namespace TM.ReturnWalk

open TM St

/-- Tokens: bits, `n+1` times `01`, `n+1` times `0111`. -/
inductive Word where
  | nil
  | w0 (t : Word)
  | w1 (t : Word)
  | x (n : Nat) (t : Word)
  | d (n : Nat) (t : Word)
  deriving DecidableEq, Repr, Inhabited
open Word

/-- The half tape: the word, then `s`. -/
def Word.den (s : Tape) : Word → Tape
  | nil => s
  | w0 t => cons false (t.den s)
  | w1 t => cons true (t.den s)
  | x n t => xs (n + 1) (t.den s)
  | d n t => ds (n + 1) (t.den s)

@[inline] def putx (n : Nat) (w : Word) : Word := match n with
  | 0 => w
  | m + 1 => match w with
    | x k t => x (m + 1 + k) t
    | w => x m w
@[inline] def putd (n : Nat) (w : Word) : Word := match n with
  | 0 => w
  | m + 1 => match w with
    | d k t => d (m + 1 + k) t
    | w => d m w

@[simp] theorem putx_ok (n w s) : (putx n w).den s = xs n (w.den s) := by
  unfold putx
  split
  · rfl
  · split
    · simp only [Word.den]; rw [← xs_add, Nat.add_assoc]
    · rfl
@[simp] theorem putd_ok (n w s) : (putd n w).den s = ds n (w.den s) := by
  unfold putd
  split
  · rfl
  · split
    · simp only [Word.den]; rw [← ds_add, Nat.add_assoc]
    · rfl

/-- `putx (n+1)` without computing `n+1`. -/
@[inline] def consx (n : Nat) (w : Word) : Word := match w with
  | x k t => x (n + 1 + k) t
  | w => x n w
@[simp] theorem consx_ok (n w s) : (consx n w).den s = xs (n + 1) (w.den s) := by
  unfold consx
  split
  · simp only [Word.den]; rw [← xs_add, Nat.add_assoc (n + 1)]
  · rfl

/-- Even numbers (looks at the last limb only in compiled code). -/
@[inline] def isEven (n : Nat) : Bool := n &&& 1 == 0
theorem isEven_eq (n : Nat) : isEven n = (n % 2 == 0) := by rw [isEven, Nat.and_one_is_mod]

/-- A 0 in front. -/
def push0 : Word → Word
  | w1 (w1 (w1 t)) => putd 1 t
  | w1 t => consx 0 t
  | w => w0 w
@[simp] theorem push0_ok (w s) : (push0 w).den s = cons false (w.den s) := by
  unfold push0; split <;> simp [Word.den]

/-! ## One return -/

inductive Res where
  | ok (t : Word)
  | halt
  | fail
  deriving DecidableEq, Repr, Inhabited

/- One function for each state and side of the head; the number is fuel. -/
mutual
def rA : Nat → Word → Word → Res
  | 0, _, _ => .fail
  | f + 1, l, nil => rB f (w1 l) nil
  | f + 1, l, w0 t => rB f (w1 l) t
  | f + 1, l, w1 t => lF f l (push0 t)
  | f + 1, l, x n t => if isEven n then rB f (consx n l) t else rA f (consx n l) t
  | f + 1, l, d n t => rB f (w1 l) (w1 (w1 (w1 (putd n t))))
def rB : Nat → Word → Word → Res
  | 0, _, _ => .fail
  | f + 1, l, nil => rC f (push0 l) nil
  | f + 1, l, w0 t => rC f (push0 l) t
  | f + 1, l, w1 t => rB f (push0 l) t
  | f + 1, l, x n t => if isEven n then rA f (consx n l) t else rB f (consx n l) t
  | f + 1, l, d n t => rC f (push0 l) (w1 (w1 (w1 (putd n t))))
def rC : Nat → Word → Word → Res
  | 0, _, _ => .fail
  | f + 1, l, nil => lC f l (w1 nil)
  | f + 1, l, w0 t => lC f l (w1 t)
  | f + 1, l, w1 t => lD f l (w1 t)
  | f + 1, l, x n t => lC f l (w1 (w1 (putx n t)))
  | f + 1, l, d n t => lC f l (w1 (w1 (w1 (w1 (putd n t)))))
def rD : Nat → Word → Word → Res
  | 0, _, _ => .fail
  | f + 1, l, nil => rE f (w1 l) nil
  | f + 1, l, w0 t => rE f (w1 l) t
  | f + 1, l, w1 t => rD f (push0 l) t
  | f + 1, l, x n t => rE f (w1 l) (w1 (putx n t))
  | f + 1, l, d n t => rE f (w1 l) (w1 (w1 (w1 (putd n t))))
def rE : Nat → Word → Word → Res
  | 0, _, _ => .fail
  | f + 1, l, w1 t => rA f (push0 l) t
  | _ + 1, _, _ => .halt
def lA : Nat → Word → Word → Res
  | 0, _, _ => .fail
  | _ + 1, nil, w1 (x n t) => .ok (putx n t)
  | _ + 1, nil, _ => .fail
  | f + 1, w0 t, r => rB f (w1 t) r
  | f + 1, w1 t, r => lF f t (push0 r)
  | f + 1, x n t, r => rB f (w1 (w1 (putx n t))) r
  | f + 1, d n t, r => rB f (w1 (w1 (w1 (w1 (putd n t))))) r
def lC : Nat → Word → Word → Res
  | 0, _, _ => .fail
  | _ + 1, nil, _ => .fail
  | f + 1, w0 t, r => lC f t (w1 r)
  | f + 1, w1 t, r => lD f t (w1 r)
  | f + 1, x n t, r => lC f (w1 (putx n t)) (w1 r)
  | f + 1, d n t, r => lC f (w1 (w1 (w1 (putd n t)))) (w1 r)
def lD : Nat → Word → Word → Res
  | 0, _, _ => .fail
  | _ + 1, nil, _ => .fail
  | f + 1, w0 t, r => rE f (w1 t) r
  | f + 1, w1 t, r => rD f (push0 t) r
  | f + 1, x n t, r => rE f (w1 (w1 (putx n t))) r
  | f + 1, d n t, r => rE f (w1 (w1 (w1 (w1 (putd n t))))) r
def lF : Nat → Word → Word → Res
  | 0, _, _ => .fail
  | _ + 1, nil, _ => .fail
  | f + 1, w0 t, r => lA f t (w1 r)
  | f + 1, w1 t, r => lF f t (push0 r)
  | f + 1, x n t, r => lF f t (consx n r)
  | f + 1, d n t, r => lA f (w1 (w1 (w1 (putd n t)))) (w1 r)
end

/-- What the result of a simulation says about the configuration it started from; `L` is behind the left wall. -/
def Good (L : Tape) (c : Config) : Res → Prop
  | .ok t => Rch c (LH A L (cons true (xs 1 (t.den blank))))
  | .halt => Halts tm c
  | .fail => True

theorem Good.pre {L c c' r} (h : Rch c c') (k : Good L c' r) : Good L c r := by
  cases r
  · exact h.trans k
  · exact h.halts k
  · trivial

theorem stepR (q : St) (l r : Tape) (w : Bool) (q' : St) (s : Bool) (h : tm q s = some (w, .R, q')) :
    Rch (RH q l (cons s r)) (RH q' (cons w l) r) := step1 q l s r w .R q' h
theorem stepL (q : St) (l r : Tape) (w : Bool) (q' : St) (s : Bool) (h : tm q s = some (w, .L, q')) :
    Rch (RH q l (cons s r)) (LH q' l (cons w r)) := step1 q l s r w .L q' h

theorem cross_ok (n : Nat) (q : St) (hq : q = A ∨ q = B) (l r : Tape) :
    Rch (RH q l (xs (n + 1) r)) (RH (sw (n % 2 == 0) q) (xs (n + 1) l) r) := by
  have := crossAB (n + 1) q hq l r
  rwa [show ((n + 1) % 2 == 1) = (n % 2 == 0) by
    have : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases this with h | h <;> simp [h, Nat.add_mod]] at this

theorem xs_peel (n s) : xs (n + 1) s = cons false (cons true (xs n s)) := rfl
theorem ds_peel (n s) : ds (n + 1) s = cons false (cons true (cons true (cons true (ds n s)))) := rfl

/-- All nine functions, for one amount of fuel. -/
def AllOk (f : Nat) : Prop := ∀ (L : Tape) (l r : Word),
  Good L (RH A (l.den L) (r.den blank)) (rA f l r) ∧ Good L (RH B (l.den L) (r.den blank)) (rB f l r) ∧
  Good L (RH C (l.den L) (r.den blank)) (rC f l r) ∧ Good L (RH D (l.den L) (r.den blank)) (rD f l r) ∧
  Good L (RH E (l.den L) (r.den blank)) (rE f l r) ∧ Good L (LH A (l.den L) (r.den blank)) (lA f l r) ∧
  Good L (LH C (l.den L) (r.den blank)) (lC f l r) ∧ Good L (LH D (l.den L) (r.den blank)) (lD f l r) ∧
  Good L (LH F (l.den L) (r.den blank)) (lF f l r)

theorem halt_E (l r : Tape) : Halts tm (RH E l (cons false r)) := ⟨0, _, rfl, rfl⟩

theorem all_ok (f : Nat) : AllOk f := by
  induction f with
  | zero => intro L l r; simp [rA, rB, rC, rD, rE, lA, lC, lD, lF, Good]
  | succ f ih =>
    intro L l r
    have hA := fun l r => (ih L l r).1
    have hB := fun l r => (ih L l r).2.1
    have hC := fun l r => (ih L l r).2.2.1
    have hD := fun l r => (ih L l r).2.2.2.1
    have hE := fun l r => (ih L l r).2.2.2.2.1
    have kA := fun l r => (ih L l r).2.2.2.2.2.1
    have kC := fun l r => (ih L l r).2.2.2.2.2.2.1
    have kD := fun l r => (ih L l r).2.2.2.2.2.2.2.1
    have kF := fun l r => (ih L l r).2.2.2.2.2.2.2.2
    have nb : (nil : Word).den blank = cons false ((nil : Word).den blank) := cons_false_blank.symm
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · cases r
      · rw [nb]; exact .pre (stepR A _ _ true B false rfl) (hB (w1 l) nil)
      · exact .pre (stepR A _ _ true B false rfl) (hB (w1 l) _)
      · rename_i t; have := kF l (push0 t); rw [push0_ok] at this; exact .pre (stepL A _ _ false F true rfl) this
      · rename_i n t
        have c := cross_ok n A (.inl rfl) (l.den L) (t.den blank)
        rw [rA, isEven_eq]
        split
        · rename_i h; rw [h] at c; have := hB (consx n l) t; rw [consx_ok] at this; exact .pre c this
        · rename_i h; rw [Bool.not_eq_true] at h; rw [h] at c
          have := hA (consx n l) t; rw [consx_ok] at this; exact .pre c this
      · rename_i n t
        have := hB (w1 l) (w1 (w1 (w1 (putd n t)))); simp only [Word.den, putd_ok] at this
        exact .pre (stepR A _ _ true B false rfl) this
    · cases r
      · rw [nb]; have := hC (push0 l) nil; rw [push0_ok] at this; exact .pre (stepR B _ _ false C false rfl) this
      · rename_i t; have := hC (push0 l) t; rw [push0_ok] at this; exact .pre (stepR B _ _ false C false rfl) this
      · rename_i t; have := hB (push0 l) t; rw [push0_ok] at this; exact .pre (stepR B _ _ false B true rfl) this
      · rename_i n t
        have c := cross_ok n B (.inr rfl) (l.den L) (t.den blank)
        rw [rB, isEven_eq]
        split
        · rename_i h; rw [h] at c; have := hA (consx n l) t; rw [consx_ok] at this; exact .pre c this
        · rename_i h; rw [Bool.not_eq_true] at h; rw [h] at c
          have := hB (consx n l) t; rw [consx_ok] at this; exact .pre c this
      · rename_i n t
        have := hC (push0 l) (w1 (w1 (w1 (putd n t)))); simp only [Word.den, putd_ok, push0_ok] at this
        exact .pre (stepR B _ _ false C false rfl) this
    · cases r
      · rw [nb]; exact .pre (stepL C _ _ true C false rfl) (kC l (w1 nil))
      · exact .pre (stepL C _ _ true C false rfl) (kC l (w1 _))
      · exact .pre (stepL C _ _ true D true rfl) (kD l (w1 _))
      · rename_i n t
        have := kC l (w1 (w1 (putx n t))); simp only [Word.den, putx_ok] at this
        exact .pre (stepL C _ _ true C false rfl) this
      · rename_i n t
        have := kC l (w1 (w1 (w1 (w1 (putd n t))))); simp only [Word.den, putd_ok] at this
        exact .pre (stepL C _ _ true C false rfl) this
    · cases r
      · rw [nb]; exact .pre (stepR D _ _ true E false rfl) (hE (w1 l) nil)
      · exact .pre (stepR D _ _ true E false rfl) (hE (w1 l) _)
      · rename_i t; have := hD (push0 l) t; rw [push0_ok] at this; exact .pre (stepR D _ _ false D true rfl) this
      · rename_i n t
        have := hE (w1 l) (w1 (putx n t)); simp only [Word.den, putx_ok] at this
        exact .pre (stepR D _ _ true E false rfl) this
      · rename_i n t
        have := hE (w1 l) (w1 (w1 (w1 (putd n t)))); simp only [Word.den, putd_ok] at this
        exact .pre (stepR D _ _ true E false rfl) this
    · cases r
      · rw [nb]; exact halt_E _ _
      · exact halt_E _ _
      · rename_i t; have := hA (push0 l) t; rw [push0_ok] at this; exact .pre (stepR E _ _ false A true rfl) this
      · exact halt_E _ _
      · exact halt_E _ _
    · cases l
      · unfold lA
        split <;> simp_all [Good]
        apply Rch.of_eq
        simp only [Word.den]
        rfl
      · exact .pre (stepR A _ _ true B false rfl) (hB (w1 _) r)
      · rename_i t; have := kF t (push0 r); rw [push0_ok] at this; exact .pre (stepL A _ _ false F true rfl) this
      · rename_i n t
        have := hB (w1 (w1 (putx n t))) r; simp only [Word.den, putx_ok] at this
        exact .pre (stepR A _ _ true B false rfl) this
      · rename_i n t
        have := hB (w1 (w1 (w1 (w1 (putd n t))))) r; simp only [Word.den, putd_ok] at this
        exact .pre (stepR A _ _ true B false rfl) this
    · cases l
      · trivial
      · exact .pre (stepL C _ _ true C false rfl) (kC _ (w1 r))
      · exact .pre (stepL C _ _ true D true rfl) (kD _ (w1 r))
      · rename_i n t
        have := kC (w1 (putx n t)) (w1 r); simp only [Word.den, putx_ok] at this
        exact .pre (stepL C _ _ true C false rfl) this
      · rename_i n t
        have := kC (w1 (w1 (w1 (putd n t)))) (w1 r); simp only [Word.den, putd_ok] at this
        exact .pre (stepL C _ _ true C false rfl) this
    · cases l
      · trivial
      · exact .pre (stepR D _ _ true E false rfl) (hE (w1 _) r)
      · rename_i t; have := hD (push0 t) r; rw [push0_ok] at this; exact .pre (stepR D _ _ false D true rfl) this
      · rename_i n t
        have := hE (w1 (w1 (putx n t))) r; simp only [Word.den, putx_ok] at this
        exact .pre (stepR D _ _ true E false rfl) this
      · rename_i n t
        have := hE (w1 (w1 (w1 (w1 (putd n t))))) r; simp only [Word.den, putd_ok] at this
        exact .pre (stepR D _ _ true E false rfl) this
    · cases l
      · trivial
      · exact .pre (stepL F _ _ true A false rfl) (kA _ (w1 r))
      · rename_i t; have := kF t (push0 r); rw [push0_ok] at this; exact .pre (stepL F _ _ false F true rfl) this
      · rename_i n t
        have := kF t (consx n r); rw [consx_ok] at this
        exact .pre (crossF (n + 1) (t.den L) (r.den blank)) this
      · rename_i n t
        have := kA (w1 (w1 (w1 (putd n t)))) (w1 r); simp only [Word.den, putd_ok] at this
        exact .pre (stepL F _ _ true A false rfl) this

/-- One return of the word `w`. -/
def single (w : Word) : Res := rA 1000000000 (x 1 (w0 nil)) w

theorem single_ok {w t} (h : single w = .ok t) : Ret (w.den blank) (t.den blank) := by
  intro L
  have := (all_ok 1000000000 L (x 1 (w0 nil)) w).1
  rw [show rA 1000000000 (x 1 (w0 nil)) w = .ok t from h] at this
  exact this

theorem single_halt {w} (h : single w = .halt) : Halts tm (RH A (xs 2 (cons false blank)) (w.den blank)) := by
  have := (all_ok 1000000000 blank (x 1 (w0 nil)) w).1
  rw [show rA 1000000000 (x 1 (w0 nil)) w = .halt from h] at this
  exact this

/-! ## Many returns at once -/

def wa (w : Word) : Word := w0 (putx 1 w)
def wxa (v : Nat) (w : Word) : Word := x 0 (w0 (x v w))
def wma (w : Word) : Word := wxa 0 (wa w)
@[simp] theorem wa_ok (w s) : (wa w).den s = as (w.den s) := by simp only [wa, Word.den, putx_ok]; rfl
@[simp] theorem wxa_ok (v w s) : (wxa v w).den s = xas (xs v (w.den s)) := rfl
@[simp] theorem wma_ok (w s) : (wma w).den s = mas (w.den s) := by simp only [wma, wxa_ok, wa_ok]; rfl

/-- A plan: nothing, `c` returns directly, or `c` returns through `k` returns of a shorter word. -/
inductive Plan where
  | skip
  | direct (c : Nat) (v : Unit → Word)
  | nested (c k : Nat) (v : Word) (f : Word → Word)

def Plan.Ok (s : Tape) : Plan → Prop
  | .skip => True
  | .direct c v => c ≠ 0 → Pw c s ((v ()).den blank)
  | .nested c k v f => c ≠ 0 → ∀ t : Word, Pw k (v.den blank) (t.den blank) → Pw c s ((f t).den blank)

/-- At most `cap - 1` blocks (`cap = 0`: no bound) out of `m`. -/
def blocks (cap m : Nat) : Nat := if cap == 0 then m else min (cap - 1) m
def half (cap : Nat) : Nat := if cap == 0 then 0 else (cap - 1) / 2 + 1
theorem blocks_le (cap m) : blocks cap m ≤ m := by unfold blocks; split <;> omega

/-- `m` groups of `d` blocks `0111`, each used in `c` returns, make `(2*d+c)*m` blocks `01`, `e*m` of them in front. -/
def drain (cap c d e j k : Nat) (r : Word) (f : Nat → Nat → Word → Word) : Plan :=
  let m := blocks cap ((k + 1) / d)
  .direct (c * m) (fun _ => f (e * m) (j + (2 * d + c - e) * m) (putd (k + 1 - d * m) r))

def afterMiddle (cap v : Nat) (f : Word → Word) (j : Nat) : Word → Plan
  | w0 (x k r) =>
    if isEven j then afterMiddle cap v (fun s => f (putx j (wa s))) k r else
    let m := blocks cap (j / 4)
    .direct (2 * m) (fun _ => wxa (v + 2 * m) (wa (f (putx (j - 4 * m) (wa (putd (2 * m) (putx k r)))))))
  | d k r => drain cap 2 (if isEven j then 6 else 2) 2 j k r (fun i j s => wxa (v + i) (wa (f (putx j s))))
  | _ => .skip

def carry (b : Bool) (cap v j : Nat) (t : Word) : Plan :=
  let m := blocks cap ((if b then j else j - 3) / 2)
  .nested (4 * m) (2 * m) t (fun r =>
    wma (putx (v + 2 * m) (wa (putx (j - 2 * m) (wa (putd (if b then 2 else 0) (putx (1 + 2 * m) r)))))))

def afterA (cap v j : Nat) : Word → Plan
  | d k t => drain cap 4 8 2 j k t (fun i j s => wma (putx (v + i) (wa (putx j s))))
  | w0 (x k t) =>
    if isEven j then
      match k, t with
      | 0, d 1 (x i r) => carry true cap v j (putx i r)
      | _, _ => .skip
    else match k with
      | 0 => .skip
      | k + 1 => carry false cap v j (putx k t)
  | _ => .skip

def atMa (cap v : Nat) : Word → Plan
  | w0 (x j t) =>
    if isEven v then
      match j, t with
      | 0, d k r =>
        let m := blocks cap ((v - 2) / 2)
        .direct (4 * m) (fun _ => wma (putx (v - 2 * m) (wa (putd 1 (putx (6 * m) (putd k r))))))
      | _, _ => .skip
    else afterA cap v j t
  | d k r => drain cap 4 (if isEven v then 6 else 10) 0 v k r (fun _ j s => wma (putx j s))
  | _ => .skip

def atXa (cap v : Nat) : Word → Plan
  | w0 (x j t) =>
    if v == 0 then atMa (half cap) j t
    else if isEven v then
      let m := blocks cap (v / 2)
      .direct (2 * m) (fun _ => wxa (v - 2 * m) (wa (putd (2 * m) (putx j t))))
    else afterMiddle cap v (fun s => s) j t
  | d k t => drain cap 2 (if isEven v then 2 else 6) 0 v k t (fun _ => wxa)
  | _ => .skip

/-- A plan for at most `n` returns of `w` (`cap = n + 1`), or one that ignores `n` (`cap = 0`). -/
def planFor (cap n : Nat) : Word → Plan
  | x v t =>
    if v == 0 then match t with
      | w0 (x j r) => atXa (half cap) j r
      | _ => .skip
    else if !isEven v then .nested n n t (putx (v + 1)) else .nested n n (x 0 t) (putx v)
  | d v t => drain (half cap) 2 4 0 0 v t (fun _ => putx)
  | _ => .skip

theorem par (n : Nat) : isEven n = true ∧ n = 2 * (n / 2) ∨ isEven n = false ∧ n = 1 + 2 * (n / 2) := by
  rw [isEven_eq]
  have h : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases h with h | h
  · left; simp [h]; omega
  · right; simp [h]; omega

theorem cons_xs (k s) : cons false (xs (k + 1) s) = as (xs k s) := rfl

macro "decode" : tactic => `(tactic| (
  try simp only [Word.den, wa_ok, wxa_ok, wma_ok, putx_ok, putd_ok, cons_xs, xas, mas, Nat.mul_zero, rep_zero]
  try words))

theorem afterMiddle_ok (cap v : Nat) (hv : v = 1 + 2 * (v / 2)) : ∀ (t : Word) (j : Nat) (f : Word → Word)
    (H : Tape → Tape) (_ : Mid H) (_ : ∀ w, (f w).den blank = H (w.den blank)),
    (afterMiddle cap v f j t).Ok (xas (xs v (as (H (xs j (t.den blank))))))
  | .nil, _, _, _, _, _ => trivial
  | w1 _, _, _, _, _, _ => trivial
  | x _ _, _, _, _, _, _ => trivial
  | w0 .nil, _, _, _, _, _ => trivial
  | w0 (w0 _), _, _, _, _, _ => trivial
  | w0 (w1 _), _, _, _, _, _ => trivial
  | w0 (d _ _), _, _, _, _, _ => trivial
  | w0 (x k r), j, f, H, M, hf => by
    rw [afterMiddle]
    rcases par j with ⟨h, e⟩ | ⟨h, e⟩ <;> rw [h]
    · have := afterMiddle_ok cap v hv r k (fun s => f (putx j (wa s))) _ (M.gap (j / 2)) (by
        intro w; rw [hf, putx_ok, wa_ok, ← e])
      rw [← e] at this
      exact this
    · have hb := blocks_le cap (j / 4)
      simp only [Bool.false_eq_true, ite_false]
      generalize blocks cap (j / 4) = m at *
      intro _
      refine (middleX (v / 2) (j / 2 - 2 * m) (xs k (r.den blank)) M m).congr rfl ?_ ?_
      · decode
      · simp only [wxa_ok, wa_ok, hf]; decode
  | d k r, j, f, H, M, hf => by
    rw [afterMiddle]
    rcases par j with ⟨h, e⟩ | ⟨h, e⟩ <;> rw [h] <;>
      simp only [drain, Bool.false_eq_true, ite_false, ite_true] <;> intro _
    · have hb := blocks_le cap ((k + 1) / 6)
      generalize blocks cap ((k + 1) / 6) = m at *
      refine (middleD0 (v / 2) (j / 2) (ds (k + 1 - 6 * m) (r.den blank)) M m).congr rfl ?_ ?_
      · rw [← ds_add]; decode
      · simp only [wxa_ok, wa_ok, hf]; decode
    · have hb := blocks_le cap ((k + 1) / 2)
      generalize blocks cap ((k + 1) / 2) = m at *
      refine (middleD1 (v / 2) (j / 2) (ds (k + 1 - 2 * m) (r.den blank)) M m).congr rfl ?_ ?_
      · rw [← ds_add]; decode
      · simp only [wxa_ok, wa_ok, hf]; decode

theorem afterA_ok (cap v j : Nat) (hv : v = 1 + 2 * (v / 2)) (w : Word) :
    (afterA cap v j w).Ok (mas (xs v (as (xs j (w.den blank))))) := by
  unfold afterA
  split
  · rename_i k t
    have hb := blocks_le cap ((k + 1) / 8)
    unfold drain
    generalize blocks cap ((k + 1) / 8) = m at *
    intro _
    rcases par j with ⟨-, e⟩ | ⟨-, e⟩
    · refine (afterD0 (v / 2) (j / 2) (ds (k + 1 - 8 * m) (t.den blank)) m).congr rfl ?_ ?_
      · rw [← ds_add]; decode
      · decode
    · refine (afterD1 (v / 2) (j / 2) (ds (k + 1 - 8 * m) (t.den blank)) m).congr rfl ?_ ?_
      · rw [← ds_add]; decode
      · decode
  · rename_i k t
    rcases par j with ⟨h, e⟩ | ⟨h, e⟩ <;> rw [h]
    · simp only [ite_true]
      split
      · rename_i i r
        unfold carry
        have hb := blocks_le cap (j / 2)
        simp only [ite_true]
        generalize blocks cap (j / 2) = m at *
        intro _ t ht
        refine (transfer true m (v / 2) (j / 2 - m) ht).congr rfl ?_ ?_
        · rw [block1, putx_ok, ← xs_add]; decode
        · rw [block1]; decode
      · trivial
    · simp only [Bool.false_eq_true, ite_false]
      split
      · trivial
      · rename_i k
        unfold carry
        have hb := blocks_le cap ((j - 3) / 2)
        simp only [Bool.false_eq_true, ite_false]
        generalize blocks cap ((j - 3) / 2) = m at *
        intro _ t ht
        refine (transfer false m (v / 2) (j / 2 - 1 - m) ht).congr rfl ?_ ?_
        · rw [block0, putx_ok, ← xs_add]; decode
        · rw [block0]; decode
  · trivial

theorem atMa_ok (cap v : Nat) (w : Word) : (atMa cap v w).Ok (mas (xs v (w.den blank))) := by
  unfold atMa
  split
  · rename_i j t
    rcases par v with ⟨h, e⟩ | ⟨h, e⟩ <;> rw [h]
    · simp only [ite_true]
      split
      · rename_i k r
        have hb := blocks_le cap ((v - 2) / 2)
        generalize blocks cap ((v - 2) / 2) = m at *
        intro _
        refine (maX (v / 2 - 1 - m) (ds k (r.den blank)) m).congr rfl ?_ ?_
        · rw [show xs (6 * 0) (ds k (r.den blank)) = ds k (r.den blank) from rfl, ← ds_add]; decode
        · decode
      · trivial
    · simp only [Bool.false_eq_true, ite_false]
      exact afterA_ok cap v j e t
  · rename_i k r
    rcases par v with ⟨h, e⟩ | ⟨h, e⟩ <;> rw [h] <;>
      simp only [drain, Bool.false_eq_true, ite_false, ite_true] <;> intro _
    · have hb := blocks_le cap ((k + 1) / 6)
      generalize blocks cap ((k + 1) / 6) = m at *
      refine (maD0 (v / 2) (ds (k + 1 - 6 * m) (r.den blank)) m).congr rfl ?_ ?_
      · rw [← ds_add]; decode
      · decode
    · have hb := blocks_le cap ((k + 1) / 10)
      generalize blocks cap ((k + 1) / 10) = m at *
      refine (maD1 (v / 2) (ds (k + 1 - 10 * m) (r.den blank)) m).congr rfl ?_ ?_
      · rw [← ds_add]; decode
      · decode
  · trivial

theorem atXa_ok (cap v : Nat) (w : Word) : (atXa cap v w).Ok (xas (xs v (w.den blank))) := by
  unfold atXa
  split
  · rename_i j t
    split
    · rename_i h
      simp only [beq_iff_eq] at h
      subst h
      exact atMa_ok (half cap) j t
    · rcases par v with ⟨h, e⟩ | ⟨h, e⟩ <;> rw [h]
      · have hb := blocks_le cap (v / 2)
        simp only [ite_true]
        generalize blocks cap (v / 2) = m at *
        intro _
        refine (xaX (v / 2 - m) (xs j (t.den blank)) m).congr rfl ?_ ?_ <;> decode
      · simp only [Bool.false_eq_true, ite_false]
        exact afterMiddle_ok cap v e t j (fun s => s) (fun s => s) Mid.id (fun _ => rfl)
  · rename_i k t
    rcases par v with ⟨h, e⟩ | ⟨h, e⟩ <;> rw [h] <;>
      simp only [drain, Bool.false_eq_true, ite_false, ite_true] <;> intro _
    · have hb := blocks_le cap ((k + 1) / 2)
      generalize blocks cap ((k + 1) / 2) = m at *
      refine (xaD0 (v / 2) (ds (k + 1 - 2 * m) (t.den blank)) m).congr rfl ?_ ?_
      · rw [← ds_add]; decode
      · decode
    · have hb := blocks_le cap ((k + 1) / 6)
      generalize blocks cap ((k + 1) / 6) = m at *
      refine (xaD1 (v / 2) (ds (k + 1 - 6 * m) (t.den blank)) m).congr rfl ?_ ?_
      · rw [← ds_add]; decode
      · decode
  · trivial

theorem plan_ok (cap n : Nat) (w : Word) : (planFor cap n w).Ok (w.den blank) := by
  unfold planFor
  split
  · rename_i v t
    split
    · rename_i h
      simp only [beq_iff_eq] at h
      subst h
      split
      · exact atXa_ok _ _ _
      · trivial
    · rcases par v with ⟨h, e⟩ | ⟨h, e⟩ <;> rw [h]
      rotate_left
      · intro _ u hu
        refine (pass ((v + 1) / 2) hu).congr rfl ?_ ?_ <;> decode
      · intro _ u hu
        refine (pass (v / 2) hu).congr rfl ?_ ?_
        · simp only [Word.den]; rw [← xs_add]; words
        · decode
  · rename_i v t
    have hb := blocks_le (half cap) ((v + 1) / 4)
    unfold drain
    generalize blocks (half cap) ((v + 1) / 4) = m at *
    intro _
    refine (topD (ds (v + 1 - 4 * m) (t.den blank)) m).congr rfl ?_ ?_
    · rw [show ∀ s, xs (10 * 0) s = s from fun _ => rfl, ← ds_add]; decode
    · decode
  · trivial

/-! ## The recursion -/

/-- `n` returns of `w`; the first number bounds the depth of the recursion. -/
def run : Nat → Nat → Word → Option Word
  | 0, _, _ => none
  | f + 1, n, w =>
    if n == 0 then some w else
    match planFor 0 n w with
    | .direct c v =>
      if c != 0 && Nat.ble c n then run f (n - c) (v ()) else
      match planFor (n + 1) n w with
      | .direct c v =>
        if c != 0 && Nat.ble c n then run f (n - c) (v ()) else
        match single w with
        | .ok t => run f (n - 1) t
        | _ => none
      | _ => match single w with
        | .ok t => run f (n - 1) t
        | _ => none
    | .nested c k v g =>
      if c != 0 && Nat.ble c n then
        match run f k v with
        | some t => run f (n - c) (g t)
        | none => none
      else
      match planFor (n + 1) n w with
      | .nested c k v g =>
        if c != 0 && Nat.ble c n then
          match run f k v with
          | some t => run f (n - c) (g t)
          | none => none
        else
        match single w with
        | .ok t => run f (n - 1) t
        | _ => none
      | _ => match single w with
        | .ok t => run f (n - 1) t
        | _ => none
    | .skip => match single w with
      | .ok t => run f (n - 1) t
      | _ => none

theorem run_ok : ∀ {f n w t}, run f n w = some t → Pw n (w.den blank) (t.den blank)
  | 0, _, _, _, h => by cases h
  | f + 1, n, w, t, h => by
    rw [run] at h
    split at h
    · rename_i e
      simp only [beq_iff_eq] at e
      cases h; rw [e]; exact .zero _
    · rename_i e
      simp only [beq_iff_eq] at e
      have one : (match single w with | .ok t => run f (n - 1) t | _ => none) = some t →
          Pw n (w.den blank) (t.den blank) := by
        intro h
        split at h
        · rename_i u hu
          have := Pw.succ (single_ok hu) (run_ok h)
          rwa [show n - 1 + 1 = n by omega] at this
        · cases h
      have dir : ∀ cap c v, planFor cap n w = .direct c v → (c != 0 && Nat.ble c n) = true → run f (n - c) (v ()) = some t →
          Pw n (w.den blank) (t.den blank) := by
        intro cap c v hp hc h
        have p := plan_ok cap n w
        rw [hp] at p
        simp only [Bool.and_eq_true, bne_iff_ne, Nat.ble_eq] at hc
        exact ((p hc.1).add (run_ok h)).congr (by omega) rfl rfl
      have nes : ∀ cap c k v g, planFor cap n w = .nested c k v g → (c != 0 && Nat.ble c n) = true →
          (match run f k v with | some t => run f (n - c) (g t) | none => none) = some t →
          Pw n (w.den blank) (t.den blank) := by
        intro cap c k v g hp hc h
        have p := plan_ok cap n w
        rw [hp] at p
        simp only [Bool.and_eq_true, bne_iff_ne, Nat.ble_eq] at hc
        split at h
        · rename_i u hu
          exact ((p hc.1 u (run_ok hu)).add (run_ok h)).congr (by omega) rfl rfl
        · cases h
      split at h
      · rename_i c v hp
        split at h
        · exact dir _ _ _ hp ‹_› h
        · split at h
          · rename_i hp'
            split at h
            · exact dir _ _ _ hp' ‹_› h
            · exact one h
          · exact one h
      · rename_i c k v g hp
        split at h
        · exact nes _ _ _ _ _ hp ‹_› h
        · split at h
          · rename_i hp'
            split at h
            · exact nes _ _ _ _ _ hp' ‹_› h
            · exact one h
          · exact one h
      · exact one h

/-! ## The halt -/

/-- The word is `t` returns after the word `s`. -/
def After (s : Word) (n : Nat) (t : Word) : Prop := Pw n (s.den blank) (t.den blank)

theorem After.zero (s) : After s 0 s := Pw.zero _
theorem After.step {s n t f m u} (h : After s n t) (k : run f m t = some u) : After s (n + m) u := h.add (run_ok k)

theorem halts_of_after {s n t} (h : After s n t) (k : single t = .halt) :
    Halts tm (RH A (xs 2 (cons false blank)) (s.den blank)) := h.run.halts (single_halt k)

/-- `n` returns from `s`, then the halt. -/
def check (f n : Nat) (s : Word) : Bool := match run f n s with
  | some t => single t == .halt
  | none => false

theorem check_ok {f n s} (h : check f n s = true) : Halts tm (RH A (xs 2 (cons false blank)) (s.den blank)) := by
  unfold check at h
  split at h
  · rename_i t ht
    exact halts_of_after ((After.zero s).step ht) (by simpa using h)
  · cases h

end TM.ReturnWalk
