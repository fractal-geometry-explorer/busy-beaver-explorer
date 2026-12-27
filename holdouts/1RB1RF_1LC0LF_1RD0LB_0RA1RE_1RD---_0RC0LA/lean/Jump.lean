import ReadCert
import Clock
import Window
import Grow
import TM.Insert

/-!
# Many passes at once

A run of the counter for as long as one likes, on lists of groups with counts (`RL`).  `jR` lets `c` carries enter a list at once: a digit
in state `s` sends on every carry that finds it at a or d, takes one W for every carry that finds it at b, and is then in state `s + c` modulo 4;
walls let everything through, `3.3` and `2.4` every other carry.  It fails if a digit could meet the wall below it, so it needs no condition.
`jR_sound` says that this is `c` carries of `Front.core` one after the other, with the W's written in between in any order.

`stp` does `k` passes at once while the old tape is a run of W's or used up, and one pass otherwise (`cr`, `rd`).  `runJ` repeats it and counts
the passes; `runJ_sound`: the machine really does at least that many steps between the two states.  `nxt` goes over an overflow.
How many passes a jump takes (`jl`) needs no proof.  The definitions are written for the kernel: numbers and lists are passed on evaluated
(`fN`, `sl`, `fB`).

`both_A`, `both_E` carry a run of the table over to the four machines.  `Long.lean` and `py/long_run.py` use it.
-/

namespace U89727.Jump
open TM U89727 ReadCert Clock

/-- Groups with counts, nearest first. -/
abbrev RL := List (Nat × Nat × Nat)

def ex (g : RL) : List Grp := g.flatMap fun x => List.replicate x.2.2 (x.1, x.2.1)

/-- Pass a number on evaluated. -/
def fN {α : Type} (n : Nat) (k : Nat → α) : α := match n with | 0 => k 0 | m + 1 => k (Nat.succ m)

def psh (p q n : Nat) (l : RL) : RL :=
  match n with
  | 0 => l
  | _ + 1 => match l with
    | [] => fN n fun n => fN p fun p => fN q fun q => [(p, q, n)]
    | (p', q', m) :: t => bif Nat.beq p p' && Nat.beq q q' then fN (Nat.add n m) fun n => (p', q', n) :: t
      else fN n fun n => fN p fun p => fN q fun q => (p, q, n) :: (p', q', m) :: t

/-- Pass a list on with its first cell evaluated. -/
def so (l : RL) : Option RL := match l with | [] => some [] | h :: t => some (h :: t)
def sl {α : Type} (l : RL) (k : RL → α) : α := match l with | [] => k [] | h :: t => k (h :: t)
def fB {α : Type} : List Bool → (List Bool → α) → α
  | [], k => k []
  | b :: w, k => fB w fun w' => match b with | true => k (true :: w') | false => k (false :: w')

/-- The kinds of tokens: `W`, `w`, `3.3`, `2.4`, the digits a b c d (0 to 3), anything else. -/
inductive Kd where
  | W | w | P | S | x
  | D (s : Nat)

def kd (p q : Nat) : Kd :=
  match Nat.beq p (nat_lit 2) with
  | true => match Nat.beq q (nat_lit 2) with
    | true => .W
    | false => match Nat.beq q (nat_lit 3) with
      | true => .w
      | false => match Nat.beq q (nat_lit 5) with
        | true => .D (nat_lit 0)
        | false => match Nat.beq q (nat_lit 1) with
          | true => .D (nat_lit 1)
          | false => match Nat.beq q (nat_lit 4) with | true => .S | false => .x
  | false => match Nat.beq p (nat_lit 3) with
    | true => match Nat.beq q (nat_lit 4) with | true => .D (nat_lit 2) | false => match Nat.beq q (nat_lit 3) with | true => .P | false => .x
    | false => match Nat.beq p (nat_lit 4) with | true => (match Nat.beq q (nat_lit 3) with | true => .D (nat_lit 3) | false => .x) | false => .x
def dgc (s : Nat) (o : RL) : RL := match s with | 0 => psh (nat_lit 2) (nat_lit 5) (nat_lit 1) o | 1 => psh (nat_lit 2) (nat_lit 1) (nat_lit 1) o | 2 => psh (nat_lit 3) (nat_lit 4) (nat_lit 1) o | _ => psh (nat_lit 4) (nat_lit 3) (nat_lit 1) o
def tl1 (p q n : Nat) (t : RL) : RL := match n with | 0 => t | 1 => t | n + 2 => fN (Nat.succ n) fun n => (p, q, n) :: t

/-- `c` carries enter and `a` W's are written in front of `e` W's and the list. -/
def jR : Nat → Nat → Nat → Nat → RL → Option RL
  | 0, _, _, _, _ => none
  | f + 1, c, e, a, g =>
    match c with
    | 0 => so (psh (nat_lit 2) (nat_lit 2) (Nat.add e a) g)
    | _ + 1 => match g with
      | [] => none
      | (p, q, n) :: t =>
        match kd p q with
        | .W => fN (Nat.add e n) fun e' => jR f c e' a t
        | .w => match jR f c 0 0 t with | none => none | some o => so (psh (nat_lit 2) (nat_lit 2) (Nat.add e a) (psh (nat_lit 2) (nat_lit 3) n o))
        | .P => match n with
          | 0 => none
          | _ + 1 => fN (Nat.div (Nat.succ c) (nat_lit 2)) fun c' => match jR f c' 0 0 (tl1 p q n t) with
            | none => none
            | some o => so (psh (nat_lit 2) (nat_lit 2) (Nat.add e a) (bif Nat.beq (Nat.mod c 2) (nat_lit 0) then psh (nat_lit 3) (nat_lit 3) (nat_lit 1) o else psh (nat_lit 2) (nat_lit 4) (nat_lit 1) o))
        | .S => match n with
          | 0 => none
          | _ + 1 => fN (Nat.div c (nat_lit 2)) fun c' => match jR f c' 0 0 (tl1 p q n t) with
            | none => none
            | some o => so (psh (nat_lit 2) (nat_lit 2) (Nat.add e a) (bif Nat.beq (Nat.mod c 2) (nat_lit 0) then psh (nat_lit 2) (nat_lit 4) (nat_lit 1) o else psh (nat_lit 3) (nat_lit 3) (nat_lit 1) o))
        | .x => none
        | .D s => match n with
          | 0 => none
          | _ + 1 =>
            fN (Nat.div (Nat.add c (Nat.mod (Nat.add s 2) (nat_lit 4))) 4) fun hb =>
            match Nat.ble hb e with
            | false => none
            | true =>
              fN (Nat.div (Nat.add c (Nat.mod (Nat.add s 3) (nat_lit 4))) 4) fun ha =>
              fN (Nat.add ha (Nat.div (Nat.add c s) (nat_lit 4))) fun c' =>
              match jR f c' 0 ha (tl1 p q n t) with
              | none => none
              | some o => so (psh (nat_lit 2) (nat_lit 2) (Nat.sub (Nat.add e a) hb) (dgc (Nat.mod (Nat.add s c) (nat_lit 4)) o))

def inv (s r : Nat) : Nat :=
  let t := Nat.add (Nat.mul (nat_lit 2) r) (Nat.mod r (nat_lit 2))
  match r with
  | 0 => 0
  | _ + 1 => match s with | 0 => Nat.sub (Nat.mul (nat_lit 2) r) (Nat.mod r (nat_lit 2)) | 1 => t | 2 => Nat.sub t (nat_lit 1) | _ => Nat.sub t (nat_lit 2)

def mn (a b : Nat) : Nat := bif Nat.ble a b then a else b

/-- How many carries, at most `w`, may enter (no proof needed: `jR` checks). `r`: W's in front. -/
def jl : Nat → RL → Nat → Nat → Nat
  | 0, _, _, _ => 0
  | f + 1, g, r, w => match w with
    | 0 => 0
    | _ + 1 => match g with
      | [] => 0
      | (p, q, n) :: t =>
        match kd p q with
        | .W => fN (Nat.add r n) fun r' => jl f t r' w
        | .w => jl f t 0 w
        | .P => match n with | 1 => fN (jl f t 0 (Nat.div (Nat.succ w) (nat_lit 2))) fun L => mn w (Nat.mul (nat_lit 2) L) | _ => 0
        | .S => match n with | 1 => fN (jl f t 0 (Nat.div w (nat_lit 2))) fun L => mn w (Nat.succ (Nat.mul (nat_lit 2) L)) | _ => bif Nat.beq n (nat_lit 0) then 0 else 1
        | .x => 0
        | .D s => fN (mn w (Nat.add (Nat.mod (Nat.sub (nat_lit 5) s) (nat_lit 4)) (Nat.mul (nat_lit 4) r))) fun w' =>
          fN (match n with
            | 1 => jl f t 0 (Nat.add (Nat.div (Nat.add w' (Nat.mod (Nat.add s 3) (nat_lit 4))) 4) (Nat.div (Nat.add w' s) (nat_lit 4)))
            | _ => 0) fun L => mn w' (Nat.sub (inv s (Nat.succ L)) (nat_lit 1))

/-- One carry (`core`) on counts. `inr`: an E-turn right here, to be merged with the group before it. -/
def rs (p q : Nat) : Nat → RL → RL
  | 0, o => o
  | n + 1, o => bif Nat.beq (Nat.mod q 3) (nat_lit 0) then psh (nat_lit 2) (nat_lit 1) (Nat.sub (Nat.div q 3) (nat_lit 1)) (psh (nat_lit 2) (Nat.succ p) 1 (rs p q n o))
    else psh (nat_lit 2) (nat_lit 1) (Nat.div q (nat_lit 3)) (psh (nat_lit 2) p 1 (rs p q n o))
def rsF (p q n : Nat) (o : RL) : RL := bif Nat.beq q (nat_lit 2) then psh (nat_lit 2) p n o else bif Nat.beq q (nat_lit 3) then psh (nat_lit 2) (Nat.succ p) n o else rs p q n o
def ps (p q : Nat) : Bool := Nat.ble (nat_lit 1) p && (Nat.ble (nat_lit 2) q && !Nat.beq (Nat.mod q 3) (nat_lit 1))
def cr : RL → Option (RL ⊕ (Nat × RL))
  | [] => some (.inr (1, []))
  | (p, q, n) :: t =>
    match n with
    | 0 => none
    | _ + 1 =>
    match ps p q with
    | true =>
      match cr t with
      | none => none
      | some (.inl o) => sl (rsF p q n o) fun o => some (.inl o)
      | some (.inr (P, r)) => sl (rsF p q (Nat.sub n (nat_lit 1)) (bif Nat.beq (Nat.mod q 3) (nat_lit 0) then
          psh (nat_lit 2) (nat_lit 1) (Nat.sub (Nat.div q 3) (nat_lit 1)) (psh P (Nat.add p (nat_lit 3)) 1 r) else psh (nat_lit 2) (nat_lit 1) (Nat.div q (nat_lit 3)) (psh P (Nat.add p (nat_lit 2)) 1 r))) fun o => some (.inl o)
    | false =>
      match Nat.ble (nat_lit 2) p with
      | false => none
      | true => match Nat.beq q (nat_lit 1) with
        | true => sl (tl1 p q n t) fun o => some (.inr (Nat.succ p, o))
        | false => match Nat.ble (nat_lit 4) q && Nat.beq (Nat.mod q 3) (nat_lit 1) with
          | true => sl (psh (nat_lit 2) (nat_lit 1) (Nat.div (Nat.sub q 4) (nat_lit 3)) (psh (Nat.succ p) 3 1 (tl1 p q n t))) fun o => some (.inl o)
          | false => none

structure Stt where
  g : RL
  pre : List Bool
  o : RL
  deriving DecidableEq, Repr

def cat (a : List Grp) (l : RL) : RL := a.foldr (fun x o => psh x.1 x.2 1 o) l

/-- The end move, unpacking old groups as needed. -/
def rd (P q : Nat) (out : RL) : Nat → List Bool → RL → Option Stt
  | 0, _, _ => none
  | _ + 1, pre, [] => match pad pre with
    | false :: t => (scan P q [] t).map fun r => ⟨cat r.1 out, r.2, []⟩
    | _ => none
  | f + 1, pre, (p, q', n) :: o =>
    match (match pre with | false :: t => scanT P q [] t | _ => none) with
    | some r => some ⟨cat r.1 out, r.2, (p, q', n) :: o⟩
    | none => if n = 0 then none else rd P q out f (pre ++ cvw (p, q')) (tl1 p q' n o)

def one (s : Stt) : Option Stt :=
  match cr s.g with
  | some (.inl o) => rd 2 0 o 60 s.pre s.o
  | some (.inr (P, r)) => rd P 2 r 60 s.pre s.o
  | none => none

def std : List Bool := [false, true, false, true, false, true, false, false, false, true, false]
def z01 : List Bool := [false, true, false, true]

/-- Is the old tape blank (0), `0101` (1) or a run of W's in the steady state (2)? -/
def md (pre : List Bool) (o : RL) : Nat := match o with
  | [] => match pre with
    | [] => 0
    | [false, true, false, true] => 1
    | _ => bif pre.all (fun b => !b) then 0 else 3
  | (p, q, _) :: _ => bif Nat.beq p 2 && Nat.beq q 2 && (pre == std) then 2 else 3

def one' (s : Stt) (n : Nat) : Option (Stt × Nat) := match one s with | none => none | some ⟨g, pre, o⟩ => sl g fun g => sl o fun o => fB pre fun pre => fN (Nat.succ n) fun n => some (⟨g, pre, o⟩, n)

def big : Nat := Nat.pow 2 2000
/-- `n` groups `p.q` in front of `t`. -/
def tl0 (p q n : Nat) (t : RL) : RL := match n with | 0 => t | _ + 1 => (p, q, n) :: t
def eE (n : Nat) : List Bool := match n with | 0 => [] | _ + 1 => z01

/-- Many passes at once where possible, otherwise one. `n` counts the passes. -/
def stp (s : Stt) (n : Nat) : Option (Stt × Nat) :=
  match s with
  | ⟨g, pre, o⟩ => match md pre o with
    | 3 => one' s n
    | 2 => match o with
      | [] => none
      | (p, q, m) :: t => fN (jl 5000 g 0 m) fun k => match k with
        | 0 => one' s n
        | _ + 1 => match Nat.ble k m with
          | false => none
          | true => match jR 5000 k 0 k g with
            | none => none
            | some g' => fN (Nat.add n k) fun n' => fN (Nat.sub m k) fun m' => some (⟨g', pre, tl0 p q m' t⟩, n')
    | u => fN (jl 5000 g 0 big) fun k => match k with
      | 0 => one' s n
      | _ + 1 => match jR 5000 k 0 (Nat.div (Nat.add k u) 2) g with
        | none => none
        | some g' => fN (Nat.add n k) fun n' => some (⟨g', eE (Nat.mod (Nat.add k u) 2), []⟩, n')

def runJ : Nat → Stt → Nat → Stt × Nat × Nat
  | 0, s, n => (s, n, 0)
  | f + 1, s, n => match stp s n with
    | none => (s, n, f + 1)
    | some (s', n') => runJ f s' n'

/-- Three passes after an overflow: the groups become the old tape. A leftover `0101` is written as the group `(2, 0)`. -/
def nxt (s : Stt) : Stt :=
  ⟨[(1, 2, 1)], [false, false, true, false, false, true, false], (s.g.dropLast).reverse ++ (match md s.pre s.o with | 0 => [] | _ => [(2, 0, 1)])⟩

def w1 (l : List Grp) : RL := cat l []
def a0 : Stt := nxt ⟨w1 wA1, [], []⟩
def e0 : Stt := nxt ⟨w1 wE1, [], []⟩

/-! ## What the lists stand for -/

theorem fN_eq {α : Type} (n : Nat) (k : Nat → α) : fN n k = k n := by cases n <;> rfl
theorem fB_eq {α : Type} : ∀ (w : List Bool) (k : List Bool → α), fB w k = k w
  | [], _ => rfl
  | b :: w, k => by rw [fB, fB_eq w]; cases b <;> rfl
theorem sl_eq {α : Type} (l : RL) (k : RL → α) : sl l k = k l := by cases l <;> rfl
theorem so_eq (l : RL) : so l = some l := by cases l <;> rfl

theorem ex_cons (p q n : Nat) (t : RL) : ex ((p, q, n) :: t) = List.replicate n (p, q) ++ ex t := rfl
theorem ex_append (a b : RL) : ex (a ++ b) = ex a ++ ex b := by simp [ex]

theorem ex_psh (p q n : Nat) (l : RL) : ex (psh p q n l) = List.replicate n (p, q) ++ ex l := by
  unfold psh
  split
  · simp
  · split
    · simp only [fN_eq]; rfl
    · rename_i p' q' m t
      cases h : (Nat.beq p p' && Nat.beq q q')
      · simp only [fN_eq, Bool.cond_false]; rfl
      · simp only [Bool.and_eq_true, Nat.beq_eq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [fN_eq, Bool.cond_true, ex_cons]
        rw [← List.append_assoc, List.replicate_append_replicate]; rfl

theorem ex_tl1 (p q n : Nat) (t : RL) : ex ((p, q, n + 1) :: t) = (p, q) :: ex (tl1 p q (n + 1) t) := by
  cases n with
  | zero => rfl
  | succ n => simp only [tl1, fN_eq, ex_cons]; rfl

theorem ex_cat (a : List Grp) (l : RL) : ex (cat a l) = a ++ ex l := by
  induction a with
  | nil => rfl
  | cons x a ih => show ex (psh x.1 x.2 1 (cat a l)) = _; rw [ex_psh, ih]; rfl

/-! ## One carry -/

theorem flat_rep (n : Nat) (g h : Grp) (e : Rs g = [h]) : (List.replicate n g).flatMap Rs = List.replicate n h := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.flatMap_cons, ih, e]; rfl

theorem ex_rs (p q : Nat) (o : RL) : ∀ n, ex (rs p q n o) = (List.replicate n (p, q)).flatMap Rs ++ ex o
  | 0 => rfl
  | n + 1 => by
    rw [rs, List.replicate_succ, List.flatMap_cons, List.append_assoc, ← ex_rs p q o n]
    cases h : Nat.beq (Nat.mod q 3) 0
    · have : ¬ q % 3 = 0 := fun h' => by rw [show Nat.mod q 3 = 0 from h'] at h; cases h
      simp only [Bool.cond_false, ex_psh, Rs, this, ite_false, List.append_assoc]; rfl
    · have : q % 3 = 0 := Nat.eq_of_beq_eq_true h
      simp only [Bool.cond_true, ex_psh, Rs, this, ite_true, List.append_assoc]; rfl

theorem ex_rsF (p q n : Nat) (o : RL) : ex (rsF p q n o) = (List.replicate n (p, q)).flatMap Rs ++ ex o := by
  unfold rsF
  cases h : Nat.beq q 2
  · cases h' : Nat.beq q 3
    · simp only [Bool.cond_false]; exact ex_rs p q o n
    · have := Nat.eq_of_beq_eq_true h'; subst this
      simp only [Bool.cond_false, Bool.cond_true, ex_psh]; rw [flat_rep n (p, 3) (2, p + 1) (by simp [Rs])]
  · have := Nat.eq_of_beq_eq_true h; subst this
    simp only [Bool.cond_true, ex_psh]; rw [flat_rep n (p, 2) (2, p) (by simp [Rs])]

theorem ps_eq (p q : Nat) : ps p q = isPass (p, q) := by
  rw [Bool.eq_iff_iff]
  simp only [ps, isPass, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, Nat.ble_eq, and_assoc]
  rw [← Bool.not_eq_true, Nat.beq_eq]; exact Iff.rfl

theorem core_E (G : List Grp) (g : Grp) (L r : List Grp) (P : Nat) (hG : G.all isPass = true) (hg : isPass g = true)
    (h1 : L.takeWhile isPass = []) (h2 : turn L = some (.inr (P, r))) : core (G ++ g :: L) = some (G.flatMap Rs ++ (MRs g P ++ r)) := by
  have h3 : L.dropWhile isPass = L := by
    have := (List.takeWhile_append_dropWhile (p := isPass) (l := L)); rwa [h1, List.nil_append] at this
  have hc : core (g :: L) = some (MRs g P ++ r) := by
    unfold core; rw [takeWhile_cons_pass _ hg, dropWhile_cons_pass _ hg, h1, h3]; simp [h2, splitLast]
  exact core_front G hG _ _ hc

theorem all_rep {n : Nat} {g : Grp} (h : isPass g = true) : (List.replicate n g).all isPass = true := by
  simp [List.all_replicate, h]

theorem cr_sound : ∀ g : RL, match cr g with
    | some (.inl o) => core (ex g) = some (ex o)
    | some (.inr (P, r)) => (ex g).takeWhile isPass = [] ∧ turn (ex g) = some (.inr (P, ex r)) ∧ 1 ≤ P
    | none => True
  | [] => ⟨rfl, rfl, Nat.le_refl _⟩
  | (p, q, 0) :: t => trivial
  | (p, q, n + 1) :: t => by
    have ih := cr_sound t
    rw [cr]
    simp only [sl_eq]
    cases hp : ps p q
    · rw [ps_eq] at hp
      simp only
      cases h2 : Nat.ble 2 p
      · trivial
      have h2 := Nat.ble_eq.mp h2
      simp only
      cases hq : Nat.beq q 1
      · simp only
        cases h4 : (Nat.ble 4 q && Nat.beq (Nat.mod q 3) 1)
        · trivial
        simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h4
        have h4' : q % 3 = 1 := h4.2
        have h1 : ¬ q = 1 := by omega
        simp only [ex_tl1, ex_psh]
        unfold core
        rw [List.takeWhile_cons_of_neg (by rw [hp]; decide), List.dropWhile_cons_of_neg (by rw [hp]; decide)]
        simp only [turn, h1, h2, h4.1, h4', and_false, ite_false, and_self, ite_true, List.flatMap_nil, List.nil_append, List.append_assoc]
        rfl
      · have hq := Nat.eq_of_beq_eq_true hq; subst hq
        simp only [ex_tl1]
        refine ⟨List.takeWhile_cons_of_neg (by rw [hp]; decide), ?_, by omega⟩
        simp only [turn, h2, and_self, ite_true]
    · rw [ps_eq] at hp
      simp only
      split at ih
      · rename_i o ho
        rw [ho]; simp only [ex_rsF, ex_cons]
        exact core_front _ (all_rep hp) _ _ ih
      · rename_i P r ho
        rw [ho]; simp only [ex_rsF, ex_cons]
        rw [List.replicate_succ', List.append_assoc]
        show core (List.replicate n (p, q) ++ (p, q) :: ex t) = _
        rw [core_E _ _ _ _ P (all_rep hp) hp ih.1 ih.2.1, show Nat.sub (n + 1) 1 = n from rfl]
        congr 2
        cases h : Nat.beq (Nat.mod q 3) 0
        · have : ¬ q % 3 = 0 := fun h' => by rw [show Nat.mod q 3 = 0 from h'] at h; cases h
          simp only [Bool.cond_false, ex_psh, MRs, this, ite_false, List.append_assoc]; rfl
        · have : q % 3 = 0 := Nat.eq_of_beq_eq_true h
          simp only [Bool.cond_true, ex_psh, MRs, this, ite_true, List.append_assoc]; rfl
      · rename_i ho
        rw [ho]; trivial

/-! ## Many carries -/

/-- Carries (`true`) and W's written in front (`false`), one after the other. -/
def ops : List Bool → List Grp → Option (List Grp)
  | [], L => some L
  | true :: s, L => (core L).bind (ops s)
  | false :: s, L => ops s ((2, 2) :: L)

theorem ops_nocarry : ∀ (s : List Bool) (L : List Grp), s.count true = 0 → ops s L = some (List.replicate (s.count false) (2, 2) ++ L)
  | [], L, _ => rfl
  | true :: s, L, h => by simp at h
  | false :: s, L, h => by
    have h : s.count true = 0 := by simpa using h
    rw [ops, ops_nocarry s _ h]
    simp only [List.count_cons_self, List.replicate_succ', List.append_assoc]; rfl

theorem core_Ws (L o : List Grp) (h : core L = some o) : ∀ e, core (List.replicate e (2, 2) ++ L) = some (List.replicate e (2, 2) ++ o)
  | 0 => h
  | e + 1 => core_W _ _ (core_Ws L o h e)

/-- `x` is in the state `s` of the four digits a b c d. -/
def D (s : Nat) : Grp := if s = 0 then (2, 5) else if s = 1 then (2, 1) else if s = 2 then (3, 4) else (4, 3)

theorem rp {a b c d : Nat} (L : List Grp) (h : a = b) (h' : c = d) :
    some (List.replicate a (2, 2) ++ D c :: L) = some (List.replicate b (2, 2) ++ D d :: L) := by rw [h, h']

/-- What a digit sends on: for the carries and W's `s` in front of it a list of the same kind, counted. -/
theorem ops_digit : ∀ (s : List Bool) (x e : Nat), x < 4 → (s.count true + (x + 2) % 4) / 4 ≤ e →
    ∃ s' : List Bool, s'.count true = (s.count true + (x + 3) % 4) / 4 + (s.count true + x) / 4 ∧
      s'.count false = (s.count true + (x + 3) % 4) / 4 ∧
      ∀ L L', ops s' L = some L' → ops s (List.replicate e (2, 2) ++ D x :: L) =
        some (List.replicate (e + s.count false - (s.count true + (x + 2) % 4) / 4) (2, 2) ++ D ((x + s.count true) % 4) :: L')
  | [], x, e, hx, he => by
    refine ⟨[], by simp only [List.count_nil]; omega, by simp only [List.count_nil]; omega, fun L L' h => ?_⟩
    simp only [ops, Option.some.injEq] at h; subst h
    simp only [ops, List.count_nil, Nat.add_zero, Nat.mod_eq_of_lt hx]
    rw [show e - (0 + (x + 2) % 4) / 4 = e by omega]
  | false :: s, x, e, hx, he => by
    simp only [List.count_cons_self, List.count_cons_of_ne (show ¬ (false = true) by decide)] at he ⊢
    obtain ⟨s', h1, h2, h3⟩ := ops_digit s x (e + 1) hx (by omega)
    refine ⟨s', h1, h2, fun L L' h => ?_⟩
    rw [ops, ← List.cons_append, ← List.replicate_succ, h3 L L' h, show e + 1 + List.count false s = e + (List.count false s + 1) by omega]
  | true :: s, x, e, hx, he => by
    simp only [List.count_cons_self, List.count_cons_of_ne (show ¬ (true = false) by decide)] at he ⊢
    obtain h | h | h | h : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
    · subst h
      obtain ⟨s', h1, h2, h3⟩ := ops_digit s 1 e (by omega) (by omega)
      refine ⟨true :: false :: s', ?_, ?_, fun L L' h => ?_⟩
      · simp; omega
      · simp; omega
      · simp only [ops] at h ⊢
        obtain ⟨o, ho, h⟩ := Option.bind_eq_some_iff.1 h
        rw [show D 0 = (2, 5) from rfl, core_Ws _ _ (core_a L o ho), Option.bind_some, show (2, 1) = D 1 from rfl, h3 _ _ h]
        exact rp _ (by omega) (by omega)
    · subst h
      obtain ⟨e, rfl⟩ : ∃ n, e = n + 1 := ⟨e - 1, by omega⟩
      obtain ⟨s', h1, h2, h3⟩ := ops_digit s 2 e (by omega) (by omega)
      refine ⟨s', by omega, by omega, fun L L' h => ?_⟩
      simp only [ops]
      rw [List.replicate_succ', List.append_assoc]
      show (core (List.replicate e (2, 2) ++ (2, 2) :: (2, 1) :: L)).bind _ = _
      rw [core_Ws _ _ (core_gb (2, 2) L (by decide)), Option.bind_some]
      show ops s (List.replicate e (2, 2) ++ D 2 :: L) = _
      rw [h3 _ _ h]
      exact rp _ (by omega) (by omega)
    · subst h
      obtain ⟨s', h1, h2, h3⟩ := ops_digit s 3 e (by omega) (by omega)
      refine ⟨s', by omega, by omega, fun L L' h => ?_⟩
      have hc : core (D 2 :: L) = some (D 3 :: L) := by simp [D, core, isPass, turn]
      simp only [ops]
      rw [core_Ws _ _ hc, Option.bind_some, h3 _ _ h]
      exact rp _ (by omega) (by omega)
    · subst h
      obtain ⟨s', h1, h2, h3⟩ := ops_digit s 0 e (by omega) (by omega)
      refine ⟨true :: s', ?_, ?_, fun L L' h => ?_⟩
      · simp; omega
      · simp; omega
      · simp only [ops] at h ⊢
        obtain ⟨o, ho, h⟩ := Option.bind_eq_some_iff.1 h
        rw [show D 3 = (4, 3) from rfl, core_Ws _ _ (core_d L o ho), Option.bind_some, show (2, 5) = D 0 from rfl, h3 _ _ h]
        exact rp _ (by omega) (by omega)

/-- A row of walls `2.3` lets every carry through. -/
theorem ops_wall (n : Nat) : ∀ (s : List Bool) (e : Nat), ∃ s' : List Bool, s'.count true = s.count true ∧ s'.count false = 0 ∧
      ∀ L L', ops s' L = some L' → ops s (List.replicate e (2, 2) ++ (List.replicate n (2, 3) ++ L)) =
        some (List.replicate (e + s.count false) (2, 2) ++ (List.replicate n (2, 3) ++ L'))
  | [], e => ⟨[], rfl, rfl, fun L L' h => by simp only [ops, Option.some.injEq] at h; subst h; rfl⟩
  | false :: s, e => by
    obtain ⟨s', h1, h2, h3⟩ := ops_wall n s (e + 1)
    refine ⟨s', by simpa using h1, h2, fun L L' h => ?_⟩
    simp only [List.count_cons_self]
    rw [ops, ← List.cons_append, ← List.replicate_succ, h3 L L' h, show e + 1 + List.count false s = e + (List.count false s + 1) by omega]
  | true :: s, e => by
    obtain ⟨s', h1, h2, h3⟩ := ops_wall n s e
    refine ⟨true :: s', by simp [h1], by simpa using h2, fun L L' h => ?_⟩
    simp only [ops] at h ⊢
    obtain ⟨o, ho, h⟩ := Option.bind_eq_some_iff.1 h
    have hc := core_front (List.replicate n (2, 3)) (all_rep (by decide)) L o ho
    rw [flat_rep n (2, 3) (2, 3) rfl] at hc
    rw [core_Ws _ _ hc, Option.bind_some, h3 _ _ h]
    simp only [List.count_cons_of_ne (show ¬ (true = false) by decide)]

/-- `3.3` (`x = 1`) and `2.4` (`x = 0`) let every other carry through. -/
theorem ops_half : ∀ (s : List Bool) (x e : Nat), x < 2 → ∃ s' : List Bool, s'.count true = (s.count true + x) / 2 ∧ s'.count false = 0 ∧
      ∀ L L', ops s' L = some L' → ops s (List.replicate e (2, 2) ++ (if x = 1 then (3, 3) else (2, 4)) :: L) =
        some (List.replicate (e + s.count false) (2, 2) ++ (if (x + s.count true) % 2 = 1 then (3, 3) else (2, 4)) :: L')
  | [], x, e, hx => ⟨[], by simp; omega, rfl, fun L L' h => by
      simp only [ops, Option.some.injEq] at h; subst h; simp only [ops, List.count_nil, Nat.add_zero, Nat.mod_eq_of_lt hx]⟩
  | false :: s, x, e, hx => by
    obtain ⟨s', h1, h2, h3⟩ := ops_half s x (e + 1) hx
    refine ⟨s', by simpa using h1, h2, fun L L' h => ?_⟩
    simp only [List.count_cons_self, List.count_cons_of_ne (show ¬ (false = true) by decide)]
    rw [ops, ← List.cons_append, ← List.replicate_succ, h3 L L' h, show e + 1 + List.count false s = e + (List.count false s + 1) by omega]
  | true :: s, x, e, hx => by
    simp only [List.count_cons_self, List.count_cons_of_ne (show ¬ (true = false) by decide)]
    obtain h | h : x = 0 ∨ x = 1 := by omega
    · subst h
      obtain ⟨s', h1, h2, h3⟩ := ops_half s 1 e (by omega)
      refine ⟨s', by omega, h2, fun L L' h => ?_⟩
      have hc : core ((2, 4) :: L) = some ((3, 3) :: L) := by simp [core, isPass, turn]
      simp only [ops, show ¬ (0 = 1) by decide, ite_false]
      have := h3 _ _ h
      simp only [ite_true] at this
      rw [core_Ws _ _ hc, Option.bind_some, this, show 1 + s.count true = 0 + (s.count true + 1) by omega]
    · subst h
      obtain ⟨s', h1, h2, h3⟩ := ops_half s 0 e (by omega)
      refine ⟨true :: s', by simp; omega, by simpa using h2, fun L L' h => ?_⟩
      simp only [ops, ite_true] at h ⊢
      obtain ⟨o, ho, h⟩ := Option.bind_eq_some_iff.1 h
      have hc : core ((3, 3) :: L) = some ((2, 4) :: o) := by rw [core_cons _ _ _ (by decide) ho]; rfl
      have := h3 _ _ h
      simp only [show ¬ (0 = 1) by decide, ite_false] at this
      rw [core_Ws _ _ hc, Option.bind_some, this]
      congr 3
      by_cases h' : (0 + s.count true) % 2 = 1
      · rw [ite_eq_left h', ite_eq_left (by omega)]
      · rw [ite_eq_right h', ite_eq_right (by omega)]

theorem kd_D {p q s : Nat} (h : kd p q = .D s) : s < 4 ∧ (p, q) = D s := by
  unfold kd at h
  repeat' split at h
  all_goals first | (cases h; done) | skip
  all_goals (rename_i h1 h2; simp only [Kd.D.injEq] at h; subst h; simp only [Nat.beq_eq] at *; subst_vars; exact ⟨by decide, rfl⟩)

theorem D_dgc {s : Nat} (h : s < 4) (o : RL) : ex (dgc s o) = D s :: ex o := by
  obtain h | h | h | h : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
  all_goals subst h; simp only [dgc, ex_psh]; rfl

/-- **Many carries at once.** -/
theorem jR_sound : ∀ (f c e a : Nat) (g o : RL), jR f c e a g = some o → ∀ s : List Bool, s.count true = c → s.count false = a →
    ops s (List.replicate e (2, 2) ++ ex g) = some (ex o)
  | 0, _, _, _, _, _, h, _, _, _ => by cases h
  | f + 1, c, e, a, g, o, h, s, hc, ha => by
    unfold jR at h
    split at h
    · rw [so_eq, Option.some.injEq] at h; subst h
      rw [ops_nocarry s _ hc, ex_psh, ha, ← List.append_assoc, List.replicate_append_replicate, Nat.add_comm a e]; rfl
    · rename_i c0
      split at h
      · cases h
      · rename_i p q n t
        split at h
        · rename_i hk
          have : (p, q) = (2, 2) := by
            unfold kd at hk
            repeat' split at hk
            all_goals first | (cases hk; done) | skip
            simp only [Nat.beq_eq] at *; subst_vars; rfl
          rw [fN_eq] at h
          have := jR_sound f _ _ a t o h s hc ha
          rw [ex_cons, ‹(p, q) = (2, 2)›, ← List.append_assoc, List.replicate_append_replicate]; exact this
        · rename_i hk
          have hpq : (p, q) = (2, 3) := by
            unfold kd at hk
            repeat' split at hk
            all_goals first | (cases hk; done) | skip
            simp only [Nat.beq_eq] at *; subst_vars; rfl
          split at h
          · cases h
          · rename_i o' ho
            rw [so_eq, Option.some.injEq] at h; subst h
            obtain ⟨s', h1, h2, h3⟩ := ops_wall n s e
            have := h3 _ _ (jR_sound f _ 0 0 t o' ho s' (h1.trans hc) h2)
            rw [ex_cons, hpq]; simp only [ex_psh, List.replicate_zero, List.nil_append] at this ⊢
            rw [this, ha]; rfl
        · rename_i hk
          have hpq : (p, q) = (3, 3) := by
            unfold kd at hk
            repeat' split at hk
            all_goals first | (cases hk; done) | skip
            simp only [Nat.beq_eq] at *; subst_vars; rfl
          split at h
          · cases h
          · rename_i n
            rw [fN_eq] at h
            split at h
            · cases h
            · rename_i o' ho
              rw [so_eq, Option.some.injEq] at h; subst h
              obtain ⟨s', h1, h2, h3⟩ := ops_half s 1 e (by omega)
              have := h3 _ _ (jR_sound f _ 0 0 _ o' ho s' (h1.trans (by rw [hc]; rfl)) h2)
              rw [ex_tl1, hpq]; simp only [ex_psh, List.replicate_zero, List.nil_append, ite_true] at this ⊢
              rw [this, ha, hc]
              cases hb : Nat.beq (Nat.mod (c0 + 1) 2) 0
              · have : ¬ (c0 + 1) % 2 = 0 := fun h' => by rw [show Nat.mod (c0 + 1) 2 = 0 from h'] at hb; cases hb
                rw [ite_eq_right (by omega)]; simp only [Bool.cond_false, ex_psh]; rfl
              · have : (c0 + 1) % 2 = 0 := Nat.eq_of_beq_eq_true hb
                rw [ite_eq_left (by omega)]; simp only [Bool.cond_true, ex_psh]; rfl
        · rename_i hk
          have hpq : (p, q) = (2, 4) := by
            unfold kd at hk
            repeat' split at hk
            all_goals first | (cases hk; done) | skip
            simp only [Nat.beq_eq] at *; subst_vars; rfl
          split at h
          · cases h
          · rename_i n
            rw [fN_eq] at h
            split at h
            · cases h
            · rename_i o' ho
              rw [so_eq, Option.some.injEq] at h; subst h
              obtain ⟨s', h1, h2, h3⟩ := ops_half s 0 e (by omega)
              have := h3 _ _ (jR_sound f _ 0 0 _ o' ho s' (h1.trans (by rw [hc]; rfl)) h2)
              rw [ex_tl1, hpq]; simp only [ex_psh, List.replicate_zero, List.nil_append, show ¬ (0 = 1) by decide, ite_false] at this ⊢
              rw [this, ha, hc]
              cases hb : Nat.beq (Nat.mod (c0 + 1) 2) 0
              · have : ¬ (c0 + 1) % 2 = 0 := fun h' => by rw [show Nat.mod (c0 + 1) 2 = 0 from h'] at hb; cases hb
                rw [ite_eq_left (by omega)]; simp only [Bool.cond_false, ex_psh]; rfl
              · have : (c0 + 1) % 2 = 0 := Nat.eq_of_beq_eq_true hb
                rw [ite_eq_right (by omega)]; simp only [Bool.cond_true, ex_psh]; rfl
        · cases h
        · rename_i x hk
          obtain ⟨hx, hpq⟩ := kd_D hk
          split at h
          · cases h
          · rename_i n
            simp only [fN_eq] at h
            split at h
            · cases h
            · rename_i hb
              have hb := Nat.ble_eq.mp hb
              split at h
              · cases h
              · rename_i o' ho
                rw [so_eq, Option.some.injEq] at h; subst h
                obtain ⟨s', h1, h2, h3⟩ := ops_digit s x e hx (by rw [hc]; exact hb)
                have := h3 _ _ (jR_sound f _ 0 _ _ o' ho s' (h1.trans (by rw [hc]; rfl)) (h2.trans (by rw [hc]; rfl)))
                rw [ex_tl1, hpq, ex_psh, D_dgc (show Nat.mod _ 4 < 4 from Nat.mod_lt _ (by decide))]
                rw [List.replicate_zero, List.nil_append] at this
                refine this.trans ?_
                rw [ha, hc]; rfl

/-! ## States and steps -/

/-- The cells of the old groups, the next one first. -/
def oc (o : RL) : List Bool := (ex o).flatMap cvw
def Stt.cfg (s : Stt) : Config := XF.cfg ⟨ex s.g, s.pre ++ oc s.o⟩
/-- The machine goes from `c` to `d` in at least `k` steps. -/
def Rch (k : Nat) (c d : Config) : Prop := ∃ m, k ≤ m ∧ steps m c = some d

theorem Rch.trans {j k : Nat} {c d e : Config} : Rch j c d → Rch k d e → Rch (j + k) c e := by
  rintro ⟨m, hm, h1⟩ ⟨n, hn, h2⟩
  exact ⟨m + n, by omega, steps_seq U89727.trans h1 h2⟩
theorem Rch.refl (c : Config) : Rch 0 c c := ⟨0, Nat.le_refl _, rfl⟩
theorem Rch.of {f g : XF} (h : spass f = some g) : Rch 1 f.cfg g.cfg := by
  obtain ⟨n, hn, h⟩ := spass_sound f g h; exact ⟨n, hn, h⟩

theorem cfg_blank (g : List Grp) (y z : List Bool) (h : z.all (· == false) = true) : XF.cfg ⟨g, y ++ z⟩ = XF.cfg ⟨g, y⟩ := by
  simp only [XF.cfg, ← app_app, all_false_blank z h]

theorem rd_sound (P q : Nat) (out : RL) : ∀ (f : Nat) (pre : List Bool) (o : RL) (s : Stt), rd P q out f pre o = some s →
    ∃ t a z, pad (pre ++ oc o) = false :: t ∧ scan P q [] t = some (a, s.pre ++ oc s.o ++ z) ∧ z.all (· == false) = true ∧ ex s.g = a ++ ex out
  | 0, _, _, _, h => by cases h
  | f + 1, pre, [], s, h => by
    unfold rd at h
    split at h
    · rename_i t ht
      obtain ⟨⟨a, y⟩, hs, rfl⟩ := Option.map_eq_some_iff.1 h
      exact ⟨t, a, [], by simpa [oc, ex] using ht, by simpa [oc, ex] using hs, rfl, ex_cat _ _⟩
    · cases h
  | f + 1, pre, (p, q', n) :: o, s, h => by
    unfold rd at h
    split at h
    · rename_i r hr
      simp only [Option.some.injEq] at h; subst h
      split at hr
      · rename_i t
        obtain ⟨a, y⟩ := r
        refine ⟨t ++ pad (oc ((p, q', n) :: o)), a, z4, by simp [pad], ?_, by decide, ex_cat _ _⟩
        rw [scanT_window P q [] a t y _ hr]; simp [pad, z4]
      · cases hr
    · split at h
      · cases h
      · rename_i hn
        obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        have := rd_sound P q out f _ _ s h
        have e : oc ((p, q', n + 1) :: o) = cvw (p, q') ++ oc (tl1 p q' (n + 1) o) := by simp only [oc, ex_tl1, List.flatMap_cons]
        rwa [List.append_assoc, ← e] at this

theorem one_sound (s s' : Stt) (h : one s = some s') : Rch 1 s.cfg s'.cfg := by
  unfold one at h
  have hc := cr_sound s.g
  split at h
  · rename_i o ho
    rw [ho] at hc
    obtain ⟨t, a, z, h1, h2, h3, h4⟩ := rd_sound _ _ _ _ _ _ _ h
    have : spass ⟨ex s.g, s.pre ++ oc s.o⟩ = some ⟨ex s'.g, s'.pre ++ oc s'.o ++ z⟩ := by
      unfold spass; simp only [hc, scanC, h1, h2, Option.map_some, h4]
    have := Rch.of this
    rwa [cfg_blank _ _ _ h3] at this
  · rename_i P r ho
    rw [ho] at hc
    obtain ⟨t, a, z, h1, h2, h3, h4⟩ := rd_sound _ _ _ _ _ _ _ h
    have hd : (ex s.g).dropWhile isPass = ex s.g := by
      have := (List.takeWhile_append_dropWhile (p := isPass) (l := ex s.g)); rwa [hc.1, List.nil_append] at this
    have hn : core (ex s.g) = none := by unfold core; simp [hc.1, hd, hc.2.1, splitLast]
    have : spass ⟨ex s.g, s.pre ++ oc s.o⟩ = some ⟨ex s'.g, s'.pre ++ oc s'.o ++ z⟩ := by
      unfold spass; simp only [hn, hc.1, hd, hc.2.1, scanE, h1, h2, hc.2.2, ite_true, Option.map_some, h4]
    have := Rch.of this
    rwa [cfg_blank _ _ _ h3] at this
  · cases h

/-! ## Many passes -/

def alt : Nat → List Bool
  | 0 => []
  | k + 1 => true :: false :: alt k
theorem alt_count : ∀ k, (alt k).count true = k ∧ (alt k).count false = k
  | 0 => ⟨rfl, rfl⟩
  | k + 1 => by obtain ⟨h1, h2⟩ := alt_count k; simp [alt, h1, h2]

theorem read_W : ∀ (k : Nat) (g g' : List Grp) (R : List Bool), ops (alt k) g = some g' →
    Rch k (XF.cfg ⟨g, y7 ++ (repw k blk ++ R)⟩) (XF.cfg ⟨g', y7 ++ R⟩)
  | 0, g, g', R, h => by simp only [alt, ops, Option.some.injEq] at h; subst h; exact Rch.refl _
  | k + 1, g, g', R, h => by
    simp only [alt, ops] at h
    obtain ⟨o, ho, h⟩ := Option.bind_eq_some_iff.1 h
    have h1 : spass ⟨g, y7 ++ (repw (k + 1) blk ++ R)⟩ = some ⟨(2, 2) :: o, y7 ++ (repw k blk ++ R) ++ z4⟩ := by
      have := scanC_blk o (repw k blk ++ R)
      unfold spass; simp only [ho]
      rw [← this, repw_cons]; simp only [List.append_assoc]
    have h1 := Rch.of h1
    rw [cfg_blank _ _ z4 (by decide)] at h1
    have := h1.trans (read_W k _ g' R h)
    rwa [Nat.add_comm] at this

theorem c4_blk : ∀ k, [false, false, true, false] ++ repw k (cvw (2, 2)) = repw k blk ++ [false, false, true, false]
  | 0 => rfl
  | k + 1 => by
    rw [repw_cons, repw_cons, List.append_assoc, ← c4_blk k]; rfl

theorem oc_W (k m : Nat) (t : RL) : oc ((2, 2, k + m) :: t) = repw k (cvw (2, 2)) ++ oc ((2, 2, m) :: t) := by
  induction k with
  | zero => simp [repw]
  | succ k ih =>
    rw [repw_cons, List.append_assoc, ← ih, show k + 1 + m = (k + m) + 1 by omega]
    simp only [oc, ex_cons, List.replicate_succ, List.cons_append, List.flatMap_cons]

/-- The last `u` cells: blank, or `0101`. -/
def eW (u : Nat) : List Bool := if u % 2 = 0 then [] else y01
def es : Nat → Nat → List Bool
  | _, 0 => []
  | u, k + 1 => if u % 2 = 0 then true :: es (u + 1) k else true :: false :: es (u + 1) k
theorem es_count : ∀ (k u : Nat), (es u k).count true = k ∧ (es u k).count false = (k + u % 2) / 2
  | 0, u => ⟨rfl, by show 0 = _; omega⟩
  | k + 1, u => by
    obtain ⟨h1, h2⟩ := es_count k (u + 1)
    unfold es
    split <;> simp [h1, h2] <;> omega

theorem run_end : ∀ (k u : Nat) (g g' : List Grp), ops (es u k) g = some g' → Rch k (XF.cfg ⟨g, eW u⟩) (XF.cfg ⟨g', eW (u + k)⟩)
  | 0, u, g, g', h => by simp only [es, ops, Option.some.injEq] at h; subst h; exact Rch.refl _
  | k + 1, u, g, g', h => by
    unfold es at h
    split at h <;> rename_i hu
    · simp only [ops] at h
      obtain ⟨o, ho, h⟩ := Option.bind_eq_some_iff.1 h
      have h1 : spass ⟨g, eW u⟩ = some ⟨o, eW (u + 1)⟩ := by
        unfold spass; simp only [ho, eW, hu, ite_true, scanC_nil, show ¬ (u + 1) % 2 = 0 by omega, ite_false]
      have := (Rch.of h1).trans (run_end k (u + 1) o g' h)
      rwa [Nat.add_comm 1 k, show u + 1 + k = u + (k + 1) by omega] at this
    · simp only [ops] at h
      obtain ⟨o, ho, h⟩ := Option.bind_eq_some_iff.1 h
      have h1 : spass ⟨g, eW u⟩ = some ⟨(2, 2) :: o, eW (u + 1)⟩ := by
        unfold spass; simp only [ho, eW, hu, ite_false, scanC_01, show (u + 1) % 2 = 0 by omega, ite_true]
      have := (Rch.of h1).trans (run_end k (u + 1) _ g' h)
      rwa [Nat.add_comm 1 k, show u + 1 + k = u + (k + 1) by omega] at this

theorem md_spec (pre : List Bool) (o : RL) : (md pre o = 0 → o = [] ∧ pre.all (· == false) = true) ∧ (md pre o = 1 → o = [] ∧ pre = y01) ∧
    (md pre o = 2 → pre = std ∧ ∃ m t, o = (2, 2, m) :: t) := by
  unfold md
  split
  · split
    · exact ⟨fun _ => ⟨rfl, rfl⟩, by simp, by simp⟩
    · exact ⟨by simp, fun _ => ⟨rfl, rfl⟩, by simp⟩
    · cases h : pre.all fun b => !b
      · exact ⟨by simp, by simp, by simp⟩
      · refine ⟨fun _ => ⟨rfl, ?_⟩, by simp, by simp⟩
        rw [← h]; congr 1; funext b; cases b <;> rfl
  · rename_i p q m t
    cases h : (Nat.beq p 2 && Nat.beq q 2 && (pre == std))
    · exact ⟨by simp, by simp, by simp⟩
    · refine ⟨by simp, by simp, fun _ => ?_⟩
      simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at h
      obtain ⟨⟨rfl, rfl⟩, h⟩ := h
      exact ⟨h, m, t, rfl⟩

theorem md_le (pre : List Bool) (o : RL) : md pre o ≤ 3 := by
  unfold md
  split
  · split
    · decide
    · decide
    · cases (pre.all fun b => !b) <;> decide
  · rename_i p q m t; cases (Nat.beq p 2 && Nat.beq q 2 && (pre == std)) <;> decide

theorem one'_sound {s s' : Stt} {n n' : Nat} (h : one' s n = some (s', n')) : ∃ k, n' = n + k ∧ Rch k s.cfg s'.cfg := by
  unfold one' at h
  split at h
  · cases h
  · rename_i g pre o ho
    simp only [sl_eq, fB_eq, fN_eq, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨1, rfl, one_sound _ _ ho⟩

theorem end_sound {g g' : RL} {pre : List Bool} {k u f : Nat} (h : jR f k 0 (Nat.div (Nat.add k u) 2) g = some g') (hu : u < 2)
    (hy : XF.cfg ⟨ex g, pre⟩ = XF.cfg ⟨ex g, eW u⟩) :
    Rch k (Stt.cfg ⟨g, pre, []⟩) (Stt.cfg ⟨g', eE (Nat.mod (Nat.add k u) 2), []⟩) := by
  have h1 := jR_sound _ _ _ _ _ _ h (es u k) (es_count k u).1 ((es_count k u).2.trans (by rw [Nat.mod_eq_of_lt hu]; rfl))
  have h2 := run_end k u _ _ h1
  simp only [Stt.cfg, oc, ex, List.flatMap_nil, List.append_nil] at hy ⊢
  rw [hy]
  have e : eE (Nat.mod (Nat.add k u) 2) = eW (u + k) := by
    unfold eW
    rw [Nat.add_comm u k]
    obtain h | h : (k + u) % 2 = 0 ∨ (k + u) % 2 = 1 := by omega
    · rw [ite_eq_left h, show Nat.mod (Nat.add k u) 2 = 0 from h]; rfl
    · rw [ite_eq_right (by omega), show Nat.mod (Nat.add k u) 2 = 1 from h]; rfl
  rw [e]; exact h2

theorem stp_sound (s s' : Stt) (n n' : Nat) (h : stp s n = some (s', n')) : ∃ k, n' = n + k ∧ Rch k s.cfg s'.cfg := by
  obtain ⟨g, pre, o⟩ := s
  have hm := md_spec pre o
  unfold stp at h
  simp only [fN_eq] at h
  split at h
  · exact one'_sound h
  · rename_i hmd
    obtain ⟨rfl, m, t, rfl⟩ := hm.2.2 hmd
    simp only at h
    split at h
    · exact one'_sound h
    · rename_i k hk
      split at h
      · cases h
      rename_i hle
      have hle := Nat.ble_eq.mp hle
      split at h
      · cases h
      · rename_i g' hg
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨_, rfl, ?_⟩
        generalize jl 5000 g 0 m = K at *
        have h1 := jR_sound _ _ _ _ _ _ hg (alt K) (alt_count K).1 (alt_count K).2
        have h2 := read_W K _ _ ([false, false, true, false] ++ oc ((2, 2, m - K) :: t)) h1
        have e1 : std ++ oc ((2, 2, m) :: t) = y7 ++ (repw K blk ++ ([false, false, true, false] ++ oc ((2, 2, m - K) :: t))) := by
          have := oc_W K (m - K) t
          rw [show K + (m - K) = m by omega] at this
          rw [this, ← List.append_assoc (repw K blk), ← c4_blk]; simp [std, y7]
        have e2 : ∀ x, std ++ oc x = y7 ++ ([false, false, true, false] ++ oc x) := fun x => by simp [std, y7]
        have e3 : ∀ j, oc (tl0 2 2 j t) = oc ((2, 2, j) :: t) := fun j => by cases j <;> simp [tl0, oc, ex]
        simp only [Stt.cfg]
        rw [e1, e2, e3]; exact h2
  · rename_i u h2 h3
    split at h
    · exact one'_sound h
    · rename_i k hk
      split at h
      · cases h
      · rename_i g' hg
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨_, rfl, ?_⟩
        generalize big = B at *
        have hu : md pre o = 0 ∨ md pre o = 1 := by
          have := md_le pre o
          have h2 : ¬ md pre o = 3 := h2
          have h3 : ¬ md pre o = 2 := h3
          omega
        rcases hu with hu | hu
        · obtain ⟨rfl, hp⟩ := hm.1 hu
          rw [hu] at hg ⊢
          exact end_sound hg (by omega) (by have := cfg_blank (ex g) [] pre hp; simpa [eW] using this)
        · obtain ⟨rfl, rfl⟩ := hm.2.1 hu
          rw [hu] at hg ⊢
          exact end_sound hg (by omega) rfl

theorem runJ_sound : ∀ (f : Nat) (s s' : Stt) (n n' r : Nat), runJ f s n = (s', n', r) → ∃ k, n' = n + k ∧ Rch k s.cfg s'.cfg
  | 0, s, s', n, n', r, h => by
    simp only [runJ, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, -⟩ := h; exact ⟨0, rfl, Rch.refl _⟩
  | f + 1, s, s', n, n', r, h => by
    unfold runJ at h
    split at h
    · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl, -⟩ := h; exact ⟨0, rfl, Rch.refl _⟩
    · rename_i s1 n1 h1
      obtain ⟨k, rfl, hk⟩ := stp_sound _ _ _ _ h1
      obtain ⟨j, rfl, hj⟩ := runJ_sound f _ _ _ _ _ h
      exact ⟨k + j, by omega, hk.trans hj⟩

/-! ## From one overflow to the next -/

/-- An overflow `1.4`, usual tokens, on a used-up old tape. -/
def okN (s : Stt) : Bool := s.g.getLast? == some (1, 4, 1) && s.g.dropLast.all (fun x => Grow.toks.contains (x.1, x.2.1)) && Nat.ble (md s.pre s.o) 1

theorem post_eq (T : List Grp) (hT : Grow.Good T) (y : List Bool) : post ⟨T.reverse ++ [(1, 4)], y⟩ =
    some ⟨[(1, 2)], false :: ([false, true, false, false, true, false] ++ (Grow.cells T ++ y) ++ [false, false, false, false])⟩ := by
  have hpass : ∀ x ∈ T.reverse, isPass x = true := fun x hx =>
    List.all_eq_true.mp (show Grow.toks.all isPass = true by decide) x (hT x (List.mem_reverse.mp hx))
  have hd : (T.reverse ++ [(1, 4)]).dropWhile isPass = [(1, 4)] := by
    rw [List.dropWhile_append_of_pos hpass]; rfl
  have ht : (T.reverse ++ [(1, 4)]).takeWhile isPass = T.reverse := by
    rw [List.takeWhile_append_of_pos hpass]; simp [isPass]
  have h1 := Grow.spass_ovf ⟨T.reverse ++ [(1, 4)], y⟩ 4 hd
  have h2 := Grow.spass_ovf ⟨[(1, 1)], zrun 1 ++ (cvList T.reverse ++ y)⟩ 1 rfl
  have hc : cvList T.reverse = Grow.cells T := by simp [cvList, Grow.cells]
  simp only [ht] at h1
  simp only [overflowX, show ¬ (4 : Nat) = 1 by decide, ite_false, show 4 ≤ 4 ∧ 4 % 3 = 1 by decide, and_self, ite_true] at h1
  simp only [show List.takeWhile isPass [(1, 1)] = [] by rfl, overflowX, ite_true] at h2
  have h3 : ∀ X : List Bool, spass ⟨[], [false, false, true, false, true] ++ (cvList [] ++ (zrun 1 ++ X))⟩ =
      some ⟨[(1, 2)], false :: ([false, true, false, false, true, false] ++ X ++ [false, false, false, false])⟩ := by
    intro X
    simp [spass, core, turn, splitLast, scanE, pad, scan, cvList, repw, Z6]
  have h1 : spass ⟨T.reverse ++ [(1, 4)], y⟩ = some ⟨[(1, 1)], zrun 1 ++ (cvList T.reverse ++ y)⟩ := h1
  rw [← hc]
  simp only [post, h1, Option.bind_some, show ¬ ([(1, 1)] : List Grp) = [] by simp, ite_false, h2, h3]

theorem Rch.post {f g : XF} (h : ReadCert.post f = some g) (hn : ∀ f1, spass f = some f1 → f1.gs ≠ []) : Rch 3 f.cfg g.cfg := by
  obtain ⟨f1, h1, h⟩ := Option.bind_eq_some_iff.1 h
  rw [ite_eq_right (hn f1 h1)] at h
  obtain ⟨f2, h2, h⟩ := Option.bind_eq_some_iff.1 h
  exact ((Rch.of h1).trans (Rch.of h2)).trans (Rch.of h)

theorem ex_reverse (l : RL) : ex l.reverse = (ex l).reverse := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨p, q, n⟩ := x
    rw [List.reverse_cons, ex_append, ih, ex_cons, ex_cons, List.reverse_append, List.reverse_replicate]; simp [ex]

theorem nxt_sound (s : Stt) (h : okN s = true) : Rch 3 s.cfg (nxt s).cfg := by
  obtain ⟨g, pre, o⟩ := s
  simp only [okN, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hg : g = g.dropLast ++ [(1, 4, 1)] := by
    obtain ⟨a, ha⟩ := List.getLast?_eq_some_iff.1 h1
    rw [ha]; simp
  have hT : Grow.Good (ex g.dropLast).reverse := by
    intro t ht
    simp only [List.mem_reverse, ex, List.mem_flatMap, List.mem_replicate] at ht
    obtain ⟨x, hx, -, rfl⟩ := ht
    exact List.contains_iff_mem.1 (List.all_eq_true.1 h2 x hx)
  have he : ex g = (ex g.dropLast).reverse.reverse ++ [(1, 4)] := by
    rw [List.reverse_reverse]; conv => lhs; rw [hg]
    rw [ex_append]; rfl
  obtain ⟨y, hy, hc⟩ : ∃ y, XF.cfg ⟨ex g, pre ++ oc o⟩ = XF.cfg ⟨ex g, y⟩ ∧
      y = oc (match md pre o with | 0 => [] | _ => [(2, 0, 1)]) := by
    obtain hu | hu : md pre o = 0 ∨ md pre o = 1 := by omega
    · obtain ⟨rfl, hp⟩ := (md_spec pre o).1 hu
      exact ⟨[], by have := cfg_blank (ex g) [] pre hp; simpa [oc, ex] using this, by rw [hu]; rfl⟩
    · obtain ⟨rfl, rfl⟩ := (md_spec pre o).2.1 hu
      exact ⟨y01, rfl, by rw [hu]; rfl⟩
  have hp := post_eq _ hT y
  rw [← he] at hp
  have := Rch.post hp (fun f1 h => by
    have hd : (ex g).dropWhile isPass = [(1, 4)] := by
      have hpass : ∀ x ∈ (ex g.dropLast).reverse.reverse, isPass x = true := fun x hx =>
        List.all_eq_true.mp (show Grow.toks.all isPass = true by decide) x (hT x (List.mem_reverse.mp hx))
      rw [he, List.dropWhile_append_of_pos hpass]; rfl
    have := Grow.spass_ovf ⟨ex g, y⟩ 4 hd
    rw [this] at h
    simp only [overflowX, show ¬ (4 : Nat) = 1 by decide, ite_false, show 4 ≤ 4 ∧ 4 % 3 = 1 by decide, and_self, ite_true, Option.some.injEq] at h
    rw [← h]; simp)
  rw [← List.cons_append, cfg_blank _ _ [false, false, false, false] (by decide)] at this
  simp only [Stt.cfg]
  rw [hy]
  have e : false :: ([false, true, false, false, true, false] ++ (Grow.cells (ex g.dropLast).reverse ++ y)) =
      (nxt ⟨g, pre, o⟩).pre ++ oc (nxt ⟨g, pre, o⟩).o := by
    simp only [nxt, oc, ex_append, ex_reverse, Grow.cells, List.flatMap_def]
    rw [hc]; simp only [oc, List.flatMap_def, List.map_append, List.flatten_append]; rfl
  rw [e] at this
  exact this

/-! ## No halt for `N` steps -/

/-- The start of the epoch behind the first overflow with usual tokens, from blank tape in state A or E. -/
theorem start_A : Rch 100 (blankCfg .A) a0.cfg := by
  obtain ⟨n, hn, h⟩ := sIter_sound 113 Start.startA ⟨wA1, []⟩ (by decide +kernel)
  have h0 : Rch 100 (blankCfg .A) (XF.cfg ⟨wA1, []⟩) := ⟨2158 + n, by omega, steps_seq U89727.trans Start.reach_startA h⟩
  have e : (Stt.cfg ⟨w1 wA1, [], []⟩) = XF.cfg ⟨wA1, []⟩ := by
    have : ex (w1 wA1) = wA1 := by rw [w1, ex_cat]; simp [ex]
    simp only [Stt.cfg, this]; rfl
  rw [← e] at h0
  have := h0.trans (nxt_sound ⟨w1 wA1, [], []⟩ (by decide +kernel))
  exact ⟨this.choose, by have := this.choose_spec.1; omega, this.choose_spec.2⟩

theorem start_E : Rch 30 (blankCfg .E) e0.cfg := by
  obtain ⟨n, hn, h⟩ := sIter_sound 35 Start.startE ⟨wE1, []⟩ (by decide +kernel)
  have h0 : Rch 30 (blankCfg .E) (XF.cfg ⟨wE1, []⟩) := ⟨507 + n, by omega, steps_seq U89727.trans Start.reach_startE h⟩
  have e : (Stt.cfg ⟨w1 wE1, [], []⟩) = XF.cfg ⟨wE1, []⟩ := by
    have : ex (w1 wE1) = wE1 := by rw [w1, ex_cat]; simp [ex]
    simp only [Stt.cfg, this]; rfl
  rw [← e] at h0
  have := h0.trans (nxt_sound ⟨w1 wE1, [], []⟩ (by decide +kernel))
  exact ⟨this.choose, by have := this.choose_spec.1; omega, this.choose_spec.2⟩

/-- No halt in the first `N` steps from blank tape. -/
def Lasts {Q : Type} (δ : Q → Bool → Option (Bool × Dir × Q)) (q : Q) (N : Nat) : Prop := ∀ n, n ≤ N → ∃ c, TM.steps δ n (blankCfg q) = some c

theorem Lasts.of {Q : Type} {δ : Q → Bool → Option (Bool × Dir × Q)} {q : Q} {m N : Nat} {c : Cfg Q} (h : TM.steps δ m (blankCfg q) = some c) (hN : N ≤ m) :
    Lasts δ q N := fun n hn => TM.steps_le δ (b := m - n) (by rw [show n + (m - n) = m by omega]; exact h)

/-- **What the table does for `N` steps, both machines with start A do.** -/
theorem both_A {N : Nat} {c : Config} (h : Rch N (blankCfg .A) c) : Lasts H89727.trans .A N ∧ Lasts Link.H71717 .A N := by
  obtain ⟨m, hm, h⟩ := h
  refine ⟨Lasts.of (Link.steps_89727 h) hm, ?_⟩
  by_cases h11 : m < 11
  · obtain ⟨c0, -, h2⟩ := Link.merge
    exact Lasts.of h2 (by omega)
  · obtain ⟨c0, h1, h2⟩ := Link.merge
    have h3 : steps (m - 11) c0 = some c := TM.steps_add_split U89727.trans 11 (m - 11) h1 (by rw [show 11 + (m - 11) = m by omega]; exact h)
    exact Lasts.of (steps_seq Link.H71717 h2 (Link.steps_71717 h3)) (by omega)

theorem both_E {N : Nat} {c : Config} (h : Rch N (blankCfg .E) c) : Lasts Link.H87823 .A N ∧ Lasts Link.H149064 .A N := by
  obtain ⟨m, hm, h⟩ := h
  exact ⟨Lasts.of (Link.steps_87823 h) hm, Lasts.of (Link.steps_149064 h) hm⟩

/-- `f` steps of the jumping run from `s` do `n` passes and end in `t`. -/
theorem go {N n r f : Nat} {c : Config} {s t : Stt} (h : Rch N c s.cfg) (h1 : runJ f s 0 = (t, n, r)) : Rch (N + n) c t.cfg := by
  obtain ⟨k, rfl, hk⟩ := runJ_sound _ _ _ _ _ _ h1
  rw [Nat.zero_add]; exact h.trans hk
theorem go_nxt {N : Nat} {c : Config} {s : Stt} (h : Rch N c s.cfg) (h1 : okN s = true) : Rch N c (nxt s).cfg := by
  obtain ⟨m, hm, h2⟩ := h.trans (nxt_sound s h1); exact ⟨m, by omega, h2⟩

theorem go' {N n f : Nat} {c : Config} {s : Stt} (h : Rch N c s.cfg) (h1 : (runJ f s 0).2.1 = n) : Rch (N + n) c (runJ f s 0).1.cfg := by
  subst h1; exact go h rfl

/-- A piece of the run, with the number of passes and the state after it given. -/
theorem piece {N n f : Nat} {c : Config} {s t : Stt} (h : Rch N c s.cfg) (h1 : runJ f s 0 = (t, n, 0)) : Rch (N + n) c t.cfg := go h h1

end U89727.Jump
