/-
Runnable copy of DeepMind's macro steps for 1RB0RE_1RC0RC_1LD---_0LB1LE_1RF0LD_1RA1RF.

Adapted from google-deepmind/cryptids:
  BusyBeaver/BB6/Accelerations/StackReduction/M_1RB0RE_1RC0RC_1LDHHH_0LB1LE_1RF0LD_1RA1RF.lean
    (main, commit b4d84c3)
Copyright 2026 Google LLC, Apache License 2.0 (tools/outside/LICENSE-APACHE). Changed: definitions extracted by
tools/outside/dm_extract.py into plain Lean 4.34 without Mathlib; the proofs are left out.

DeepMind's file proves its rules one theorem at a time and has no step function. Each `dmR` below is one of those
theorems read as a rewriting rule; the first that applies is used. Rules that could not be turned into code are left out.
Nothing here is a proof. tools/outside/check_maps.py compares the decoded tapes with the machine's own run.

  lean dm_map.lean                                       print the first tapes: state left|head|right (left read outwards)
  lean -c m.c dm_map.lean && leanc -O2 -o m m.c && ./m 60    native run from the start for 60 seconds
-/
-- ---- plain-Lean stand-ins for the tape types of the cryptids library (tools/outside/prelude.lean) ----
set_option linter.unusedVariables false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 100000
notation "ℕ" => Nat
/-- half a tape, nearest cell first; blank beyond the end -/
inductive ListBlank (Γ : Type) where
  | nil : ListBlank Γ
  | cons (a : Γ) (l : ListBlank Γ) : ListBlank Γ
deriving DecidableEq
instance {Γ : Type} : Inhabited (ListBlank Γ) := ⟨.nil⟩
instance {Γ : Type} [Repr Γ] : Repr (ListBlank Γ) := ⟨fun _ _ => "LB"⟩
namespace ListBlank
def head {Γ : Type} [Inhabited Γ] : ListBlank Γ → Γ | nil => default | cons a _ => a
def tail {Γ : Type} : ListBlank Γ → ListBlank Γ | nil => .nil | cons _ l => l
def append {Γ : Type} (a : List Γ) (l : ListBlank Γ) : ListBlank Γ := a.reverse.foldl (fun t x => .cons x t) l
def mk {Γ : Type} (a : List Γ) : ListBlank Γ := append a .nil
def nth {Γ : Type} [Inhabited Γ] : ListBlank Γ → Nat → Γ | nil, _ => default | cons a _, 0 => a | cons _ l, n+1 => nth l n
def toListAux {Γ : Type} : ListBlank Γ → List Γ → List Γ | nil, acc => acc | cons a l, acc => toListAux l (a :: acc)
def toList {Γ : Type} (l : ListBlank Γ) : List Γ := (toListAux l []).reverse
end ListBlank
namespace Turing
abbrev ListBlank := _root_.ListBlank
export _root_.ListBlank (cons append)
end Turing
abbrev zB := ListBlank (Fin 2)
abbrev LB := ListBlank (Fin 2)
abbrev ZTape := ListBlank (Fin 2)
structure Tape (Γ : Type) where
  head : Γ
  left : ListBlank Γ
  right : ListBlank Γ
/-- state and tape -/
structure Cfg (Γ Λ : Type) where
  q : Option Λ
  tape : Tape Γ
abbrev Cfg.headRight (q : Fin 6) (l r : ListBlank (Fin 2)) : Cfg (Fin 2) (Fin 6) := ⟨some q, ⟨r.head, l, r.tail⟩⟩
abbrev Cfg.headLeft (q : Fin 6) (l r : ListBlank (Fin 2)) : Cfg (Fin 2) (Fin 6) := ⟨some q, ⟨l.head, l.tail, r⟩⟩
infixr:67 " >> " => ListBlank.cons
notation:67 s:67 " << " a:68 => ListBlank.cons a s
infixr:67 " +> " => ListBlank.append
notation:67 s:67 " <+ " l:68 => ListBlank.append l s
notation:65 l:66 " {{" q "}}> " r:66 => Cfg.headRight q l r
notation:65 l:66 " <{{" q "}} " r:66 => Cfg.headLeft q l r
instance {α : Type} : HPow (List α) Nat (List α) := ⟨fun w n => (List.replicate n w).flatten⟩
def init (l : List (Fin 2)) : Cfg (Fin 2) (Fin 6) := Cfg.headRight 0 .nil (ListBlank.mk l)
/-- cells put in front of an encoded half tape, or put there after dropping its first cell -/
inductive HalfTapeView (Γ : Type) where
  | id (p : List Γ)
  | tail (p : List Γ)
deriving Repr
def applyView : HalfTapeView (Fin 2) → ListBlank (Fin 2) → ListBlank (Fin 2)
  | .id p, l => ListBlank.append p l
  | .tail p, l => ListBlank.append p l.tail
/-- a configuration as `state left|head|right`, both halves nearest cell first, without blank ends -/
def cfgStr (c : Cfg (Fin 2) (Fin 6)) : String :=
  let t (l : ListBlank (Fin 2)) := (l.toList.reverse.dropWhile (· == 0)).reverse
  let f (l : ListBlank (Fin 2)) := String.join ((t l).map fun x => if x == 0 then "0" else "1")
  (match c.q with | some q => toString q.val | none => "H") ++ " " ++ f c.tape.left ++ "|" ++ (if c.tape.head == 0 then "0" else "1") ++ "|" ++ f c.tape.right
/-- cells written on both sides of the head -/
def cfgWid (c : Cfg (Fin 2) (Fin 6)) : Nat := c.tape.left.toList.length + c.tape.right.toList.length
/-- write 64 blank cells at the end of a short half tape, so that a rule that reads zeros there applies -/
def padZ (l : ListBlank (Fin 2)) : ListBlank (Fin 2) :=
  let rec short : ListBlank (Fin 2) → Nat → Bool | .nil, _ => true | .cons _ _, 0 => false | .cons _ t, n+1 => short t n
  if short l 63 then ListBlank.append (l.toList ++ List.replicate 64 0) .nil else l

/-- `List.rec` that the compiler accepts -/
def dmListRec {α : Type} {β : Type} (b : β) (f : α → List α → β → β) : List α → β
  | [] => b
  | x :: xs => f x xs (dmListRec b f xs)

instance reprFinFun {n : Nat} : Repr (Fin n → Nat) := ⟨fun f _ => repr ((List.finRange n).map f)⟩

/-- f^[n] x -/
def dmIter {α : Type} (f : α → α) : Nat → α → α | 0, x => x | n + 1, x => dmIter f n (f x)
notation:max f "^[" n "]" => dmIter f n

/-- does a half tape start with these cells -/
def dmHas (w : List Nat) (v : ListBlank (Fin 2)) : Bool :=
  (List.range w.length).all fun i => (v.nth i).val == w[i]!
def dmCut : Nat → ListBlank (Fin 2) → ListBlank (Fin 2) | 0, v => v | n + 1, v => dmCut n v.tail

namespace SixState
abbrev A : Fin 6 := 0
abbrev B : Fin 6 := 1
abbrev C : Fin 6 := 2
abbrev D : Fin 6 := 3
abbrev E : Fin 6 := 4
abbrev F : Fin 6 := 5
end SixState

def A : Fin 6 := 4

def B : Fin 6 := 5

def C : Fin 6 := 0

def D : Fin 6 := 1

def E : Fin 6 := 2

def F : Fin 6 := 3

def enc1 : List ℕ → ListBlank (Fin 2)
  | [] => default
  | a :: L => (([1] : List (Fin 2)) ^ (a + 1)) +> ((0 : Fin 2) >> enc1 L)

def inc1 : List ℕ → List ℕ
  | [] => [0]
  | a :: L => (a + 1) :: L

def cfg_BR1 (L R : List ℕ) : Cfg (Fin 2) (Fin 6) := (enc1 L) {{B}}> (enc1 R)

def cfg_FL1 (L R : List ℕ) : Cfg (Fin 2) (Fin 6) := (enc1 L) <{{F}} (enc1 R)

def cfg_AL1 (L R : List ℕ) : Cfg (Fin 2) (Fin 6) := (enc1 L) <{{A}} (enc1 R)

def cfg_CR1 (L R : List ℕ) : Cfg (Fin 2) (Fin 6) := (enc1 L) {{C}}> (enc1 R)

def inc1_2 (L : List ℕ) : List ℕ := inc1 (inc1 L)

def inc1_3 (L : List ℕ) : List ℕ := inc1 (inc1_2 L)

def tok10 (W : ListBlank (Fin 2)) : ListBlank (Fin 2) := (1 : Fin 2) >> (0 : Fin 2) >> W

def tok1 (W : ListBlank (Fin 2)) : ListBlank (Fin 2) := (1 : Fin 2) >> W

@[match_pattern] def tok0 (W : ListBlank (Fin 2)) : ListBlank (Fin 2) := (0 : Fin 2) >> W

def FwdA (L : List ℕ) (W : ListBlank (Fin 2)) : Cfg (Fin 2) (Fin 6) := (enc1 L) <{{A}} W

def FwdF : List ℕ → ListBlank (Fin 2) → Cfg (Fin 2) (Fin 6)
  | [], W => (enc1 [0]) <{{F}} W
  | a :: L, W => ((0 : Fin 2) >> (enc1 (a :: L)).tail) <{{F}} W

def RetB (L : List ℕ) (W : ListBlank (Fin 2)) : Cfg (Fin 2) (Fin 6) := (enc1 L) {{B}}> W

def RetC (L : List ℕ) (W : ListBlank (Fin 2)) : Cfg (Fin 2) (Fin 6) := (enc1 L) {{C}}> W

def RetD (L : List ℕ) (W : ListBlank (Fin 2)) : Cfg (Fin 2) (Fin 6) := (enc1 L) {{D}}> W

def RetE (L : List ℕ) (W : ListBlank (Fin 2)) : Cfg (Fin 2) (Fin 6) :=
  ((1 : Fin 2) >> enc1 L) {{E}}> W

def RetE0 (L : List ℕ) (W : ListBlank (Fin 2)) : Cfg (Fin 2) (Fin 6) :=
  ((0 : Fin 2) >> enc1 L) {{E}}> W

def RetA (L : List ℕ) (W : ListBlank (Fin 2)) : Cfg (Fin 2) (Fin 6) :=
  ((0 : Fin 2) >> enc1 L) {{A}}> W

inductive DMSt where
  | FwdA (a0 : List ℕ) (a1 : ListBlank (Fin 2))
  | FwdF (a0 : List ℕ) (a1 : ListBlank (Fin 2))
  | RetA (a0 : List ℕ) (a1 : ListBlank (Fin 2))
  | RetB (a0 : List ℕ) (a1 : ListBlank (Fin 2))
  | RetC (a0 : List ℕ) (a1 : ListBlank (Fin 2))
  | RetD (a0 : List ℕ) (a1 : ListBlank (Fin 2))
  | RetE (a0 : List ℕ) (a1 : ListBlank (Fin 2))
  | RetE0 (a0 : List ℕ) (a1 : ListBlank (Fin 2))
  | cfg_AL1 (a0 : List ℕ) (a1 : List ℕ)
  | cfg_BR1 (a0 : List ℕ) (a1 : List ℕ)
  | cfg_CR1 (a0 : List ℕ) (a1 : List ℕ)
  | cfg_FL1 (a0 : List ℕ) (a1 : List ℕ)
deriving Repr

-- R:stepPlus_BR1_full_drain
def dmR0 : DMSt → Option (Option DMSt)
  | .cfg_BR1 L (b :: R') => some (some (.cfg_CR1 (inc1_2 ((inc1^[b]) L)) R'))
  | _ => none

-- R:stepPlus_FL1_AL1_peel3
def dmR1 : DMSt → Option (Option DMSt)
  | .cfg_FL1 ((a + 3) :: L') R => some (some (.cfg_AL1 (a :: L') (0 :: inc1 R)))
  | _ => none

-- R:step_FwdA_nil
def dmR2 : DMSt → Option (Option DMSt)
  | .FwdA [] W => some (some (.RetB [0] W))
  | _ => none

-- R:step_FwdA_0
def dmR3 : DMSt → Option (Option DMSt)
  | .FwdA (0 :: L) W => some (some (.FwdF L (tok10 W)))
  | _ => none

-- R:step_FwdA_1
def dmR4 : DMSt → Option (Option DMSt)
  | .FwdA (1 :: L) W => some (some (.RetB (inc1 L) (tok10 W)))
  | _ => none

-- R:step_FwdA_ge2
def dmR5 : DMSt → Option (Option DMSt)
  | .FwdA ((a + 2) :: L) W => some (some (.FwdA (a :: L) (tok10 W)))
  | _ => none

-- R:step_FwdF_nil
def dmR6 : DMSt → Option (Option DMSt)
  | .FwdF [] W => some (some (.RetB [0] (tok1 W)))
  | _ => none

-- R:step_FwdF_0
def dmR7 : DMSt → Option (Option DMSt)
  | .FwdF (0 :: L) W => some (some (.FwdA L (tok1 (tok1 W))))
  | _ => none

-- R:step_FwdF_succ
def dmR8 : DMSt → Option (Option DMSt)
  | .FwdF ((a + 1) :: L) W => some (some (.FwdF (a :: L) (tok1 W)))
  | _ => none

-- R:step_RetB_tok10
def dmR9 : DMSt → Option (Option DMSt)
  | .RetB L dmv1 => if dmHas [1, 0] dmv1 then (let W := dmCut 2 dmv1; some (some (.RetC (inc1_2 L) W))) else none
  | _ => none

-- R:step_RetC_tok10
def dmR10 : DMSt → Option (Option DMSt)
  | .RetC L dmv1 => if dmHas [1, 0] dmv1 then (let W := dmCut 2 dmv1; some (some (.RetB (0 :: L) W))) else none
  | _ => none

-- R:step_RetD_tok10
def dmR11 : DMSt → Option (Option DMSt)
  | .RetD (d :: M) dmv1 => if dmHas [1, 0] dmv1 then (let W := dmCut 2 dmv1; some (some (.FwdF ((d + 1) :: M) (tok1 W)))) else none
  | _ => none

-- R:step_RetB_tok1
def dmR12 : DMSt → Option (Option DMSt)
  | .RetB L dmv1 => if dmHas [1] dmv1 then (let W := dmCut 1 dmv1; some (some (.RetB (inc1 L) W))) else none
  | _ => none

-- R:step_RetC_tok1
def dmR13 : DMSt → Option (Option DMSt)
  | .RetC L dmv1 => if dmHas [1] dmv1 then (let W := dmCut 1 dmv1; some (some (.RetA L W))) else none
  | _ => none

-- R:step_RetD_tok1
def dmR14 : DMSt → Option (Option DMSt)
  | .RetD L dmv1 => if dmHas [1] dmv1 then (let W := dmCut 1 dmv1; some (some (.RetE0 L W))) else none
  | _ => none

-- R:step_RetA_tok1
def dmR15 : DMSt → Option (Option DMSt)
  | .RetA L dmv1 => if dmHas [1] dmv1 then (let W := dmCut 1 dmv1; some (some (.FwdF L (tok10 W)))) else none
  | _ => none

-- R:step_RetB_tok0
def dmR16 : DMSt → Option (Option DMSt)
  | .RetB L dmv1 => if dmHas [0] dmv1 then (let W := dmCut 1 dmv1; some (some (.RetC (inc1 L) W))) else none
  | _ => none

-- R:step_RetC_tok0
def dmR17 : DMSt → Option (Option DMSt)
  | .RetC L dmv1 => if dmHas [0] dmv1 then (let W := dmCut 1 dmv1; some (some (.RetD (inc1 L) W))) else none
  | _ => none

-- R:step_RetD_tok0
def dmR18 : DMSt → Option (Option DMSt)
  | .RetD L dmv1 => if dmHas [0] dmv1 then (let W := dmCut 1 dmv1; some (some (.RetE L W))) else none
  | _ => none

-- R:step_RetE_tok0
def dmR19 : DMSt → Option (Option DMSt)
  | .RetE L dmv1 => if dmHas [0] dmv1 then (let W := dmCut 1 dmv1; some (some (.FwdA L (tok1 (tok1 W))))) else none
  | _ => none

-- R:step_RetE0_tok0
def dmR20 : DMSt → Option (Option DMSt)
  | .RetE0 (d :: M) dmv1 => if dmHas [0] dmv1 then (let W := dmCut 1 dmv1; some (some (.FwdF ((d + 1) :: M) (tok1 W)))) else none
  | _ => none

-- R:step_RetA_tok0
def dmR21 : DMSt → Option (Option DMSt)
  | .RetA L dmv1 => if dmHas [0] dmv1 then (let W := dmCut 1 dmv1; some (some (.RetB (0 :: L) W))) else none
  | _ => none

-- R:stepPlus_FwdF_cons
def dmR22 : DMSt → Option (Option DMSt)
  | .FwdF (a :: L) W => some (some (.FwdA L ((tok1^[a + 2]) W)))
  | _ => none

-- R:stepPlus_RetD_tok10
def dmR23 : DMSt → Option (Option DMSt)
  | .RetD (d :: M) dmv1 => if dmHas [1, 0] dmv1 then (let W := dmCut 2 dmv1; some (some (.FwdA M ((tok1^[d + 4]) W)))) else none
  | _ => none

-- R:stepPlus_RetE0_tok0
def dmR24 : DMSt → Option (Option DMSt)
  | .RetE0 (d :: M) dmv1 => if dmHas [0] dmv1 then (let W := dmCut 1 dmv1; some (some (.FwdA M ((tok1^[d + 4]) W)))) else none
  | _ => none

-- R:step_BR1_nil
def dmR25 : DMSt → Option (Option DMSt)
  | .cfg_BR1 L [] => some (some (.cfg_CR1 (inc1 L) []))
  | _ => none

-- R:step_BR1_0
def dmR26 : DMSt → Option (Option DMSt)
  | .cfg_BR1 L (0 :: R') => some (some (.cfg_CR1 (inc1_2 L) R'))
  | _ => none

-- R:step_BR1_succ
def dmR27 : DMSt → Option (Option DMSt)
  | .cfg_BR1 L ((b + 1) :: R') => some (some (.cfg_BR1 (inc1 L) (b :: R')))
  | _ => none

-- R:close_BR1
def dmR28 : DMSt → Option (Option DMSt)
  | .cfg_BR1 L R => some none
  | _ => none

-- R:step_FL1_nil
def dmR29 : DMSt → Option (Option DMSt)
  | .cfg_FL1 [] R => some (some (.cfg_FL1 [0] (inc1 R)))
  | _ => none

-- R:step_FL1_0
def dmR30 : DMSt → Option (Option DMSt)
  | .cfg_FL1 (0 :: L') R => some (some (.cfg_BR1 (inc1 L') (inc1 R)))
  | _ => none

-- R:step_FL1_succ
def dmR31 : DMSt → Option (Option DMSt)
  | .cfg_FL1 ((a + 1) :: L') R => some (some (.cfg_AL1 (a :: L') (inc1 R)))
  | _ => none

-- R:close_FL1
def dmR32 : DMSt → Option (Option DMSt)
  | .cfg_FL1 L R => some none
  | _ => none

-- R:step_AL1_nil
def dmR33 : DMSt → Option (Option DMSt)
  | .cfg_AL1 [] R => some (some (.cfg_BR1 [0] R))
  | _ => none

-- R:step_AL1_0_nil
def dmR34 : DMSt → Option (Option DMSt)
  | .cfg_AL1 [0] R => some (some (.cfg_FL1 [0] (0 :: R)))
  | _ => none

-- R:step_AL1_0_cons_in
def dmR35 : DMSt → Option (Option DMSt)
  | .cfg_AL1 (0 :: b :: L') R => some (some (.FwdF ((b + 1) :: L') (tok0 (enc1 R))))
  | _ => none

-- R:step_AL1_0_cons
def dmR36 : DMSt → Option (Option DMSt)
  | .cfg_AL1 (0 :: b :: L') R => some (some (.cfg_AL1 L' ((b + 2) :: R)))
  | _ => none

-- R:step_AL1_1
def dmR37 : DMSt → Option (Option DMSt)
  | .cfg_AL1 (1 :: L') R => some (some (.cfg_BR1 (inc1 L') (0 :: R)))
  | _ => none

-- R:step_AL1_ge2
def dmR38 : DMSt → Option (Option DMSt)
  | .cfg_AL1 ((a + 2) :: L') R => some (some (.cfg_AL1 (a :: L') (0 :: R)))
  | _ => none

-- R:close_AL1
def dmR39 : DMSt → Option (Option DMSt)
  | .cfg_AL1 L R => some none
  | _ => none

-- R:step_CR1_nil
def dmR40 : DMSt → Option (Option DMSt)
  | .cfg_CR1 L [] => some (some (.cfg_FL1 (inc1_2 L) [0]))
  | _ => none

-- R:step_CR1_0
def dmR41 : DMSt → Option (Option DMSt)
  | .cfg_CR1 L (0 :: R') => some (some (.cfg_BR1 (0 :: L) R'))
  | _ => none

-- R:step_CR1_ge2
def dmR42 : DMSt → Option (Option DMSt)
  | .cfg_CR1 L ((b + 2) :: R') => some (some (.cfg_AL1 (0 :: L) (b :: R')))
  | _ => none

-- R:step_CR1_1_entry
def dmR43 : DMSt → Option (Option DMSt)
  | .cfg_CR1 L (1 :: R') => some (some (.FwdF L (tok1 (tok0 (tok0 (enc1 R'))))))
  | _ => none

-- R:step_FwdA_1_retC
def dmR44 : DMSt → Option (Option DMSt)
  | .FwdA (1 :: L) W => some (some (.RetC (inc1_3 L) W))
  | _ => none

-- R:step_FwdA_2
def dmR45 : DMSt → Option (Option DMSt)
  | .FwdA (2 :: L) W => some (some (.FwdF L (tok10 (tok10 W))))
  | _ => none

-- R:step_FwdA_3_retB
def dmR46 : DMSt → Option (Option DMSt)
  | .FwdA (3 :: L) W => some (some (.RetB (0 :: inc1_3 L) W))
  | _ => none

-- R:step_FwdA_add4
def dmR47 : DMSt → Option (Option DMSt)
  | .FwdA ((a + 4) :: L) W => some (some (.FwdA (a :: L) (tok10 (tok10 W))))
  | _ => none

-- R:step_RetB_tok10_2
def dmR48 : DMSt → Option (Option DMSt)
  | .RetB (0 :: L) dmv2 => if dmHas [1, 0] dmv2 then (let dmv1 := dmCut 2 dmv2; if dmHas [1, 0] dmv1 then (let W := dmCut 2 dmv1; some (some (.RetB (0 :: 2 :: L) W))) else none) else none
  | _ => none

-- R:step_RetB_d_tok10_2
def dmR49 : DMSt → Option (Option DMSt)
  | .RetB (d :: M) dmv2 => if dmHas [1, 0] dmv2 then (let dmv1 := dmCut 2 dmv2; if dmHas [1, 0] dmv1 then (let W := dmCut 2 dmv1; some (some (.RetB (0 :: (d + 2) :: M) W))) else none) else none
  | _ => none

-- R:step_FwdF_nil_retB
def dmR50 : DMSt → Option (Option DMSt)
  | .FwdF [] W => some (some (.RetB [1] W))
  | _ => none

-- R:close_CR1
def dmR51 : DMSt → Option (Option DMSt)
  | .cfg_CR1 L R => some none
  | _ => none

-- R:stepPlus_FL1_one_cons
def dmR52 : DMSt → Option (Option DMSt)
  | .cfg_FL1 (1 :: b :: L'') R => some (some (.cfg_AL1 L'' ((b + 2) :: inc1 R)))
  | _ => none

-- R:stepPlus_CR1_double_zero
def dmR53 : DMSt → Option (Option DMSt)
  | .cfg_CR1 L (0 :: 0 :: R'') => some (some (.cfg_CR1 (2 :: L) R''))
  | _ => none

-- R:turnaround_BR1_nil_to_FL1
def dmR54 : DMSt → Option (Option DMSt)
  | .cfg_BR1 L [] => some (some (.cfg_FL1 (inc1_2 (inc1 L)) [0]))
  | _ => none

-- R:turnaround_AL1_nil_0
def dmR55 : DMSt → Option (Option DMSt)
  | .cfg_AL1 [] (0 :: R') => some (some (.cfg_CR1 [2] R'))
  | _ => none

-- R:turnaround_AL1_0_nil_to_BR1
def dmR56 : DMSt → Option (Option DMSt)
  | .cfg_AL1 [0] R => some (some (.cfg_BR1 [0] (1 :: R)))
  | _ => none

def dmPad : DMSt → DMSt
  | .FwdA a0 a1 => .FwdA a0 (padZ a1)
  | .FwdF a0 a1 => .FwdF a0 (padZ a1)
  | .RetA a0 a1 => .RetA a0 (padZ a1)
  | .RetB a0 a1 => .RetB a0 (padZ a1)
  | .RetC a0 a1 => .RetC a0 (padZ a1)
  | .RetD a0 a1 => .RetD a0 (padZ a1)
  | .RetE a0 a1 => .RetE a0 (padZ a1)
  | .RetE0 a0 a1 => .RetE0 a0 (padZ a1)
  | .cfg_AL1 a0 a1 => .cfg_AL1 a0 a1
  | .cfg_BR1 a0 a1 => .cfg_BR1 a0 a1
  | .cfg_CR1 a0 a1 => .cfg_CR1 a0 a1
  | .cfg_FL1 a0 a1 => .cfg_FL1 a0 a1

def dmStep0 (s : DMSt) : Option (Option DMSt) :=
  dmR0 s <|> dmR1 s <|> dmR2 s <|> dmR3 s <|> dmR4 s <|> dmR5 s <|> dmR6 s <|> dmR7 s <|> dmR8 s <|> dmR9 s <|> dmR10 s <|> dmR11 s <|> dmR12 s <|> dmR13 s <|> dmR14 s <|> dmR15 s <|> dmR16 s <|> dmR17 s <|> dmR18 s <|> dmR19 s <|> dmR20 s <|> dmR21 s <|> dmR22 s <|> dmR23 s <|> dmR24 s <|> dmR25 s <|> dmR26 s <|> dmR27 s <|> dmR28 s <|> dmR29 s <|> dmR30 s <|> dmR31 s <|> dmR32 s <|> dmR33 s <|> dmR34 s <|> dmR35 s <|> dmR36 s <|> dmR37 s <|> dmR38 s <|> dmR39 s <|> dmR40 s <|> dmR41 s <|> dmR42 s <|> dmR43 s <|> dmR44 s <|> dmR45 s <|> dmR46 s <|> dmR47 s <|> dmR48 s <|> dmR49 s <|> dmR50 s <|> dmR51 s <|> dmR52 s <|> dmR53 s <|> dmR54 s <|> dmR55 s <|> dmR56 s

def dmStart : DMSt := .cfg_AL1 [0] [1]

def dmStep (s : DMSt) : Option DMSt := match dmStep0 (dmPad s) with | some r => r | none => none

def dmCfg : DMSt → Cfg (Fin 2) (Fin 6)
  | .FwdA a0 a1 => FwdA a0 a1
  | .FwdF a0 a1 => FwdF a0 a1
  | .RetA a0 a1 => RetA a0 a1
  | .RetB a0 a1 => RetB a0 a1
  | .RetC a0 a1 => RetC a0 a1
  | .RetD a0 a1 => RetD a0 a1
  | .RetE a0 a1 => RetE a0 a1
  | .RetE0 a0 a1 => RetE0 a0 a1
  | .cfg_AL1 a0 a1 => cfg_AL1 a0 a1
  | .cfg_BR1 a0 a1 => cfg_BR1 a0 a1
  | .cfg_CR1 a0 a1 => cfg_CR1 a0 a1
  | .cfg_FL1 a0 a1 => cfg_FL1 a0 a1

def dmStr (s : DMSt) : String := cfgStr (dmCfg s)
def dmWid (s : DMSt) : Nat := cfgWid (dmCfg s)

-- ---- running it (tools/outside/main.lean) ----

/-- the largest number written in a text, and the digits it has; digits inside a name (`w1110`) do not count -/
def dmNum (t : String) : Nat × Nat := Id.run do
  let mut best := 0
  let mut most := 0
  let mut n := 0
  let mut digits := 0
  let mut name := false
  for c in t.toList do
    if c.isAlpha || c == '_' then name := true
    else if !c.isDigit then name := false
    if c.isDigit && !name then
      n := if digits < 18 then 10 * n + (c.toNat - 48) else n
      digits := digits + 1
    else
      if digits > most then most := digits
      if n > best then best := n
      n := 0
      digits := 0
  return (max best n, max most digits)

/-- print the tape before each of the first `n` macro steps, as long as the state's numbers stay small -/
def dmShow : Nat → type_of% dmStart → IO Unit
  | 0, _ => pure ()
  | n + 1, s => do
    if (dmNum (reprStr s)).1 > 20000 then return
    IO.println ("C " ++ dmStr s)
    match dmStep s with
    | none => IO.println "STOP"
    | some t => dmShow n t

/-- run until `lim` milliseconds after `t0`: the clock is read once per chunk of macro steps -/
partial def dmLoop (t0 lim chunk n : Nat) (s : type_of% dmStart) : IO Unit := do
  let mut s := s
  for i in [0:chunk] do
    match dmStep s with
    | none =>
      IO.println s!"STOP {n + i} {(dmNum (reprStr s)).2}"
      return
    | some t => s := t
  let now ← IO.monoMsNow
  if now - t0 > lim then
    IO.println s!"RAN {n + chunk} {(dmNum (reprStr s)).2}"
  else
    dmLoop t0 lim (if (now - t0) * 20 < lim then chunk * 2 else chunk) (n + chunk) s

/-- WIDE true: in the first 120 states the tape is at least a hundredth as wide as the state's largest number.
Then RAN macro-steps digits-of-the-largest-number, or STOP if no step applies. -/
def main (a : List String) : IO Unit := do
  let mut s := dmStart
  let mut wide := true
  for _ in [0:120] do
    let k := (dmNum (reprStr s)).1
    if k > 100000 then break
    if dmWid s * 100 < k then wide := false
    match dmStep s with
    | none => break
    | some t => s := t
  IO.println s!"WIDE {wide}"
  dmLoop (← IO.monoMsNow) (a.head!.toNat! * 1000) 1 0 dmStart

#eval dmShow 500 dmStart
