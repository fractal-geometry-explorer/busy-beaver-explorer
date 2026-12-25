/-
Runnable copy of DeepMind's macro steps for 1RB0RF_1RC1RE_0LD---_1LE1LD_1RF0RF_0RA0LB.

Adapted from google-deepmind/cryptids:
  BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0RF_1RC1RE_0LDHHH_1LE1LD_1RF0RF_0RA0LB.lean
    (main, commit b4d84c3)
  BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0RF_1RC1RE_0LDHHH_1LE1LD_1RF0RF_0RA0LB/Proof.lean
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

abbrev A : Fin 6 := 0
abbrev B : Fin 6 := 1
abbrev C : Fin 6 := 2
abbrev D : Fin 6 := 3
abbrev E : Fin 6 := 4
abbrev F : Fin 6 := 5
namespace SixState
abbrev A : Fin 6 := 0
abbrev B : Fin 6 := 1
abbrev C : Fin 6 := 2
abbrev D : Fin 6 := 3
abbrev E : Fin 6 := 4
abbrev F : Fin 6 := 5
end SixState

inductive SegMode where
  | mEL
  | mAR
  | mBR
  | mFR
deriving Repr

inductive ZClass where
  | z0 | z1 | z2 | z3o | z4e
deriving Repr

inductive AClass where
  | a0 | a1 | a2
deriving Repr

inductive LTag where
  | nil
  | el (z : ZClass) (a : AClass)
deriving Repr

inductive RTag where
  | nil | d0 | d1 | d2
deriving Repr

def oRun : ℕ → List (Fin 2)
  | 0 => [1, 0]
  | a + 1 => 1 :: oRun a

def lBlock : ℕ × ℕ → List (Fin 2)
  | (0, a) => oRun a
  | (z + 1, a) => 0 :: lBlock (z, a)

def zRun : ℕ → List (Fin 2)
  | 0 => [0]
  | r + 1 => 0 :: zRun r

def rWord : ℕ × ℕ → List (Fin 2)
  | (0, r) => 1 :: zRun r
  | (d + 1, r) => 1 :: rWord (d, r)

def encLeft : List (ℕ × ℕ) → zB
  | [] => default
  | p :: L => lBlock p +> encLeft L

def encRight : List (ℕ × ℕ) → zB
  | [] => default
  | p :: R => rWord p +> encRight R

def zClass : ℕ → ZClass
  | 0 => .z0
  | 1 => .z1
  | 2 => .z2
  | 3 => .z3o
  | 4 => .z4e
  | z + 5 => zClass (z + 3)

def aClass : ℕ → AClass
  | 0 => .a0
  | 1 => .a1
  | _ + 2 => .a2

def lTag : List (ℕ × ℕ) → LTag
  | [] => .nil
  | (z, a) :: _ => .el (zClass z) (aClass a)

def rTag : List (ℕ × ℕ) → RTag
  | [] => .nil
  | (0, _) :: _ => .d0
  | (1, _) :: _ => .d1
  | (_ + 2, _) :: _ => .d2

def mOk_EL_2 : LTag → Bool
  | .el .z0 .a2 | .el .z1 .a1 | .el .z2 .a2 | .el .z3o .a1 | .el .z4e .a2 => true
  | _ => false

def mOk_EL_3 : LTag → Bool
  | .nil | .el .z0 .a2 | .el .z1 .a1 | .el .z2 .a2 | .el .z3o .a1 | .el .z4e .a2 => true
  | _ => false

def mOk_AR_0 : LTag → Bool
  | .el .z1 .a2 | .el .z2 .a1 | .el .z3o .a2 | .el .z4e .a1 => true
  | _ => false

def mOk_AR_1 : LTag → Bool
  | .el .z1 .a2 | .el .z2 .a1 | .el .z3o .a2 | .el .z4e .a1 => true
  | _ => false

def mOk_AR_2 : LTag → Bool
  | .el .z1 .a2 | .el .z2 .a1 | .el .z3o .a2 | .el .z4e .a1 => true
  | _ => false

def mOk_AR_3 : LTag → Bool
  | .el .z1 .a2 | .el .z2 .a1 | .el .z3o .a2 | .el .z4e .a1 => true
  | _ => false

def mOk_BR_0 : LTag → Bool
  | .el .z0 .a0 => true
  | _ => false

def mOk_BR_1 : LTag → Bool
  | .el .z0 .a0 => true
  | _ => false

def mOk_BR_2 : LTag → Bool
  | .el .z0 .a0 => true
  | _ => false

def mOk_BR_3 : LTag → Bool
  | .el .z0 .a0 => true
  | _ => false

def mOk_FR_0 : LTag → Bool
  | .el .z0 .a2 => true
  | _ => false

def mOk_FR_1 : LTag → Bool
  | .el .z0 .a1 | .el .z0 .a2 | .el .z1 .a1 | .el .z2 .a2 | .el .z3o .a1 | .el .z4e .a2 => true
  | _ => false

def mOk_FR_2 : LTag → Bool
  | .el .z0 .a0 | .el .z0 .a1 | .el .z0 .a2 | .el .z1 .a1 | .el .z1 .a2 | .el .z2 .a2 | .el .z3o .a1 | .el .z4e .a2 => true
  | _ => false

def mOk_FR_3 : LTag → Bool
  | .el .z0 .a0 | .el .z0 .a1 | .el .z0 .a2 | .el .z1 .a1 | .el .z1 .a2 | .el .z2 .a2 | .el .z3o .a1 | .el .z4e .a2 => true
  | _ => false

def modeEL (lt : LTag) (rt : RTag) : Bool :=
  match rt with
  | .nil => false
  | .d0 => false
  | .d1 => mOk_EL_2 lt
  | .d2 => mOk_EL_3 lt

def modeAR (lt : LTag) (rt : RTag) : Bool :=
  match rt with
  | .nil => mOk_AR_0 lt
  | .d0 => mOk_AR_1 lt
  | .d1 => mOk_AR_2 lt
  | .d2 => mOk_AR_3 lt

def modeBR (lt : LTag) (rt : RTag) : Bool :=
  match rt with
  | .nil => mOk_BR_0 lt
  | .d0 => mOk_BR_1 lt
  | .d1 => mOk_BR_2 lt
  | .d2 => mOk_BR_3 lt

def modeFR (lt : LTag) (rt : RTag) : Bool :=
  match rt with
  | .nil => mOk_FR_0 lt
  | .d0 => mOk_FR_1 lt
  | .d1 => mOk_FR_2 lt
  | .d2 => mOk_FR_3 lt

def modeOk (m : SegMode) (lt : LTag) (rt : RTag) : Bool :=
  match m with
  | .mEL => modeEL lt rt
  | .mAR => modeAR lt rt
  | .mBR => modeBR lt rt
  | .mFR => modeFR lt rt

def prepend00L : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, Lt => Lt
  | k + 1, Lt => (0, 0) :: prepend00L k Lt

abbrev SegState := SegMode × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)

def evalSegCfg : SegMode → List (ℕ × ℕ) → List (ℕ × ℕ) → Cfg (Fin 2) (Fin 6)
  | .mEL, L, R => (applyView (.id []) (encLeft L)) <{{4}} (applyView (.id []) (encRight R))
  | .mAR, L, R => (applyView (.id []) (encLeft L)) {{0}}> (applyView (.id []) (encRight R))
  | .mBR, L, R => (applyView (.id []) (encLeft L)) {{1}}> (applyView (.id []) (encRight R))
  | .mFR, L, R => (applyView (.id []) (encLeft L)) {{5}}> (applyView (.id []) (encRight R))

def evalCfg (s : SegState) : Cfg (Fin 2) (Fin 6) :=
  evalSegCfg s.1 (prepend00L s.2.1 s.2.2.1) s.2.2.2

def push1L : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | (0, a) :: Lt => (0, a + 1) :: Lt
  | (z + 1, a) :: Lt => (0, 0) :: (z, a) :: Lt

def addZero1L : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (z, a) :: Lt => (z + 1, a) :: Lt

def s₀ : SegState := (.mBR, 1, [], [])

inductive DMSt where
  | evalCfg (a0 : SegState)
  | evalSegCfg (a0 : SegMode) (a1 : List (ℕ × ℕ)) (a2 : List (ℕ × ℕ))
deriving Repr

-- R:step_mEL_nil
def dmR0 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mEL [] R => some (some (.evalSegCfg .mFR [(0, 0)] R))
  | _ => none

-- R:step_mEL_0_0
def dmR1 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mEL ((0, 0) :: Lt) R => some (some (.evalSegCfg .mFR (addZero1L (addZero1L Lt)) R))
  | _ => none

-- R:step_mEL_0_succ
def dmR2 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mEL ((0, a + 1) :: Lt) R => some (some (.evalSegCfg .mFR ((1, a) :: Lt) R))
  | _ => none

-- R:step_mEL_1
def dmR3 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mEL ((1, a) :: Lt) R => some (some (.evalSegCfg .mFR ((0, a + 1) :: Lt) R))
  | _ => none

-- R:step_mEL_zsucc2
def dmR4 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mEL ((z + 2, a) :: Lt) R => some (some (.evalSegCfg .mFR ((0, 0) :: (z, a) :: Lt) R))
  | _ => none

-- R:step_mAR_nil
def dmR5 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mAR L [] => some (some (.evalSegCfg .mBR (push1L L) []))
  | _ => none

-- R:step_mAR_0_0
def dmR6 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mAR L ((0, 0) :: Rt) => some (some (.evalSegCfg .mAR (addZero1L (addZero1L L)) Rt))
  | _ => none

-- R:step_mAR_0_1
def dmR7 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mAR L ((0, 1) :: Rt) => some (some (.evalSegCfg .mBR (push1L (addZero1L (addZero1L L))) Rt))
  | _ => none

-- R:step_mAR_0_2_halt
def dmR8 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mAR L ((0, 2) :: r1 :: Rt2) => some none
  | _ => none

-- R:step_mAR_0_r3
def dmR9 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mAR L ((0, r + 3) :: Rt) => some (some (.evalSegCfg .mEL (addZero1L L) ((2, r) :: Rt)))
  | _ => none

-- R:step_mAR_succ
def dmR10 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mAR L ((d + 1, r) :: Rt) => some (some (.evalSegCfg .mFR (addZero1L L) ((d, r) :: Rt)))
  | _ => none

-- R:step_mBR_nil_nil
def dmR11 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mBR [] [] => some (some (.evalSegCfg .mEL [] [(1, 0)]))
  | _ => none

-- R:step_mBR_zsucc_nil
def dmR12 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mBR ((z + 1, a) :: Lt) [] => some (some (.evalSegCfg .mEL ((z, a) :: Lt) [(1, 0)]))
  | _ => none

-- R:step_mBR_z0_nil
def dmR13 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mBR ((0, a) :: Lt) [] => some (some (.evalSegCfg .mEL Lt [(a + 2, 0)]))
  | _ => none

-- R:step_mBR_0_0
def dmR14 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mBR L ((0, 0) :: Rt) => some (some (.evalSegCfg .mFR (push1L (push1L L)) Rt))
  | _ => none

-- R:step_mBR_0_1
def dmR15 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mBR L ((0, 1) :: Rt) => some (some (.evalSegCfg .mAR (addZero1L (push1L (push1L L))) Rt))
  | _ => none

-- R:step_mBR_0_2
def dmR16 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mBR L ((0, 2) :: Rt) => some (some (.evalSegCfg .mBR (push1L (addZero1L (push1L (push1L L)))) Rt))
  | _ => none

-- R:step_mBR_0_3_halt
def dmR17 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mBR L ((0, 3) :: r1 :: Rt2) => some none
  | _ => none

-- R:step_mBR_0_r4
def dmR18 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mBR L ((0, r + 4) :: Rt) => some (some (.evalSegCfg .mEL (push1L (push1L L)) ((2, r) :: Rt)))
  | _ => none

-- R:step_mBR_1_0
def dmR19 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mBR L ((1, 0) :: Rt) => some (some (.evalSegCfg .mAR (addZero1L (addZero1L (push1L L))) Rt))
  | _ => none

-- R:step_mBR_1_1
def dmR20 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mBR L ((1, 1) :: Rt) => some (some (.evalSegCfg .mBR (push1L (addZero1L (addZero1L (push1L L)))) Rt))
  | _ => none

-- R:step_mBR_1_2_halt
def dmR21 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mBR L ((1, 2) :: r1 :: Rt2) => some none
  | _ => none

-- R:step_mBR_1_r3
def dmR22 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mBR L ((1, r + 3) :: Rt) => some (some (.evalSegCfg .mEL (addZero1L (push1L L)) ((2, r) :: Rt)))
  | _ => none

-- R:step_mBR_succ2
def dmR23 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mBR L ((d + 2, r) :: Rt) => some (some (.evalSegCfg .mFR (addZero1L (push1L L)) ((d, r) :: Rt)))
  | _ => none

-- R:step_mFR_nil_r
def dmR24 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mFR L [] => some (some (.evalSegCfg .mAR (addZero1L L) []))
  | _ => none

-- R:step_mFR_z0_0_0
def dmR25 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mFR ((0, a) :: Lt) ((0, 0) :: Rt) => some (some (.evalSegCfg .mAR ((1, a + 1) :: Lt) Rt))
  | _ => none

-- R:step_mFR_z0_0_1
def dmR26 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mFR ((0, a) :: Lt) ((0, 1) :: Rt) => some (some (.evalSegCfg .mBR ((0, 0) :: (0, a + 1) :: Lt) Rt))
  | _ => none

-- R:step_mFR_z0_0_2_halt
def dmR27 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mFR ((0, a) :: Lt) ((0, 2) :: r1 :: Rt2) => some none
  | _ => none

-- R:step_mFR_z0_0_r3
def dmR28 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mFR ((0, a) :: Lt) ((0, r + 3) :: Rt) => some (some (.evalSegCfg .mEL ((0, a + 1) :: Lt) ((2, r) :: Rt)))
  | _ => none

-- R:step_mFR_z0_succ
def dmR29 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mFR ((0, a) :: Lt) ((d + 1, r) :: Rt) => some (some (.evalSegCfg .mFR ((0, a + 1) :: Lt) ((d, r) :: Rt)))
  | _ => none

-- R:step_mFR_nil_0_0_nil
def dmR30 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mFR [] [(0, 0)] => some (some (.evalSegCfg .mEL [] [(1, 0)]))
  | _ => none

-- R:step_mFR_nil_0_cons
def dmR31 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mFR [] ((0, r) :: r1 :: Rt2) => some (some (.evalSegCfg .mEL [] ((1, r + 1) :: r1 :: Rt2)))
  | _ => none

-- R:step_mFR_nil_succ
def dmR32 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mFR [] ((d + 1, r) :: Rt) => some (some (.evalSegCfg .mEL [] ((1, 0) :: (d, r) :: Rt)))
  | _ => none

-- R:step_mFR_z1_0_0_nil
def dmR33 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mFR ((1, a) :: Lt) [(0, 0)] => some (some (.evalSegCfg .mEL Lt [(a + 2, 0)]))
  | _ => none

-- R:step_mFR_z1_0_cons
def dmR34 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mFR ((1, a) :: Lt) ((0, r) :: r1 :: Rt2) => some (some (.evalSegCfg .mEL Lt ((a + 2, r + 1) :: r1 :: Rt2)))
  | _ => none

-- R:step_mFR_z1_succ
def dmR35 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mFR ((1, a) :: Lt) ((d + 1, r) :: Rt) => some (some (.evalSegCfg .mEL Lt ((a + 2, 0) :: (d, r) :: Rt)))
  | _ => none

-- R:step_mFR_zsucc2_0_0_nil
def dmR36 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mFR ((z + 2, a) :: Lt) [(0, 0)] => some (some (.evalSegCfg .mEL ((z, a) :: Lt) [(1, 0)]))
  | _ => none

-- R:step_mFR_zsucc2_0_cons
def dmR37 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mFR ((z + 2, a) :: Lt) ((0, r) :: r1 :: Rt2) => some (some (.evalSegCfg .mEL ((z, a) :: Lt) ((1, r + 1) :: r1 :: Rt2)))
  | _ => none

-- R:step_mFR_zsucc2_succ
def dmR38 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mFR ((z + 2, a) :: Lt) ((d + 1, r) :: Rt) => some (some (.evalSegCfg .mEL ((z, a) :: Lt) ((1, 0) :: (d, r) :: Rt)))
  | _ => none

-- R:step_mAR_sweep
def dmR39 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mAR L R => if modeOk .mAR (lTag L) (rTag R) = true then (some none) else none
  | _ => none

def dmPad : DMSt → DMSt
  | .evalCfg a0 => .evalCfg a0
  | .evalSegCfg a0 a1 a2 => .evalSegCfg a0 a1 a2

def dmStep0 (s : DMSt) : Option (Option DMSt) :=
  dmR0 s <|> dmR1 s <|> dmR2 s <|> dmR3 s <|> dmR4 s <|> dmR5 s <|> dmR6 s <|> dmR7 s <|> dmR8 s <|> dmR9 s <|> dmR10 s <|> dmR11 s <|> dmR12 s <|> dmR13 s <|> dmR14 s <|> dmR15 s <|> dmR16 s <|> dmR17 s <|> dmR18 s <|> dmR19 s <|> dmR20 s <|> dmR21 s <|> dmR22 s <|> dmR23 s <|> dmR24 s <|> dmR25 s <|> dmR26 s <|> dmR27 s <|> dmR28 s <|> dmR29 s <|> dmR30 s <|> dmR31 s <|> dmR32 s <|> dmR33 s <|> dmR34 s <|> dmR35 s <|> dmR36 s <|> dmR37 s <|> dmR38 s <|> dmR39 s

def dmStart : DMSt := .evalCfg s₀

def dmDown : DMSt → Option DMSt
  | .evalCfg s => some (.evalSegCfg s.1 (prepend00L s.2.1 s.2.2.1) s.2.2.2)
  | _ => none

def dmUp : DMSt → Option DMSt
  | _ => none

def dmForms (s : DMSt) : List DMSt :=
  let d := dmDown s
  [some s, d, d.bind dmDown, dmUp s, d.bind dmUp].filterMap id

def dmNorm (s : DMSt) : List DMSt :=
  ([] : List (Option (Option DMSt))).filterMap (·.bind id)

def dmStep (s : DMSt) : Option DMSt :=
  let s := dmPad s
  match dmStep0 s with
  | some r => r
  | none =>
    let l := dmForms s
    match l.findSome? dmStep0 with
    | some r => r
    | none => ((l.flatMap fun x => (dmNorm x).flatMap dmForms).findSome? dmStep0).bind id

def dmCfg : DMSt → Cfg (Fin 2) (Fin 6)
  | .evalCfg a0 => evalCfg a0
  | .evalSegCfg a0 a1 a2 => evalSegCfg a0 a1 a2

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
