import TM.FrontRun

/-!
# The two-word sweepers: very long runs in compiled code

`runC` is the program of `TM.FrontRun` as one tail-recursive function, for `native_decide`.  It is proved to agree with `eval`
and `runs`, so `far_bound` gives the same bound on the running time as `runs_bound`.
-/

namespace TM.Front

open TM.Push

/-- One round: the same steps as `eval`. -/
def evalC (one : One) : Nat → List Tok → Nat → Mode → Nat → List Tok → Option (List Tok × Nat)
  | 0, _, _, _, _, _ => none
  | f + 1, acc, c, .W, n, l => match n with
    | 0 => some (acc.reverseAux l, c)
    | n + 1 => match l with
      | [] => evalC one f (digit ((n + 2) % 3) :: acc) c .W ((n + 2) / 3) []
      | .d0 :: l => evalC one f (digit ((n + 1) % 3) :: acc) c .W ((n + 1) / 3) l
      | .d1 :: l => evalC one f (digit ((n + 2) % 3) :: acc) c .W ((n + 2) / 3) l
      | .d2 :: l => evalC one f (digit ((n + 3) % 3) :: acc) c .W ((n + 3) / 3) l
      | .sep :: l => evalC one f (.sep :: acc) c .W (2 * (n + 1)) l
  | f + 1, acc, c, .Z, n, l => match n with
    | 0 => match l with
      | [] => some (acc.reverseAux [], c)
      | .d0 :: _ => none
      | .d1 :: _ => none
      | .d2 :: l => evalC one f (.d0 :: acc) c .Z 0 l
      | .sep :: l => evalC one f (.d0 :: acc) c .F 0 l
    | n + 1 => evalC one f acc c .O n l
  | f + 1, acc, c, .O, n, l => match l with
    | [] => evalC one f acc c .W n [.d2]
    | .d0 :: l => evalC one f (.sep :: acc) c .W (2 * n) l
    | .d1 :: l => match n with
      | 0 => none
      | n + 1 => evalC one f (.sep :: acc) c .W (2 * n) l
    | .d2 :: l => evalC one f (digit ((n + 1) % 3) :: acc) c .Z ((n + 1) / 3) l
    | .sep :: l => evalC one f (digit ((n + 1) % 3) :: acc) c .F ((n + 1) / 3) l
  | f + 1, acc, c, .F, n, l => match l with
    | [] => evalC one f acc c .W n [.d2]
    | .d0 :: l => evalC one f (digit ((n + 2) % 3) :: acc) c .F ((n + 2) / 3) l
    | .d1 :: l => match n with
      | 0 => none
      | n + 1 => match one n l with
        | (p, ⟨m, i, r⟩) => evalC one f (p.reverseAux acc) (max c n) m i r
    | .d2 :: l => evalC one f (.sep :: acc) c .Z (2 * n) l
    | .sep :: l => evalC one f (.sep :: acc) c .F (2 * n) l

theorem evalC_eq (one : One) (f : Nat) : ∀ acc c m n l, evalC one f acc c m n l = eval one f acc c m n l := by
  induction f with
  | zero => intros; rfl
  | succ f ih =>
    have gd (acc : List Tok) (x c n : Nat) (m : Mode) (l : List Tok) : evalC one f (digit x :: acc) c m n l =
        goD (fun a => eval one f a c m n l) acc x := by rw [goD_eq, ih]; rfl
    intro acc c m n l
    cases m
    · rcases n with _ | n
      · rfl
      · rcases l with _ | ⟨_ | _ | _ | _, l⟩ <;> first | exact gd _ _ _ _ _ _ | exact ih _ _ _ _ _
    · rcases n with _ | n
      · rcases l with _ | ⟨_ | _ | _ | _, l⟩ <;> first | rfl | exact ih _ _ _ _ _
      · exact ih _ _ _ _ _
    · rcases l with _ | ⟨_ | _ | _ | _, l⟩
      · exact ih _ _ _ _ _
      · exact ih _ _ _ _ _
      · rcases n with _ | n
        · rfl
        · exact ih _ _ _ _ _
      · exact gd _ _ _ _ _ _
      · exact gd _ _ _ _ _ _
    · rcases l with _ | ⟨_ | _ | _ | _, l⟩
      · exact ih _ _ _ _ _
      · exact gd _ _ _ _ _ _
      · rcases n with _ | n
        · rfl
        · exact ih _ _ _ _ _
      · exact ih _ _ _ _ _
      · exact ih _ _ _ _ _

/-- `k` rounds; `t` is the sum of the bounds. -/
def runC (one : One) (f : Nat) : Nat → List Tok → Nat → Option (List Tok × Nat)
  | 0, l, t => some (l, t)
  | k + 1, l, t => match evalC one f [] 0 .F 1 l with
    | none => none
    | some (l', c) => runC one f k l' (t + c)

theorem runC_eq (one : One) (f : Nat) : ∀ k l t, runC one f k l t = runs one f k l t
  | 0, _, _ => rfl
  | k + 1, l, t => by
    unfold runC runs
    rw [evalC_eq]
    split <;> simp_all [runC_eq one f k]

/-- `k` rounds from `l` take at least `T` steps. -/
def far (one : One) (f k T : Nat) (l : List Tok) : Bool :=
  match runC one f k l 0 with | none => false | some (_, t) => Nat.ble T t

section Machine

variable {Q : Type} {δ : Q → Bool → Option (Bool × Dir × Q)} {A B C D E X : Q}

/-- **After `T` steps the machine is still running**, if the program says so. -/
theorem far_bound (h : Rows δ A B C D E) (hX : X = A ∨ δ X false = some (false, .L, C))
    (B' : CBase (Visit δ D E X)) {one : One} (H : one.Ok (Visit δ D E X)) {l : List Tok} {n f k T : Nat} {c : Cfg Q}
    (hs : steps δ n c = some (cfg A (word l))) (e : far one f k T l = true) : ∃ c', steps δ T c = some c' := by
  refine runs_bound h hX B' H hs (k := k) (f := f) ?_
  rw [far, runC_eq] at e
  exact e

end Machine

end TM.Front
