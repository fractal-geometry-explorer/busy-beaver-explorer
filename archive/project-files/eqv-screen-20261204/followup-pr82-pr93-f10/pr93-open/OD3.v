From BusyCoq Require Import Individual62.
Require Import List PeanoNat NArith PArith ZifyNat Lia String.
Import ListNotations.
Open Scope list_scope.
Open Scope sym_scope.

Definition tm : TM := TM_from_str "1RB1RD_1LC0RE_1LD1LC_1RA0LE_1LC0RF_0RD---".

Module MO3.

Local Infix "/" := Nat.div : nat_scope.
Local Infix "mod" := Nat.modulo (at level 40, no associativity) : nat_scope.

Definition o_tm : TM := Eval compute in (TM_from_str "1LB1RD_1LC0RA_0LD1LB_1LE0LF_0RA1RE_---0LA").
Definition src_tm : TM := Eval compute in (TM_from_str "1RB1RA_1LC0RE_1LD1LB_1RA0LE_1RA0LF_0LB---").
Local Notation "c -->* c'" := (c -[ src_tm ]->* c') (at level 40).

Definition permState (q : Q) : Q :=
  match q with
  | A => C | B => D | C => A | D => B | E => E | F => F
  end.

(* ========================================================================== *)
(* Section 1: Words, Configurations, and 21 Macro Rules                       *)
(* ========================================================================== *)

Definition D_word (n : nat) : list Sym := [1] ++ [1; 1]^^n ++ [0; 0].
Definition S_word (n : nat) : list Sym := [1] ++ [0; 1]^^(1 + n).
Definition PL_word (n : nat) : list Sym :=
  [1; 0]^^(n + 4) ++ [1; 1]^^n ++ S_word 0 ++ S_word 0.

Definition CfgR (l r : side) := l {{A}}> [0; 1; 0; 0] *> r.
Definition CfgL (l r : side) := l <{{B}} [1] *> r.
Definition CfgJ (l r : side) := l <{{C}} [1; 0; 0] *> r.

Definition call (r s : side) : Prop := forall l, CfgR l r -->* CfgL l s.

Inductive calls : nat -> side -> side -> Prop :=
| calls_O r : calls 0 r r
| calls_S n r s t : call r s -> calls n s t -> calls (S n) r t.


Definition DefWord (a k : nat) : list Sym :=
  [1; 0]^^a ++ [1]^^k ++ [0; 1] ++ S_word 0.

Definition mod2_1 (x : N) : bool :=
  match x with Npos (xI _) | Npos xH => true | _ => false end.

Definition mod2_0 (x : N) : bool :=
  match x with Npos (xI _) | Npos xH => false | _ => true end.

Definition mul2 (x : N) : N :=
  match x with N0 => N0 | Npos p => Npos (xO p) end.

Definition capDiv (cnt k0 step_h : N) : N :=
  let half := N.div2 k0 in
  if N.leb (step_h * cnt) half then cnt
  else if N.ltb half step_h then 0%N
  else if N.eqb step_h 1 then half
  else (half / step_h)%N.

Fixpoint beqListSym (xs ys : list Sym) : bool :=
  match xs, ys with
  | [], [] => true
  | a :: xs', b :: ys' => if sym_eqb a b then beqListSym xs' ys' else false
  | _, _ => false
  end.

Definition Digits := list (N * N).

Fixpoint beqDigits (xs ys : Digits) : bool :=
  match xs, ys with
  | [], [] => true
  | (n1, k1) :: xs', (n2, k2) :: ys' =>
    if N.eqb n1 n2 then if N.eqb k1 k2 then beqDigits xs' ys' else false else false
  | _, _ => false
  end.

Fixpoint denD (v : Digits) (t : side) : side :=
  match v with
  | [] => t
  | (n, k) :: xs => (D_word (N.to_nat n))^^(N.to_nat k) *> denD xs t
  end.

Fixpoint denDRev (v : Digits) (t : side) : side :=
  match v with
  | [] => t
  | (n, k) :: xs => denDRev xs ((D_word (N.to_nat n))^^(N.to_nat k) *> t)
  end.

Definition pushD (n k : N) (ds : Digits) : Digits :=
  if N.eqb k 0 then ds
  else
    match ds with
    | (m, j) :: rest =>
      if N.eqb n m then (m, (k + j)%N) :: rest
      else (n, k) :: ds
    | [] => [(n, k)]
    end.

Fixpoint pushDRevAux (xs acc : Digits) : Digits :=
  match xs with
  | [] => acc
  | (n, k) :: xs' => pushDRevAux xs' (pushD n k acc)
  end.

Fixpoint digitsToList (ds : Digits) : list Sym :=
  match ds with
  | [] => []
  | (n, k) :: rest => (D_word (N.to_nat n))^^(N.to_nat k) ++ digitsToList rest
  end.

Definition digitsRevToList (ds : Digits) : list Sym :=
  digitsToList (pushDRevAux ds []).

Fixpoint popDList (xs : Digits) : option (N * Digits) :=
  match xs with
  | [] => None
  | (_, N0) :: rest => popDList rest
  | (n, Npos pk) :: rest => Some (n, pushD n (N.pred (Npos pk)) rest)
  end.

Inductive SymWord :=
| SW_raw (w : list Sym)
| SW_D (n : N)
| SW_S (n : N)
| SW_PL (n : N)
| SW_DEF (a k : N)
| SW_DF (ds : Digits)
| SW_DB (ds : Digits).

Definition sw_toList (w : SymWord) : list Sym :=
  match w with
  | SW_raw lw => lw
  | SW_D n => D_word (N.to_nat n)
  | SW_S n => S_word (N.to_nat n)
  | SW_PL n => PL_word (N.to_nat n)
  | SW_DEF a k => DefWord (N.to_nat a) (N.to_nat k)
  | SW_DF ds => digitsToList ds
  | SW_DB ds => digitsRevToList ds
  end.

Definition sw_isEmpty (w : SymWord) : bool :=
  match w with
  | SW_raw [] => true
  | _ => false
  end.

Definition sw_beq (w v : SymWord) : bool :=
  match w, v with
  | SW_raw lw, SW_raw lv => beqListSym lw lv
  | SW_D n, SW_D m => N.eqb n m
  | SW_S n, SW_S m => N.eqb n m
  | SW_PL n, SW_PL m => N.eqb n m
  | SW_DEF a1 k1, SW_DEF a2 k2 => if N.eqb a1 a2 then N.eqb k1 k2 else false
  | SW_DF d1, SW_DF d2 => beqDigits d1 d2
  | SW_DB d1, SW_DB d2 => beqDigits d1 d2
  | _, _ => false
  end.

Definition Runs := list (SymWord * N).

Fixpoint plug (xs : Runs) (t : side) : side :=
  match xs with
  | [] => t
  | (w, n) :: xs' => (sw_toList w)^^(N.to_nat n) *> plug xs' t
  end.

Fixpoint runs_denote (xs : Runs) : side :=
  match xs with
  | [] => 0inf
  | (w, n) :: xs' => (sw_toList w)^^(N.to_nat n) *> runs_denote xs'
  end.

Definition runs_push (w : SymWord) (n : N) (xs : Runs) : Runs :=
  if sw_isEmpty w then xs
  else if N.eqb n 0 then xs
  else
    match xs with
    | (v, m) :: ys =>
      if sw_beq w v then (w, (n + m)%N) :: ys
      else (w, n) :: xs
    | [] => [(w, n)]
    end.

Definition pushPL (n kp : N) (xs : Runs) : Runs :=
  if N.eqb kp 0 then xs
  else
    match xs with
    | (SW_PL m, j) :: ys =>
      if N.eqb n m then (SW_PL m, (kp + j)%N) :: ys
      else (SW_PL n, kp) :: xs
    | _ => (SW_PL n, kp) :: xs
    end.

Definition pushDEF1 (a k : N) (xs : Runs) : Runs :=
  match xs with
  | (SW_DEF a' k', j) :: ys =>
    if (if N.eqb a a' then N.eqb k k' else false) then (SW_DEF a' k', (1 + j)%N) :: ys
    else (SW_DEF a k, 1%N) :: xs
  | _ => (SW_DEF a k, 1%N) :: xs
  end.

Definition pushS1 (n : N) (xs : Runs) : Runs :=
  match xs with
  | (SW_S m, j) :: ys =>
    if N.eqb n m then (SW_S m, (1 + j)%N) :: ys
    else (SW_S n, 1%N) :: xs
  | _ => (SW_S n, 1%N) :: xs
  end.

Fixpoint put (xs ys : Runs) : Runs :=
  match xs with
  | [] => ys
  | (w, n) :: xs' => runs_push w n (put xs' ys)
  end.

Definition unpackDFHead (xs : Runs) : Runs :=
  match xs with
  | (SW_DF ds, N0) :: rest => rest
  | (SW_DF ds, Npos pk) :: rest =>
    let k' := N.pred (Npos pk) in
    let rest1 := if N.eqb k' 0 then rest else (SW_DF ds, k') :: rest in
    match ds with
    | [] => rest1
    | (n, kd) :: ds' =>
      let rest2 := match ds' with [] => rest1 | _ :: _ => (SW_DF ds', 1%N) :: rest1 end in
      runs_push (SW_D n) kd rest2
    end
  | _ => xs
  end.

Definition unpackDHead (xs : Runs) : Runs :=
  match xs with
  | (SW_DF ds, k) :: rest => unpackDFHead ((SW_DF ds, k) :: rest)
  | (SW_DB ds, N0) :: rest => rest
  | (SW_DB ds, Npos pk) :: rest =>
    let k' := N.pred (Npos pk) in
    let rest1 := if N.eqb k' 0 then rest else (SW_DB ds, k') :: rest in
    match pushDRevAux ds [] with
    | [] => rest1
    | (n, kd) :: ds' =>
      let rest2 := match ds' with [] => rest1 | _ :: _ => (SW_DF ds', 1%N) :: rest1 end in
      runs_push (SW_D n) kd rest2
    end
  | _ => xs
  end.

Fixpoint runs_pop (xs : Runs) : Sym * Runs :=
  match xs with
  | [] => (0, [])
  | (_, N0) :: xs' => runs_pop xs'
  | (SW_raw [], Npos _) :: xs' => runs_pop xs'
  | (SW_raw (b :: rest), Npos p) :: xs' =>
    let n := N.pred (Npos p) in
    (b, runs_push (SW_raw rest) 1 (runs_push (SW_raw (b :: rest)) n xs'))
  | (SW_D k, Npos p) :: xs' =>
    let n := N.pred (Npos p) in
    (1, runs_push (SW_raw [1; 1]) k (runs_push (SW_raw [0; 0]) 1 (runs_push (SW_D k) n xs')))
  | (SW_S k, Npos p) :: xs' =>
    let n := N.pred (Npos p) in
    (1, runs_push (SW_raw [0; 1]) (1 + k)%N (runs_push (SW_S k) n xs'))
  | (SW_PL k, Npos p) :: xs' =>
    let n := N.pred (Npos p) in
    (1, runs_push (SW_raw [0]) 1 (runs_push (SW_raw [1; 0]) (k + 3)%N
          (runs_push (SW_raw [1; 1]) k (runs_push (SW_S 0) 2 (runs_push (SW_PL k) n xs')))))
  | (SW_DEF N0 N0, Npos p) :: xs' =>
    let n := N.pred (Npos p) in
    (0, runs_push (SW_raw [1]) 1 (runs_push (SW_S 0) 1 (runs_push (SW_DEF 0 0) n xs')))
  | (SW_DEF N0 (Npos pk), Npos p) :: xs' =>
    let n := N.pred (Npos p) in
    let k := N.pred (Npos pk) in
    (1, runs_push (SW_raw [1]) k (runs_push (SW_raw [0; 1]) 1 (runs_push (SW_S 0) 1 (runs_push (SW_DEF 0 (Npos pk)) n xs'))))
  | (SW_DEF (Npos pa) k, Npos p) :: xs' =>
    let n := N.pred (Npos p) in
    let a := N.pred (Npos pa) in
    (1, runs_push (SW_raw [0]) 1 (runs_push (SW_raw [1; 0]) a (runs_push (SW_raw [1]) k
          (runs_push (SW_raw [0; 1]) 1 (runs_push (SW_S 0) 1 (runs_push (SW_DEF (Npos pa) k) n xs'))))))
  | (SW_DF ds, Npos p) :: xs' =>
    match popDList ds with
    | None => runs_pop xs'
    | Some (k, ds') =>
      let n := N.pred (Npos p) in
      let xs1 := if N.eqb n 0 then xs' else (SW_DF ds, n) :: xs' in
      let xs2 := match ds' with [] => xs1 | _ :: _ => (SW_DF ds', 1%N) :: xs1 end in
      (1, runs_push (SW_raw [1; 1]) k (runs_push (SW_raw [0; 0]) 1 xs2))
    end
  | (SW_DB ds, Npos p) :: xs' =>
    match popDList (pushDRevAux ds []) with
    | None => runs_pop xs'
    | Some (k, ds') =>
      let n := N.pred (Npos p) in
      let xs1 := if N.eqb n 0 then xs' else (SW_DB ds, n) :: xs' in
      let xs2 := match ds' with [] => xs1 | _ :: _ => (SW_DF ds', 1%N) :: xs1 end in
      (1, runs_push (SW_raw [1; 1]) k (runs_push (SW_raw [0; 0]) 1 xs2))
    end
  end.

Fixpoint runs_remove (w : list Sym) (xs : Runs) : option Runs :=
  match w with
  | [] => Some xs
  | b :: w' =>
    let '(c, ys) := runs_pop xs in
    if sym_eqb b c then runs_remove w' ys else None
  end.

Fixpoint all_zero_word (w : list Sym) : bool :=
  match w with
  | [] => true
  | b :: w' => if sym_eqb b 0 then all_zero_word w' else false
  end.

Definition sw_all_zero (w : SymWord) : bool :=
  match w with
  | SW_raw lw => all_zero_word lw
  | _ => false
  end.

Fixpoint runs_zeros (xs : Runs) : bool :=
  match xs with
  | [] => true
  | (w, _) :: xs' => if sw_all_zero w then runs_zeros xs' else false
  end.

Fixpoint runs_popStrict (xs : Runs) : option (Sym * Runs) :=
  match xs with
  | [] => None
  | (_, N0) :: xs' => runs_popStrict xs'
  | (SW_raw [], Npos _) :: xs' => runs_popStrict xs'
  | (SW_raw (b :: rest), Npos p) :: xs' =>
    let n := N.pred (Npos p) in
    Some (b, runs_push (SW_raw rest) 1 (runs_push (SW_raw (b :: rest)) n xs'))
  | (SW_D k, Npos p) :: xs' =>
    let n := N.pred (Npos p) in
    Some (1, runs_push (SW_raw [1; 1]) k (runs_push (SW_raw [0; 0]) 1 (runs_push (SW_D k) n xs')))
  | (SW_S k, Npos p) :: xs' =>
    let n := N.pred (Npos p) in
    Some (1, runs_push (SW_raw [0; 1]) (1 + k)%N (runs_push (SW_S k) n xs'))
  | (SW_PL k, Npos p) :: xs' =>
    let n := N.pred (Npos p) in
    Some (1, runs_push (SW_raw [0]) 1 (runs_push (SW_raw [1; 0]) (k + 3)%N
          (runs_push (SW_raw [1; 1]) k (runs_push (SW_S 0) 2 (runs_push (SW_PL k) n xs')))))
  | (SW_DEF N0 N0, Npos p) :: xs' =>
    let n := N.pred (Npos p) in
    Some (0, runs_push (SW_raw [1]) 1 (runs_push (SW_S 0) 1 (runs_push (SW_DEF 0 0) n xs')))
  | (SW_DEF N0 (Npos pk), Npos p) :: xs' =>
    let n := N.pred (Npos p) in
    let k := N.pred (Npos pk) in
    Some (1, runs_push (SW_raw [1]) k (runs_push (SW_raw [0; 1]) 1 (runs_push (SW_S 0) 1 (runs_push (SW_DEF 0 (Npos pk)) n xs'))))
  | (SW_DEF (Npos pa) k, Npos p) :: xs' =>
    let n := N.pred (Npos p) in
    let a := N.pred (Npos pa) in
    Some (1, runs_push (SW_raw [0]) 1 (runs_push (SW_raw [1; 0]) a (runs_push (SW_raw [1]) k
          (runs_push (SW_raw [0; 1]) 1 (runs_push (SW_S 0) 1 (runs_push (SW_DEF (Npos pa) k) n xs'))))))
  | (SW_DF ds, Npos p) :: xs' =>
    match popDList ds with
    | None => runs_popStrict xs'
    | Some (k, ds') =>
      let n := N.pred (Npos p) in
      let xs1 := if N.eqb n 0 then xs' else (SW_DF ds, n) :: xs' in
      let xs2 := match ds' with [] => xs1 | _ :: _ => (SW_DF ds', 1%N) :: xs1 end in
      Some (1, runs_push (SW_raw [1; 1]) k (runs_push (SW_raw [0; 0]) 1 xs2))
    end
  | (SW_DB ds, Npos p) :: xs' =>
    match popDList (pushDRevAux ds []) with
    | None => runs_popStrict xs'
    | Some (k, ds') =>
      let n := N.pred (Npos p) in
      let xs1 := if N.eqb n 0 then xs' else (SW_DB ds, n) :: xs' in
      let xs2 := match ds' with [] => xs1 | _ :: _ => (SW_DF ds', 1%N) :: xs1 end in
      Some (1, runs_push (SW_raw [1; 1]) k (runs_push (SW_raw [0; 0]) 1 xs2))
    end
  end.

Fixpoint runs_removeStrict (w : list Sym) (xs : Runs) : option Runs :=
  match w with
  | [] => Some xs
  | b :: w' =>
    match runs_popStrict xs with
    | Some (c, ys) => if sym_eqb b c then runs_removeStrict w' ys else None
    | None => None
    end
  end.

Fixpoint splitOnesAux (p : N) (w : list Sym) : N * list Sym :=
  match w with
  | [] => (p, [])
  | b :: rest =>
    if sym_eqb b 1 then splitOnesAux (p + 1)%N rest
    else (p, b :: rest)
  end.

Fixpoint takeOnesAux (acc : N) (xs : Runs) : N * Runs :=
  match xs with
  | [] => (acc, [])
  | (_, N0) :: xs' => takeOnesAux acc xs'
  | (SW_raw [], Npos _) :: xs' => takeOnesAux acc xs'
  | (SW_raw w, Npos pk) :: xs' =>
    let '(p, tail) := splitOnesAux 0 w in
    if N.eqb p 0 then (acc, xs)
    else
      match tail with
      | [] => takeOnesAux (acc + p * Npos pk)%N xs'
      | _ :: _ =>
        let k := N.pred (Npos pk) in
        ((acc + p)%N, runs_push (SW_raw tail) 1 (runs_push (SW_raw w) k xs'))
      end
  | (SW_D n, Npos pk) :: xs' =>
    let k := N.pred (Npos pk) in
    ((acc + (2 * n + 1))%N, runs_push (SW_raw [0; 0]) 1 (runs_push (SW_D n) k xs'))
  | (SW_S n, Npos pk) :: xs' =>
    let k := N.pred (Npos pk) in
    ((acc + 1)%N, runs_push (SW_raw [0; 1]) (1 + n)%N (runs_push (SW_S n) k xs'))
  | (SW_PL _, Npos _) :: _ => (acc, xs)
  | (SW_DEF _ _, Npos _) :: _ => (acc, xs)
  | (SW_DF ds, Npos pk) :: xs' =>
    match popDList ds with
    | None => takeOnesAux acc xs'
    | Some (n, ds') =>
      let k := N.pred (Npos pk) in
      let xs1 := if N.eqb k 0 then xs' else (SW_DF ds, k) :: xs' in
      let xs2 := match ds' with [] => xs1 | _ :: _ => (SW_DF ds', 1%N) :: xs1 end in
      ((acc + (2 * n + 1))%N, runs_push (SW_raw [0; 0]) 1 xs2)
    end
  | (SW_DB ds, Npos pk) :: xs' =>
    match popDList (pushDRevAux ds []) with
    | None => takeOnesAux acc xs'
    | Some (n, ds') =>
      let k := N.pred (Npos pk) in
      let xs1 := if N.eqb k 0 then xs' else (SW_DB ds, k) :: xs' in
      let xs2 := match ds' with [] => xs1 | _ :: _ => (SW_DF ds', 1%N) :: xs1 end in
      ((acc + (2 * n + 1))%N, runs_push (SW_raw [0; 0]) 1 xs2)
    end
  end.

Definition takeOnes (xs : Runs) : N * Runs := takeOnesAux 0 xs.

Definition take111 (xs : Runs) : N * Runs :=
  let '(c1, ys) := takeOnes xs in
  let q := (c1 / 3)%N in
  let rem := (c1 mod 3)%N in
  let ys' :=
    if N.eqb rem 2 then runs_push (SW_raw [1; 1]) 1 ys
    else if N.eqb rem 1 then runs_push (SW_raw [1]) 1 ys
    else ys in
  (q, ys').

Definition take11 (xs : Runs) : N * Runs :=
  let '(c1, ys) := takeOnes xs in
  let q := (N.div2 c1) in
  let ys' := if (mod2_1 c1) then runs_push (SW_raw [1]) 1 ys else ys in
  (q, ys').

Fixpoint take10Fuel (fuel : nat) (acc : N) (xs : Runs) : N * Runs :=
  match fuel with
  | O => (acc, xs)
  | S fuel' =>
    match xs with
    | (SW_raw w, k) :: rest =>
      if beqListSym w [1; 0] then take10Fuel fuel' (acc + k)%N rest
      else
        match runs_remove [1; 0] xs with
        | Some ys => take10Fuel fuel' (acc + 1)%N ys
        | None => (acc, xs)
        end
    | _ => (acc, xs)
    end
  end.

Definition take10 (xs : Runs) : N * Runs := take10Fuel 64 0 xs.

Definition peelZeroTen (xs : Runs) : option (N * Runs) :=
  match xs with
  | (SW_raw w1, k1) :: (SW_raw w2, k2) :: rest =>
    if beqListSym w1 [0] then
      if N.eqb k1 1 then
        if beqListSym w2 [1; 0] then Some (k2, runs_push (SW_raw [0]) 1 rest)
        else None
      else None
    else None
  | _ => None
  end.

Fixpoint take01Fuel (fuel : nat) (acc : N) (xs : Runs) : N * Runs :=
  match fuel with
  | O => (acc, xs)
  | S fuel' =>
    match xs with
    | (SW_raw w, k) :: rest =>
      if beqListSym w [0; 1] then take01Fuel fuel' (acc + k)%N rest
      else if beqListSym w [0; 1; 0; 1] then take01Fuel fuel' (acc + mul2 k)%N rest
      else
        match peelZeroTen xs with
        | Some (k2, ys) => take01Fuel fuel' (acc + k2)%N ys
        | None =>
          match runs_remove [0; 1] xs with
          | Some ys => take01Fuel fuel' (acc + 1)%N ys
          | None => (acc, xs)
          end
        end
    | _ => (acc, xs)
    end
  end.

Definition take01 (xs : Runs) : N * Runs := take01Fuel 64 0 xs.

Fixpoint take0101StrictFuel (fuel : nat) (acc : N) (xs : Runs) : N * Runs :=
  match fuel with
  | O => (acc, xs)
  | S fuel' =>
    match xs with
    | (SW_raw w, k) :: rest =>
      if beqListSym w [0; 1; 0; 1] then take0101StrictFuel fuel' (acc + k)%N rest
      else if (if beqListSym w [0; 1] then N.leb 2 k else false) then
        let q := (N.div2 k) in
        let rest' := if (mod2_1 k) then runs_push (SW_raw [0; 1]) 1 rest else rest in
        take0101StrictFuel fuel' (acc + q)%N rest'
      else
        match runs_removeStrict [0; 1; 0; 1] xs with
        | Some ys => take0101StrictFuel fuel' (acc + 1)%N ys
        | None => (acc, xs)
        end
    | _ => (acc, xs)
    end
  end.

Definition take0101Strict (xs : Runs) : N * Runs := take0101StrictFuel 64 0 xs.

Definition takeD (xs : Runs) : option (N * Runs) :=
  let xs0 := unpackDHead xs in
  match xs0 with
  | (SW_D n, Npos pk) :: rest => Some (n, runs_push (SW_D n) (N.pred (Npos pk)) rest)
  | (SW_raw (b :: _), Npos _) :: _ =>
    if sym_eqb b 1 then
      let '(c1, ys) := takeOnes xs0 in
      if (mod2_1 c1) then
        match runs_remove [0; 0] ys with
        | Some zs => Some ((N.div2 c1), zs)
        | None => None
        end
      else None
    else None
  | _ => None
  end.

Definition takeDStrict (xs : Runs) : option (N * Runs) :=
  match xs with
  | (SW_D n, Npos pk) :: rest => Some (n, runs_push (SW_D n) (N.pred (Npos pk)) rest)
  | (SW_raw (b :: _), Npos _) :: _ =>
    if sym_eqb b 1 then
      let '(c1, ys) := takeOnes xs in
      if (mod2_1 c1) then
        match runs_removeStrict [0; 0] ys with
        | Some zs => Some ((N.div2 c1), zs)
        | None => None
        end
      else None
    else None
  | _ => None
  end.

Definition takeS (xs : Runs) : option (N * Runs) :=
  match xs with
  | (SW_S n, Npos pk) :: rest => Some (n, runs_push (SW_S n) (N.pred (Npos pk)) rest)
  | (SW_raw _, _) :: _ =>
    match runs_remove [1; 0; 1] xs with
    | Some ys =>
      let '(k01, zs) := take01 ys in
      Some (k01, zs)
    | None => None
    end
  | _ => None
  end.

Record RTape := MkRTape {
  r_raw   : Runs;
  d_front : Digits;
  d_back  : Digits;
  r_tail  : Runs
}.

Definition rt_denote (rt : RTape) : side :=
  plug (r_raw rt) (denD (d_front rt) (denDRev (d_back rt) (runs_denote (r_tail rt)))).

Definition hasD (rt : RTape) : bool :=
  match d_front rt, d_back rt with
  | [], [] => false
  | _, _ => true
  end.

Definition flushDBack (db : Digits) (rt : Runs) : Runs :=
  match db with
  | [] => rt
  | [(n0, k0)] => runs_push (SW_D n0) k0 rt
  | [(n1, k1); (n0, k0)] => runs_push (SW_D n0) k0 (runs_push (SW_D n1) k1 rt)
  | _ => (SW_DB db, 1%N) :: rt
  end.

Definition flushDFront (df : Digits) (rt : Runs) : Runs :=
  match df with
  | [] => rt
  | [(n0, k0)] => runs_push (SW_D n0) k0 rt
  | [(n1, k1); (n2, k2)] => runs_push (SW_D n1) k1 (runs_push (SW_D n2) k2 rt)
  | (n1, k1) :: (n2, k2) :: rest =>
    runs_push (SW_D n1) k1 (runs_push (SW_D n2) k2 ((SW_DF rest, 1%N) :: rt))
  end.

Definition flushDToTail (df db : Digits) (rt : Runs) : Runs :=
  flushDFront df (flushDBack db rt).

Definition flushAllToTail (rt : RTape) : RTape :=
  MkRTape [] [] [] (put (r_raw rt) (flushDToTail (d_front rt) (d_back rt) (r_tail rt))).

Fixpoint absorbRawD (rr : Runs) (df : Digits) : Runs * Digits :=
  match rr with
  | (SW_D n, k) :: rest =>
    match absorbRawD rest df with
    | ([], df') => ([], pushD n k df')
    | (rr', df') => ((SW_D n, k) :: rr', df')
    end
  | _ => (rr, df)
  end.

Fixpoint leLen (n : nat) (ds : Digits) : bool :=
  match ds with
  | [] => true
  | _ :: xs =>
    match n with
    | O => false
    | S n' => leLen n' xs
    end
  end.

Fixpoint appendDigits (xs ys : Digits) : Digits :=
  match xs with
  | [] => ys
  | (n, k) :: xs' => pushD n k (appendDigits xs' ys)
  end.

Fixpoint absorbTailFast (df db : Digits) (rt : Runs) : Digits * Digits * Runs :=
  match rt with
  | (SW_D n, k) :: rest => absorbTailFast df (pushD n k db) rest
  | (SW_DF df2, k) :: rest =>
    if N.eqb k 1 then
      match df, db with
      | [], [] => absorbTailFast df2 [] rest
      | _, _ =>
        if andb (leLen 16 df) (leLen 16 db) then
          let df' := appendDigits df (appendDigits (pushDRevAux db []) df2) in
          absorbTailFast df' [] rest
        else (df, db, (SW_DF df2, 1%N) :: rest)
      end
    else (df, db, rt)
  | (SW_DB db2, k) :: rest =>
    if N.eqb k 1 then
      match db with
      | [] => absorbTailFast df db2 rest
      | _ :: _ =>
        if andb (leLen 16 df) (leLen 16 db) then
          let df' := appendDigits df (pushDRevAux db []) in
          absorbTailFast df' db2 rest
        else (df, db, (SW_DB db2, 1%N) :: rest)
      end
    else (df, db, rt)
  | _ => (df, db, rt)
  end.

Definition cleanTailZeros (rt : Runs) : Runs :=
  match rt with
  | (w, _) :: _ => if sw_all_zero w then if runs_zeros rt then [] else rt else rt
  | [] => []
  end.

Definition normRTape (rt : RTape) : RTape :=
  let '(rr1, df1) := absorbRawD (r_raw rt) (d_front rt) in
  let '(df2, db2, rt1) :=
    match rr1 with
    | [] => absorbTailFast df1 (d_back rt) (r_tail rt)
    | _ :: _ => (df1, d_back rt, r_tail rt)
    end in
  let rt2 := cleanTailZeros rt1 in
  match df2, db2, rr1 with
  | [], [], _ :: _ =>
    let rt3 := put rr1 rt2 in
    let '(df4, db4, rt4) := absorbTailFast [] [] rt3 in
    MkRTape [] df4 db4 (cleanTailZeros rt4)
  | _, _, _ => MkRTape rr1 df2 db2 rt2
  end.

Fixpoint splitHalfAux (fast slow acc : Digits) : Digits * Digits :=
  match fast, slow with
  | _ :: _ :: fast', x :: slow' => splitHalfAux fast' slow' (x :: acc)
  | _, _ => (rev_append acc [], rev_append slow [])
  end.

Definition popDFrontOneAux (df db : Digits) : option (N * Digits * Digits) :=
  match popDList df with
  | Some (n, df') => Some (n, df', db)
  | None =>
    match db with
    | [] => None
    | _ :: _ =>
      let '(keep, rev_slow) := splitHalfAux db db [] in
      match popDList rev_slow with
      | Some (n, df') => Some (n, df', keep)
      | None =>
        match popDList (rev_append keep []) with
        | Some (n, df') => Some (n, df', [])
        | None => None
        end
      end
    end
  end.

Definition popDBackOneAux (df db : Digits) : option (N * Digits * Digits) :=
  match popDList db with
  | Some (n, db') => Some (n, df, db')
  | None =>
    match df with
    | [] => None
    | _ :: _ =>
      let '(keep, rev_slow) := splitHalfAux df df [] in
      match popDList rev_slow with
      | Some (n, db') => Some (n, keep, db')
      | None =>
        match popDList (rev_append keep []) with
        | Some (n, db') => Some (n, [], db')
        | None => None
        end
      end
    end
  end.

Fixpoint sweepDFront (l : Runs) (df : Digits) : Runs :=
  match df with
  | [] => l
  | (n, k) :: xs => sweepDFront (runs_push (SW_S n) k l) xs
  end.

Definition sweepDBack (l : Runs) (db : Digits) : Runs :=
  sweepDFront l (rev_append db []).

Definition sweepRight (l : Runs) (df db : Digits) : Runs :=
  sweepDBack (sweepDFront l df) db.

Definition popBitRTapeNoNorm (rt : RTape) : Sym * RTape :=
  match runs_popStrict (r_raw rt) with
  | Some (b, rr') => (b, MkRTape rr' (d_front rt) (d_back rt) (r_tail rt))
  | None =>
    match popDFrontOneAux (d_front rt) (d_back rt) with
    | Some (n, df', db') =>
      (1, MkRTape (runs_push (SW_raw [1; 1]) n [(SW_raw [0; 0], 1%N)]) df' db' (r_tail rt))
    | None =>
      let '(b, rt') := runs_pop (r_tail rt) in
      (b, MkRTape [] [] [] rt')
    end
  end.

Definition popBitRTape (rt : RTape) : Sym * RTape :=
  popBitRTapeNoNorm (normRTape rt).

Fixpoint peekFirstBitRuns (xs : Runs) : option Sym :=
  match xs with
  | [] => None
  | (_, N0) :: xs' => peekFirstBitRuns xs'
  | (SW_raw [], Npos _) :: xs' => peekFirstBitRuns xs'
  | (SW_raw (b :: _), Npos _) :: _ => Some b
  | (SW_DEF N0 N0, Npos _) :: _ => Some 0
  | (SW_DF [], Npos _) :: xs' => peekFirstBitRuns xs'
  | (SW_DB [], Npos _) :: xs' => peekFirstBitRuns xs'
  | (_, Npos _) :: _ => Some 1
  end.

Fixpoint takeBitsRTapeAux (pat : list Sym) (rt : RTape) : option RTape :=
  match pat with
  | [] => Some rt
  | b :: rest =>
    let '(c, rt') := popBitRTapeNoNorm rt in
    if sym_eqb b c then takeBitsRTapeAux rest rt' else None
  end.

Definition takeBitsRTape (pat : list Sym) (rt : RTape) : option RTape :=
  match pat with
  | [] => Some rt
  | b :: _ =>
    match r_raw rt with
    | [] =>
      if hasD rt then
        if sym_eqb b 1 then takeBitsRTapeAux pat rt else None
      else
        match runs_remove pat (r_tail rt) with
        | Some rtail' => Some (MkRTape [] [] [] rtail')
        | None => None
        end
    | _ :: _ =>
      match peekFirstBitRuns (r_raw rt) with
      | Some c => if sym_eqb b c then takeBitsRTapeAux pat rt else None
      | None => takeBitsRTapeAux pat rt
      end
    end
  end.

Definition takeDRTape (rt0 : RTape) : option (N * RTape) :=
  let rt := normRTape rt0 in
  match r_raw rt with
  | _ :: _ =>
    match takeDStrict (r_raw rt) with
    | Some (n, rr') => Some (n, MkRTape rr' (d_front rt) (d_back rt) (r_tail rt))
    | None => None
    end
  | [] =>
    match popDFrontOneAux (d_front rt) (d_back rt) with
    | Some (n, df', db') => Some (n, MkRTape [] df' db' (r_tail rt))
    | None =>
      match takeD (r_tail rt) with
      | Some (n, rtail') => Some (n, MkRTape [] [] [] rtail')
      | None => None
      end
    end
  end.

Fixpoint peelRawD (fuel : nat) (xs : Runs) : Runs :=
  match fuel with
  | O => xs
  | S fuel' =>
    match xs with
    | (SW_raw _, _) :: _ =>
      match takeD xs with
      | Some (n, ys) => runs_push (SW_D n) 1 (peelRawD fuel' ys)
      | None => xs
      end
    | _ => xs
    end
  end.

Definition normImmTail (xs : Runs) : Runs :=
  match xs with
  | (SW_raw w, k) :: rest =>
    if (if beqListSym w [1; 0] then N.eqb k 1 else false) then
      match rest with
      | (SW_raw _, _) :: _ => runs_push (SW_raw [1; 0]) 1 (peelRawD 4 rest)
      | (SW_DF _, _) :: _ => runs_push (SW_raw [1; 0]) 1 (unpackDHead rest)
      | (SW_DB _, _) :: _ => runs_push (SW_raw [1; 0]) 1 (unpackDHead rest)
      | _ => xs
      end
    else xs
  | _ => xs
  end.

Inductive FMode :=
| MR | ML | MJ
| RAW (q : Q) (d : dir)
| VA | VB | VC.

Record FastState := MkFastState {
  fs_L    : Runs;
  fs_R    : RTape;
  fs_mode : FMode
}.

Definition fs_denote (s : FastState) : Q * tape :=
  match fs_mode s with
  | MR => CfgR (runs_denote (fs_L s)) (rt_denote (fs_R s))
  | ML => CfgL (runs_denote (fs_L s)) (rt_denote (fs_R s))
  | MJ => CfgJ (runs_denote (fs_L s)) (rt_denote (fs_R s))
  | RAW q R => (runs_denote (fs_L s)) {{q}}> (rt_denote (fs_R s))
  | RAW q L => (runs_denote (fs_L s)) <{{q}} (rt_denote (fs_R s))
  | _ => CfgR (runs_denote (fs_L s)) (rt_denote (fs_R s))
  end.

Definition rawStep (l : Runs) (rt : RTape) (q : Q) (d : dir) : option FastState :=
  let '(b, l', rt') :=
    match d with
    | L => let '(b, l') := runs_pop l in (b, l', rt)
    | R => let '(b, rt') := popBitRTape rt in (b, l, rt')
    end in
  match src_tm (q, b) with
  | Some (b', L, q') =>
    Some (MkFastState l' (MkRTape (runs_push (SW_raw [b']) 1 (r_raw rt')) (d_front rt') (d_back rt') (r_tail rt')) (RAW q' L))
  | Some (b', R, q') =>
    Some (MkFastState (runs_push (SW_raw [b']) 1 l') rt' (RAW q' R))
  | None => None
  end.


Definition rawStepO (l : Runs) (rt : RTape) (q : Q) (d : dir) : option FastState :=
  let '(b, l', rt') :=
    match d with
    | L => let '(b, l') := runs_pop l in (b, l', rt)
    | R => let '(b, rt') := popBitRTape rt in (b, l, rt')
    end in
  match o_tm (q, b) with
  | Some (b', L, q') =>
    Some (MkFastState l' (MkRTape (runs_push (SW_raw [b']) 1 (r_raw rt')) (d_front rt') (d_back rt') (r_tail rt')) (RAW q' L))
  | Some (b', R, q') =>
    Some (MkFastState (runs_push (SW_raw [b']) 1 l') rt' (RAW q' R))
  | None => None
  end.
Definition pushRaw (w : list Sym) (rt : RTape) : RTape :=
  MkRTape (runs_push (SW_raw w) 1 (r_raw rt)) (d_front rt) (d_back rt) (r_tail rt).
Definition devirt (l : Runs) (rt : RTape) (q : Q) (d : dir) : option FastState :=
  rawStepO l (pushRaw [1] rt) q d.
Definition toRawAndStep (l : Runs) (rt : RTape) (m : FMode) : option FastState :=
  match m with
  | MR => rawStepO l (pushRaw [1; 0; 1; 0; 0] rt) E R
  | ML => rawStepO l (pushRaw [1; 1] rt) B L
  | MJ => rawStepO l (pushRaw [1; 1; 0; 0] rt) C L
  | RAW q d => rawStepO l rt q d
  | _ => None
  end.

Definition stepRawA0Scan (l : Runs) (rt : RTape) : option FastState :=
  match takeBitsRTape [0; 1; 1; 1] rt with
  | Some rt1 =>
    match r_raw rt1 with
    | [] =>
      if negb (hasD rt1) then
        let '(k, rtail') := take11 (r_tail rt1) in
        Some (MkFastState (runs_push (SW_raw [1; 0]) (k + 1)%N l) (MkRTape [(SW_raw [0; 1], 1%N)] [] [] rtail') VA)
      else
        Some (MkFastState (runs_push (SW_raw [1; 0]) 1 l) (MkRTape [(SW_raw [0; 1], 1%N)] (d_front rt1) (d_back rt1) (r_tail rt1)) VA)
    | _ :: _ =>
      let '(k, rr') := take11 (r_raw rt1) in
      Some (MkFastState (runs_push (SW_raw [1; 0]) (k + 1)%N l) (MkRTape (runs_push (SW_raw [0; 1]) 1 rr') (d_front rt1) (d_back rt1) (r_tail rt1)) VA)
    end
  | None =>
    match takeBitsRTape [0; 1; 0; 1; 0; 1] rt with
    | Some rt1 =>
      match r_raw rt1 with
      | [] =>
        if negb (hasD rt1) then
          let '(k, rtail') := take0101Strict (r_tail rt1) in
          Some (MkFastState (runs_push (SW_raw [1; 1; 0; 1]) (k + 1)%N l) (MkRTape [(SW_raw [0; 1], 1%N)] [] [] rtail') VA)
        else
          Some (MkFastState (runs_push (SW_raw [1; 1; 0; 1]) 1 l) (MkRTape [(SW_raw [0; 1], 1%N)] (d_front rt1) (d_back rt1) (r_tail rt1)) VA)
      | _ :: _ =>
        let '(k, rr') := take0101Strict (r_raw rt1) in
        Some (MkFastState (runs_push (SW_raw [1; 1; 0; 1]) (k + 1)%N l) (MkRTape (runs_push (SW_raw [0; 1]) 1 rr') (d_front rt1) (d_back rt1) (r_tail rt1)) VA)
      end
    | None => devirt l rt E R
    end
  end.

Definition stepRawV (l : Runs) (rt : RTape) (q : Q) (d : dir) : option FastState :=
  match q, d with
  | A, R =>
    match takeBitsRTape [0; 1; 0; 0] rt with
    | Some rt' => Some (MkFastState l rt' MR)
    | None =>
      match r_raw rt with
      | (SW_raw w, k) :: rr' =>
        if beqListSym w [1] then
          Some (MkFastState (runs_push (SW_raw [1]) k l) (MkRTape rr' (d_front rt) (d_back rt) (r_tail rt)) VA)
        else stepRawA0Scan l rt
      | [] =>
        if negb (hasD rt) then
          match r_tail rt with
          | (SW_raw w, k) :: rtail' =>
            if beqListSym w [1] then
              Some (MkFastState (runs_push (SW_raw [1]) k l) (MkRTape [] [] [] rtail') VA)
            else stepRawA0Scan l rt
          | _ => stepRawA0Scan l rt
          end
        else stepRawA0Scan l rt
      | _ => stepRawA0Scan l rt
      end
    end
  | B, L =>
    match takeBitsRTape [1] rt with
    | Some rt' => Some (MkFastState l rt' ML)
    | None =>
      let '(k, l') := take01 l in
      if N.eqb k 0 then devirt l rt B L
      else Some (MkFastState l' (MkRTape (runs_push (SW_raw [1; 1]) k (r_raw rt)) (d_front rt) (d_back rt) (r_tail rt)) VB)
    end
  | C, L =>
    match takeBitsRTape [1; 0; 0] rt with
    | Some rt' => Some (MkFastState l rt' MJ)
    | None =>
      let '(k, l') := take10 l in
      if N.eqb k 0 then devirt l rt C L
      else Some (MkFastState l' (MkRTape (runs_push (SW_raw [1; 1]) k (r_raw rt)) (d_front rt) (d_back rt) (r_tail rt)) VC)
    end
  | _, _ => None
  end.
Definition stepO (l : Runs) (rt : RTape) (q : Q) (d : dir) : option FastState :=
  match q, d with
  | E, R => match takeBitsRTape [1] rt with Some rt' => Some (MkFastState l rt' VA) | None => rawStepO l rt q d end
  | B, L => match takeBitsRTape [1] rt with Some rt' => Some (MkFastState l rt' VB) | None => rawStepO l rt q d end
  | C, L => match takeBitsRTape [1] rt with Some rt' => Some (MkFastState l rt' VC) | None => rawStepO l rt q d end
  | _, _ => rawStepO l rt q d
  end.


Definition doCallsDSlow (df db : Digits) (rtail : Runs) (h : N) (allowDefect : bool)
    : option (N * Digits * Digits * Runs) :=
  let rtail1 := normImmTail (cleanTailZeros rtail) in
  match rtail1 with
  | [] => Some (h, df, pushD 0 (mul2 h) db, [])
  | (SW_raw w1, k1) :: (SW_D dn, kd) :: rest =>
    if (if beqListSym w1 [1; 0] then N.eqb k1 1 else false) then
      if N.eqb dn 0 then
        if N.leb 2 kd then
          match popDBackOneAux df db with
          | Some (j, df1, db1) =>
            let avail := (N.div2 kd) in
            let hd := if N.leb h avail then h else avail in
            let rem := (kd - mul2 hd)%N in
            Some (hd, df1, pushD 2 1 (pushD 3 (hd - 1)%N (pushD (j + 1)%N 1 db1)),
                  runs_push (SW_raw [1; 0]) 1 (runs_push (SW_D 0) rem rest))
          | None => None
          end
        else if (if allowDefect then N.eqb kd 1 else false) then
          match takeD rest with
          | Some (m, rest') =>
            match popDBackOneAux df db with
            | Some (j, df1, db1) =>
              Some (1%N, df1, pushD (m + 2)%N 1 (pushD (j + 1)%N 1 db1),
                    runs_push (SW_raw [1; 0]) 1 rest')
            | None => None
            end
          | None => None
          end
        else None
      else if N.eqb dn 1 then
        if (if allowDefect then N.ltb 0 kd else false) then
          let afterD1 := runs_push (SW_D 1) (kd - 1)%N rest in
          match takeD afterD1 with
          | Some (m, rest') =>
            Some (1%N, df, pushD (m + 1)%N 1 (pushD 0 2 db),
                  runs_push (SW_raw [1; 0]) 1 rest')
          | None => None
          end
        else None
      else None
    else None
  | _ => None
  end.

Definition doCallsD (df db : Digits) (rtail : Runs) (h : N) (allowDefect : bool)
    : option (N * Digits * Digits * Runs) :=
  if N.eqb h 0 then None
  else
    match rtail with
    | [] => Some (h, df, pushD 0 (mul2 h) db, [])
    | (SW_raw w1, k1) :: (SW_D dn, kd) :: rest =>
      if (if beqListSym w1 [1; 0] then if N.eqb k1 1 then if N.eqb dn 0 then N.leb 2 kd else false else false else false) then
        match popDBackOneAux df db with
        | Some (j, df1, db1) =>
          let avail := (N.div2 kd) in
          let hd := if N.leb h avail then h else avail in
          let rem := (kd - mul2 hd)%N in
          let rtail' :=
            if N.eqb rem 0 then runs_push (SW_raw [1; 0]) 1 (unpackDFHead rest)
            else (SW_raw [1; 0], 1%N) :: (SW_D 0, rem) :: rest in
          Some (hd, df1, pushD 2 1 (pushD 3 (hd - 1)%N (pushD (j + 1)%N 1 db1)), rtail')
        | None => None
        end
      else doCallsDSlow df db rtail h allowDefect
    | _ => doCallsDSlow df db rtail h allowDefect
    end.

Fixpoint doCallsDUpto (fuel : nat) (done : N) (df db : Digits) (rtail : Runs) (req : N)
    : N * Digits * Digits * Runs :=
  match fuel with
  | O => (done, df, db, rtail)
  | S fuel' =>
    if N.eqb req 0 then (done, df, db, rtail)
    else
      match doCallsD df db rtail req true with
      | Some (hd, df', db', rtail') =>
        let done' := (done + hd)%N in
        if N.eqb hd req then (done', df', db', rtail')
        else doCallsDUpto fuel' done' df' db' rtail' (req - hd)%N
      | None => (done, df, db, rtail)
      end
  end.

Definition stepMR_D (l : Runs) (df db : Digits) (rtail : Runs) : FastState :=
  let doOne (_ : unit) :=
    match doCallsD df db rtail 1 true with
    | Some (hd, df', db', rtail') =>
      if N.eqb hd 1 then MkFastState l (MkRTape [] df' db' rtail') ML
      else MkFastState (sweepRight l df db) (MkRTape [] [] [] rtail) MR
    | None => MkFastState (sweepRight l df db) (MkRTape [] [] [] rtail) MR
    end in
  match l with
  | (SW_raw _, _) :: _ =>
    let '(b1, l1) := take10 l in
    if N.eqb b1 0 then doOne tt
    else
      let '(c111, l2) := take111 l1 in
      if N.eqb c111 0 then doOne tt
      else
        let '(hd, df', db', rtail') := doCallsDUpto 16 0 df db rtail (c111 + 1)%N in
        if N.eqb hd 0 then MkFastState (sweepRight l df db) (MkRTape [] [] [] rtail) MR
        else
          let used := (hd - 1)%N in
          let rem := (c111 - used)%N in
          let l' := runs_push (SW_raw [1; 0]) b1 (runs_push (SW_raw [1; 1; 1]) rem l2) in
          MkFastState l' (MkRTape [] df' db' rtail') ML
  | _ => doOne tt
  end.

Definition trySweepMR_a0 (m : N) (l : Runs) : option Runs :=
  match l with
  | (SW_DEF la lk, Npos pcl) :: lrest =>
    if N.leb 3 lk then
      let cl := N.pred (Npos pcl) in
      let l0 := if N.eqb cl 0 then lrest else (SW_DEF la lk, cl) :: lrest in
      Some (pushS1 (m + 2)%N (pushDEF1 (la + 1)%N (lk - 3)%N l0))
    else None
  | (SW_PL pln, Npos pcl) :: lrest =>
    if N.leb 1 pln then
      let cl := N.pred (Npos pcl) in
      let l0 := if N.eqb cl 0 then lrest else (SW_PL pln, cl) :: lrest in
      Some (pushS1 (m + 2)%N (pushDEF1 (pln + 5)%N (2 * pln - 2)%N l0))
    else None
  | (SW_S sn, k1) :: (SW_DEF la lk, Npos pcl) :: lrest =>
    if (if N.eqb k1 1 then if N.leb 1 la then N.leb 3 lk else false else false) then
      let cl := N.pred (Npos pcl) in
      let l0 := if N.eqb cl 0 then lrest else (SW_DEF la lk, cl) :: lrest in
      Some (pushS1 (m + 2)%N (pushS1 (sn + 1)%N (pushDEF1 la (lk - 3)%N l0)))
    else None
  | (SW_S sn, k1) :: (SW_PL pln, Npos pcl) :: lrest =>
    if (if N.eqb k1 1 then N.leb 1 pln else false) then
      let cl := N.pred (Npos pcl) in
      let l0 := if N.eqb cl 0 then lrest else (SW_PL pln, cl) :: lrest in
      Some (pushS1 (m + 2)%N (pushS1 (sn + 1)%N (pushDEF1 (pln + 4)%N (2 * pln - 2)%N l0)))
    else None
  | _ => None
  end.

Fixpoint sweepMRDigits (ds : Digits) (prog hasPend : bool) (pendN : N) (l : Runs)
    : bool * Runs * Digits :=
  match ds with
  | [] => if hasPend then (prog, l, [(pendN, 1%N)]) else (prog, l, [])
  | (nd, N0) :: rest => sweepMRDigits rest prog hasPend pendN l
  | (nd, Npos pkd) :: rest =>
    let kd := Npos pkd in
    if negb hasPend then
      if N.leb 2 nd then
        if N.eqb kd 1 then sweepMRDigits rest prog true nd l
        else
          let kp := (N.div2 kd) in
          let n := (nd - 2)%N in
          sweepMRDigits rest true ((mod2_1 kd)) nd (pushPL n kp l)
      else (prog, l, (nd, kd) :: rest)
    else
      let l1 := pushDEF1 (nd + 2)%N (2 * (pendN - 2) + 1)%N l in
      let kd0 := N.pred kd in
      if N.eqb kd0 0 then sweepMRDigits rest true false 0%N l1
      else if N.leb 2 nd then
        if N.eqb kd0 1 then sweepMRDigits rest true true nd l1
        else
          let kp := (N.div2 kd0) in
          let n := (nd - 2)%N in
          sweepMRDigits rest true ((mod2_1 kd0)) nd (pushPL n kp l1)
      else (true, l1, (nd, kd0) :: rest)
  end.

Definition pend_den (hasPend : bool) (pendN : N) (t : side) : side :=
  if hasPend then D_word (N.to_nat pendN) *> t else t.

Definition sweepMRTailStepOne (prog : bool) (l rt : Runs) : bool * bool * Runs * Runs :=
  let rt0 := unpackDHead rt in
  match rt0 with
  | (SW_D _, N0) :: rest => (true, prog, l, rest)
  | (SW_D nd, Npos pkd) :: rest =>
    let kd := Npos pkd in
    if N.leb 2 nd then
      if N.leb 2 kd then
        let kp := (N.div2 kd) in
        let n := (nd - 2)%N in
        let rest' := if (mod2_1 kd) then (SW_D nd, 1%N) :: rest else rest in
        (true, true, pushPL n kp l, rest')
      else
        let rest0 := unpackDHead rest in
        match rest0 with
        | (SW_D m, Npos pkm) :: rest2 =>
          let km := N.pred (Npos pkm) in
          let rest' := if N.eqb km 0 then rest2 else (SW_D m, km) :: rest2 in
          (true, true, pushDEF1 (m + 2)%N (2 * (nd - 2) + 1)%N l, rest')
        | _ => (false, prog, l, (SW_D nd, kd) :: rest0)
        end
    else if (if N.eqb nd 0 then N.leb kd 3 else false) then
      if N.leb 2 kd then
        match trySweepMR_a0 0 l with
        | Some l' =>
          let kd2 := (kd - 2)%N in
          let rest' := if N.eqb kd2 0 then rest else (SW_D 0, kd2) :: rest in
          (true, true, l', rest')
        | None => (false, prog, l, rt0)
        end
      else
        let rest0 := unpackDHead rest in
        match rest0 with
        | (SW_D m, Npos pkm) :: rest2 =>
          match trySweepMR_a0 m l with
          | Some l' =>
            let km := N.pred (Npos pkm) in
            let rest' := if N.eqb km 0 then rest2 else (SW_D m, km) :: rest2 in
            (true, true, l', rest')
          | None => (false, prog, l, (SW_D 0, kd) :: rest0)
          end
        | _ => (false, prog, l, (SW_D 0, kd) :: rest0)
        end
    else (false, prog, l, rt0)
  | _ => (false, prog, l, rt0)
  end.

Definition sweepMRTailOne (prog : bool) (l rt : Runs) : bool * bool * Runs * Runs :=
  match rt with
  | (SW_DF ds, k) :: rest =>
    if N.eqb k 1 then
      let '(prog', l', dsrem) := sweepMRDigits ds prog false 0%N l in
      match dsrem with
      | [] => (true, prog', l', rest)
      | (nd, kd) :: ds' =>
        let rt' :=
          match ds' with
          | [] => runs_push (SW_D nd) kd rest
          | _ :: _ => (SW_D nd, kd) :: (SW_DF ds', 1%N) :: rest
          end in
        (true, prog', l', rt')
      end
    else sweepMRTailStepOne prog l rt
  | _ => sweepMRTailStepOne prog l rt
  end.

Fixpoint sweepMRTailPow (k : nat) (prog : bool) (l rt : Runs) : bool * bool * Runs * Runs :=
  match k with
  | O => sweepMRTailOne prog l rt
  | S k' =>
    let '(c1, p1, l1, r1) := sweepMRTailPow k' prog l rt in
    if c1 then sweepMRTailPow k' p1 l1 r1 else (false, p1, l1, r1)
  end.

Definition stepMR_imm (l rt1 : Runs) : option FastState :=
  match takeD rt1 with
  | None =>
    let '(k0, rt2) := take10 rt1 in
    let k10 := (1 + k0)%N in
    if (if N.leb 2 k10 then (mod2_0 k10) else false) then
      match takeD rt2 with
      | Some (dn, rt3) =>
        if N.eqb k10 2 then
          if N.eqb dn 0 then Some (MkFastState (pushDEF1 0 2 l) (MkRTape [] [] [] rt3) MR)
          else Some (MkFastState (pushS1 (dn - 1)%N (runs_push (SW_S 0) 2 l)) (MkRTape [] [] [] rt3) MR)
        else
          let kp := (N.div2 k10) in
          let l' := runs_push (SW_raw [1; 0]) dn (runs_push (SW_raw [1; 1; 0; 1]) kp (runs_push (SW_S 0) 1 l)) in
          Some (MkFastState l' (MkRTape [] [] [] rt3) MR)
      | None => None
      end
    else None
  | Some (a, rt2) =>
    match takeD rt2 with
    | Some (m, rt3) =>
      if (if N.leb 2 a then N.eqb m a else false) then
        let rt3u := unpackDHead rt3 in
        let '(tot, rt4) :=
          match rt3u with
          | (SW_D a', kex) :: rt3' => if N.eqb a' a then ((2 + kex)%N, rt3') else (2%N, rt3u)
          | _ => (2%N, rt3u)
          end in
        let kp := (N.div2 tot) in
        let n := (a - 2)%N in
        let rt5 := if (mod2_1 tot) then runs_push (SW_D a) 1 rt4 else rt4 in
        Some (MkFastState (pushPL n kp l) (MkRTape [] [] [] (runs_push (SW_raw [1; 0]) 1 rt5)) MR)
      else if N.eqb a 0 then
        Some (MkFastState l (MkRTape [] [((m + 2)%N, 1%N)] [] (runs_push (SW_raw [1; 0]) 1 (unpackDFHead rt3))) MJ)
      else if N.eqb a 1 then
        Some (MkFastState l (MkRTape [] (pushD 0 2 [((m + 1)%N, 1%N)]) [] (runs_push (SW_raw [1; 0]) 1 (unpackDFHead rt3))) ML)
      else
        Some (MkFastState (pushDEF1 (m + 2)%N (2 * (a - 2) + 1)%N l)
                (MkRTape [] [] [] (runs_push (SW_raw [1; 0]) 1 (unpackDFHead rt3))) MR)
    | None =>
      match runs_remove [0; 0] rt2 with
      | Some rt3 =>
        if N.eqb a 0 then Some (MkFastState (pushDEF1 1 0 l) (MkRTape [] [] [] rt3) MR)
        else Some (MkFastState (pushDEF1 1 (2 * a)%N l) (MkRTape [] [] [] rt3) MR)
      | None =>
        let '(c1, rt3) := takeOnes rt2 in
        if (mod2_1 c1) then
          match runs_remove [0] rt3 with
          | Some rt4 =>
            let mv := (N.div2 c1) in
            if N.eqb a 0 then
              Some (MkFastState l (MkRTape [] [] [] (runs_push (SW_raw [1; 1; 1; 1]) 1 (runs_push (SW_D mv) 1 (runs_push (SW_raw [1]) 1 rt4)))) MJ)
            else if N.eqb a 1 then
              Some (MkFastState l (MkRTape [] [] [] (runs_push (SW_D 0) 2 (runs_push (SW_D (mv + 1)%N) 1 (runs_push (SW_raw [1]) 1 rt4)))) ML)
            else
              Some (MkFastState (pushDEF1 (mv + 2)%N (2 * (a - 2) + 1)%N l)
                      (MkRTape [] [] [] (runs_push (SW_raw [1]) 1 rt4)) MR)
          | None => None
          end
        else None
      end
    end
  end.

Definition stepMR_tailNoImm (l rt : Runs) : option FastState :=
  match runs_remove [0; 0; 0] rt with
  | Some rt1 => Some (MkFastState l (MkRTape [] [(0%N, 2%N)] [] rt1) ML)
  | None =>
    let '(c1, rt1) := takeOnes rt in
    if N.eqb c1 0 then None
    else if (mod2_0 c1) then
      match runs_remove [0; 0] rt1 with
      | Some rt2 =>
        let h := (N.div2 c1) in
        Some (MkFastState l (MkRTape [] [(h, 1%N)] [] (runs_push (SW_raw [1; 0]) 1 rt2)) ML)
      | None => None
      end
    else
      match runs_remove [0; 0] rt1 with
      | Some rt2 =>
        let n := (N.div2 c1) in
        Some (MkFastState (pushS1 n l) (MkRTape [] [] [] rt2) MR)
      | None => None
      end
  end.

Definition stepMR_tailRest (l rt : Runs) : option FastState :=
  match runs_remove [1; 0] rt with
  | Some rt1 =>
    match stepMR_imm l rt1 with
    | Some s' => Some s'
    | None => stepMR_tailNoImm l rt
    end
  | None => stepMR_tailNoImm l rt
  end.

Definition stepMR_tail (l rt : Runs) : option FastState :=
  match rt with
  | [] => Some (MkFastState l (MkRTape [] [(0%N, 2%N)] [] []) ML)
  | (SW_raw w, k) :: rest =>
    if (if beqListSym w [1; 0] then N.eqb k 1 else false) then
      let '(_, prog, l', rest') := sweepMRTailPow 12 false l rest in
      let rt' := runs_push (SW_raw [1; 0]) 1 rest' in
      if prog then Some (MkFastState l' (MkRTape [] [] [] rt') MR)
      else
        match stepMR_tailRest l' rt' with
        | Some s' => Some s'
        | None => toRawAndStep l' (MkRTape [] [] [] rt') MR
        end
    else
      match stepMR_tailRest l rt with
      | Some s' => Some s'
      | None => toRawAndStep l (MkRTape [] [] [] rt) MR
      end
  | _ =>
    match stepMR_tailRest l rt with
    | Some s' => Some s'
    | None => toRawAndStep l (MkRTape [] [] [] rt) MR
    end
  end.

Definition stepMR (l : Runs) (rt : RTape) : option FastState :=
  match r_raw rt with
  | [] =>
    if hasD rt then Some (stepMR_D l (d_front rt) (d_back rt) (r_tail rt))
    else stepMR_tail l (r_tail rt)
  | [(SW_raw w, k)] =>
    if (if beqListSym w [1] then N.eqb k 1 else false) then
      match popDFrontOneAux (d_front rt) (d_back rt) with
      | Some (n, df', db') =>
        let rtail' := runs_push (SW_raw [1; 0]) 1 (flushDToTail df' db' (r_tail rt)) in
        Some (MkFastState l (MkRTape [] [((n + 1)%N, 1%N)] [] rtail') ML)
      | None =>
        let rt1 := flushAllToTail rt in
        stepMR_tail l (r_tail rt1)
      end
    else
      let rt1 := flushAllToTail rt in
      stepMR_tail l (r_tail rt1)
  | _ =>
    let rt1 := flushAllToTail rt in
    stepMR_tail l (r_tail rt1)
  end.

Definition hasDLists (df db : Digits) : bool :=
  match df, db with
  | [], [] => false
  | _, _ => true
  end.

Definition availPLCount (cnt step_h : N) (df db : Digits) (rtail : Runs) : N :=
  match rtail with
  | [] => cnt
  | (SW_raw w, k1) :: (SW_D dn, k0) :: _ =>
    if (if beqListSym w [1; 0] then if N.eqb k1 1 then N.eqb dn 0 else false else false) then
      if hasDLists df db then capDiv cnt k0 step_h else 0%N
    else
      match normImmTail (cleanTailZeros rtail) with
      | [] => cnt
      | (SW_raw w', k1') :: (SW_D dn', k0') :: _ =>
        if (if beqListSym w' [1; 0] then if N.eqb k1' 1 then if N.eqb dn' 0 then hasDLists df db else false else false else false) then
          capDiv cnt k0' step_h
        else 0%N
      | _ => 0%N
      end
  | _ =>
    match normImmTail (cleanTailZeros rtail) with
    | [] => cnt
    | (SW_raw w', k1') :: (SW_D dn', k0') :: _ =>
      if (if beqListSym w' [1; 0] then if N.eqb k1' 1 then if N.eqb dn' 0 then hasDLists df db else false else false else false) then
        capDiv cnt k0' step_h
      else 0%N
    | _ => 0%N
    end
  end.

Definition unfoldPL1 (pl_n cnt : N) (lrest : Runs) : Runs :=
  runs_push (SW_raw [1; 0]) (pl_n + 4)%N
    (runs_push (SW_raw [1; 1]) pl_n
      (runs_push (SW_S 0) 2 (runs_push (SW_PL pl_n) cnt lrest))).

Definition unfoldDEF1 (a k cnt : N) (lrest : Runs) : Runs :=
  runs_push (SW_raw [1; 0]) a
    (runs_push (SW_raw [1]) k
      (runs_push (SW_raw [0; 1]) 1
        (runs_push (SW_S 0) 1 (runs_push (SW_DEF a k) cnt lrest)))).

Definition modeMLJ (isMJ : bool) (l r : side) : Q * tape :=
  if isMJ then CfgJ l r else CfgL l r.

Inductive DefSweepRes :=
| DSR_done (isMJ' : bool) (df' db' : Digits) (rtail' : Runs)
| DSR_toMR (l' : Runs) (df' db' : Digits) (rtail' : Runs)
| DSR_fail.

Definition handleDefInSweep (a k : N) (isMJ : bool) (df db : Digits) (rtail lBase : Runs)
    : DefSweepRes :=
  if N.eqb a 0 then
    if (if negb isMJ then N.eqb k 2 else false) then
      match popDFrontOneAux df db with
      | Some (dn, df', db') => DSR_toMR (pushDEF1 (dn + 1)%N 0 lBase) df' db' rtail
      | None => DSR_fail
      end
    else DSR_fail
  else if negb isMJ then
    let req := (k / 3)%N in
    let rem := (k mod 3)%N in
    if N.eqb req 0 then
      if N.eqb rem 0 then DSR_done true (pushD a 1 df) db rtail
      else if N.eqb rem 1 then DSR_done false (pushD 0 1 (pushD a 1 df)) db rtail
      else DSR_done false (pushD 0 2 (pushD (a - 1)%N 1 df)) db rtail
    else
      let '(hd, df', db', rtail') := doCallsDUpto 4 0 df db rtail req in
      if N.eqb hd req then
        if N.eqb rem 0 then DSR_done true (pushD a 1 df') db' rtail'
        else if N.eqb rem 1 then DSR_done false (pushD 0 1 (pushD a 1 df')) db' rtail'
        else DSR_done false (pushD 0 2 (pushD (a - 1)%N 1 df')) db' rtail'
      else
        DSR_toMR (pushDEF1 a (k - 3 * (hd + 1))%N lBase) df' db' rtail'
  else
    if N.eqb k 0 then DSR_fail
    else if N.eqb k 1 then DSR_done false (pushD 0 1 (pushD (a + 1)%N 1 df)) db rtail
    else if N.eqb k 2 then DSR_done false (pushD 0 2 (pushD a 1 df)) db rtail
    else
      let req := (k / 3)%N in
      let rem := (k mod 3)%N in
      let '(hd, df', db', rtail') := doCallsDUpto 4 0 df db rtail req in
      if N.eqb hd req then
        if N.eqb rem 0 then DSR_done true (pushD (a + 1)%N 1 df') db' rtail'
        else if N.eqb rem 1 then DSR_done false (pushD 0 1 (pushD (a + 1)%N 1 df')) db' rtail'
        else DSR_done false (pushD 0 2 (pushD a 1 df')) db' rtail'
      else
        DSR_toMR (pushDEF1 (a + 1)%N (k - 3 - 3 * hd)%N lBase) df' db' rtail'.

Inductive SweepLeftState :=
| SLS_cont (prog isMJ : bool) (l : Runs) (df db : Digits) (rtail : Runs)
| SLS_stop (prog : bool) (l : Runs) (df db : Digits) (rtail : Runs) (m : FMode).

Definition sls_denote (st : SweepLeftState) : Q * tape :=
  match st with
  | SLS_cont _ isMJ l df db rtail =>
    modeMLJ isMJ (runs_denote l) (denD df (denDRev db (runs_denote rtail)))
  | SLS_stop _ l df db rtail m =>
    fs_denote (MkFastState l (MkRTape [] df db rtail) m)
  end.

Definition sweepLeftOne (prog isMJ : bool) (l : Runs) (df db : Digits) (rtail : Runs)
    : SweepLeftState :=
  match l with
  | (_, N0) :: rest => SLS_cont prog isMJ rest df db rtail
  | (SW_S sn, Npos pk) :: rest =>
    let k1 := Npos pk in
    if negb isMJ then
      SLS_cont true false rest (pushD sn k1 df) db rtail
    else
      let k := N.pred k1 in
      SLS_cont true false rest (pushD sn k (pushD (sn + 1)%N 1 df)) db rtail
  | (SW_PL pl_n, Npos pcnt) :: lrest =>
    let cnt1 := Npos pcnt in
    let cnt := N.pred cnt1 in
    let tryDef (_ : unit) :=
      let lBase := if N.eqb cnt 0 then lrest else (SW_PL pl_n, cnt) :: lrest in
      match handleDefInSweep (pl_n + 4)%N (2 * pl_n + 1)%N isMJ df db rtail lBase with
      | DSR_done isMJ' df' db' rtail' =>
        SLS_cont true isMJ' lBase df' db' rtail'
      | DSR_toMR l' df' db' rtail' => SLS_stop true l' df' db' rtail' MR
      | DSR_fail => SLS_stop prog l df db rtail (if isMJ then MJ else ML)
      end in
    if (if N.leb 1 pl_n then N.eqb ((pl_n - 1) mod 3) 0 else false) then
      let n := ((pl_n - 1) / 3)%N in
      let step_h := (1 + n * 2)%N in
      let mc := availPLCount cnt1 step_h df db rtail in
      if (if N.eqb mc 0 then true else N.ltb cnt1 mc) then tryDef tt
      else
        let req := (step_h * mc)%N in
        match doCallsD df db rtail req false with
        | Some (hd, df', db', rtail') =>
          if N.eqb hd req then
            let rem := (cnt1 - mc)%N in
            let l' := if N.eqb rem 0 then lrest else (SW_PL pl_n, rem) :: lrest in
            let d6 := (6 + n * 3)%N in
            let df'' :=
              if negb isMJ then pushD d6 (mc - 1)%N (pushD (5 + n * 3)%N 1 df')
              else pushD d6 mc df' in
            SLS_cont true true l' df'' db' rtail'
          else tryDef tt
        | None => tryDef tt
        end
    else tryDef tt
  | (SW_DEF a k, Npos pcnt) :: lrest =>
    let cnt := N.pred (Npos pcnt) in
    let lBase := if N.eqb cnt 0 then lrest else (SW_DEF a k, cnt) :: lrest in
    match handleDefInSweep a k isMJ df db rtail lBase with
    | DSR_done isMJ' df' db' rtail' =>
      SLS_cont true isMJ' lBase df' db' rtail'
    | DSR_toMR l' df' db' rtail' => SLS_stop true l' df' db' rtail' MR
    | DSR_fail => SLS_stop prog l df db rtail (if isMJ then MJ else ML)
    end
  | _ => SLS_stop prog l df db rtail (if isMJ then MJ else ML)
  end.

Fixpoint sweepLeftPow (k : nat) (st : SweepLeftState) : SweepLeftState :=
  match st with
  | SLS_stop _ _ _ _ _ _ => st
  | SLS_cont prog isMJ l df db rtail =>
    match k with
    | O => sweepLeftOne prog isMJ l df db rtail
    | S k' => sweepLeftPow k' (sweepLeftPow k' st)
    end
  end.

Definition sweepLeftRun (k : nat) (prog isMJ : bool) (l : Runs) (df db : Digits) (rtail : Runs)
    : bool * Runs * Digits * Digits * Runs * FMode :=
  match sweepLeftPow k (SLS_cont prog isMJ l df db rtail) with
  | SLS_cont p m l' df' db' rt' => (p, l', df', db', rt', if m then MJ else ML)
  | SLS_stop p l' df' db' rt' m' => (p, l', df', db', rt', m')
  end.

Definition sweepLeftBlankDef1 (a k : N) (isMJ : bool) (df db : Digits)
    : bool * Digits * Digits :=
  let req := (k / 3)%N in
  let rem := (k mod 3)%N in
  let db' := pushD 0 (mul2 req) db in
  if negb isMJ then
    if N.eqb rem 0 then (true, pushD a 1 df, db')
    else if N.eqb rem 1 then (false, pushD 0 1 (pushD a 1 df), db')
    else (false, pushD 0 2 (pushD (a - 1)%N 1 df), db')
  else
    if N.eqb rem 0 then (true, pushD (a + 1)%N 1 df, db')
    else if N.eqb rem 1 then (false, pushD 0 1 (pushD (a + 1)%N 1 df), db')
    else (false, pushD 0 2 (pushD a 1 df), db').

Definition sweepLeftBlankDefLoop (p : positive) (a k : N) (isMJ : bool) (df db : Digits)
    : bool * Digits * Digits :=
  Pos.iter
    (fun '(m, f, b) => sweepLeftBlankDef1 a k m f b)
    (isMJ, df, db)
    p.

Fixpoint sweepLeftBlank (l : Runs) (prog isMJ : bool) (df db : Digits)
    : bool * Runs * Digits * Digits * bool :=
  match l with
  | [] => (prog, [], df, db, isMJ)
  | (_, N0) :: rest => sweepLeftBlank rest prog isMJ df db
  | (SW_S sn, Npos pc) :: rest =>
    let cnt1 := Npos pc in
    if negb isMJ then sweepLeftBlank rest true false (pushD sn cnt1 df) db
    else sweepLeftBlank rest true false (pushD sn (N.pred cnt1) (pushD (sn + 1)%N 1 df)) db
  | (SW_PL pl_n, Npos pc) :: rest =>
    let cnt1 := Npos pc in
    if (if N.leb 1 pl_n then N.eqb ((pl_n - 1) mod 3) 0 else false) then
      let n := ((pl_n - 1) / 3)%N in
      let step_h := (1 + n * 2)%N in
      let req := (step_h * cnt1)%N in
      let d6 := (6 + n * 3)%N in
      let df'' :=
        if negb isMJ then pushD d6 (N.pred cnt1) (pushD (5 + n * 3)%N 1 df)
        else pushD d6 cnt1 df in
      sweepLeftBlank rest true true df'' (pushD 0 (mul2 req) db)
    else
      let '(isMJ', df', db') := sweepLeftBlankDefLoop pc (pl_n + 4)%N (2 * pl_n + 1)%N isMJ df db in
      sweepLeftBlank rest true isMJ' df' db'
  | (SW_DEF a k, Npos pc) :: rest =>
    if N.leb 1 a then
      if N.leb 1 k then
        let '(isMJ', df', db') := sweepLeftBlankDefLoop pc a k isMJ df db in
        sweepLeftBlank rest true isMJ' df' db'
      else if negb isMJ then
        let '(isMJ', df', db') := sweepLeftBlankDef1 a k false df db in
        let c := N.pred (Npos pc) in
        if N.eqb c 0 then sweepLeftBlank rest true isMJ' df' db'
        else (true, (SW_DEF a k, c) :: rest, df', db', isMJ')
      else (prog, l, df, db, isMJ)
    else (prog, l, df, db, isMJ)
  | _ => (prog, l, df, db, isMJ)
  end.

Definition sweepLeftFinish (prog : bool) (l' : Runs) (df' db' : Digits) (rtail' : Runs) (m' : FMode)
    : option FastState :=
  if prog then Some (MkFastState l' (MkRTape [] df' db' rtail') m')
  else
    match l' with
    | (SW_PL pl_n, Npos pcnt) :: lrest =>
      Some (MkFastState (unfoldPL1 pl_n (N.pred (Npos pcnt)) lrest) (MkRTape [] df' db' rtail') m')
    | (SW_DEF a k, Npos pcnt) :: lrest =>
      Some (MkFastState (unfoldDEF1 a k (N.pred (Npos pcnt)) lrest) (MkRTape [] df' db' rtail') m')
    | _ => None
    end.

Definition sweepLeftSuperBody (fuel : nat) (isMJ : bool) (l : Runs) (rt : RTape) : option FastState :=
  let rt1 := match r_raw rt with [] => rt | _ :: _ => flushAllToTail rt end in
  match r_tail rt1 with
  | [] =>
    let '(prog1, l1, df1, db1, isMJ1) := sweepLeftBlank l false isMJ (d_front rt1) (d_back rt1) in
    match l1 with
    | (SW_S _, _) :: _ | (SW_PL _, _) :: _ | (SW_DEF _ _, _) :: _ =>
      let '(prog2, l', df', db', rtail', m') := sweepLeftRun fuel prog1 isMJ1 l1 df1 db1 [] in
      sweepLeftFinish prog2 l' df' db' rtail' m'
    | _ => sweepLeftFinish prog1 l1 df1 db1 [] (if isMJ1 then MJ else ML)
    end
  | _ :: _ =>
    let '(prog2, l', df', db', rtail', m') :=
      sweepLeftRun fuel false isMJ l (d_front rt1) (d_back rt1) (r_tail rt1) in
    sweepLeftFinish prog2 l' df' db' rtail' m'
  end.

Definition sweepLeftSuper (isMJ : bool) (l : Runs) (rt : RTape) : option FastState :=
  match l with
  | (SW_S _, _) :: _ | (SW_PL _, _) :: _ | (SW_DEF _ _, _) :: _ =>
    sweepLeftSuperBody 12 isMJ l rt
  | _ => None
  end.

Definition stepML_raw (l : Runs) (rt : RTape) : option FastState :=
  let '(b1, l1) := take10 l in
  if N.eqb b1 0 then None
  else
    let '(c111, l2) := take111 l1 in
    if negb (N.eqb c111 0) then
      match r_raw rt with
      | [] =>
        let '(hd, df', db', rtail') := doCallsDUpto 16 0 (d_front rt) (d_back rt) (r_tail rt) c111 in
        if negb (N.eqb hd 0) then
          let l' := runs_push (SW_raw [1; 0]) b1 (runs_push (SW_raw [1; 1; 1]) (c111 - hd)%N l2) in
          Some (MkFastState l' (MkRTape [] df' db' rtail') ML)
        else
          let l' := runs_push (SW_raw [1; 0]) b1 (runs_push (SW_raw [1; 1; 1]) (c111 - 1)%N l2) in
          Some (MkFastState l' rt MR)
      | _ :: _ =>
        let l' := runs_push (SW_raw [1; 0]) b1 (runs_push (SW_raw [1; 1; 1]) (c111 - 1)%N l2) in
        Some (MkFastState l' rt MR)
      end
    else
      match runs_remove [1; 1] l1 with
      | Some l2 =>
        if runs_zeros l2 then
          let l' := runs_push (SW_raw [1; 0]) 2 (runs_push (SW_raw [1; 1]) b1 []) in
          Some (MkFastState l' (MkRTape (runs_push (SW_raw [1]) 1 (r_raw rt)) (d_front rt) (d_back rt) (r_tail rt)) MR)
        else None
      | None =>
        match runs_remove [1] l1 with
        | Some l2 =>
          if runs_zeros l2 then
            match takeDRTape rt with
            | Some (dn, rt') =>
              let l' := runs_push (SW_raw [1; 0]) (dn + 2)%N (runs_push (SW_raw [1; 1]) (b1 - 1)%N []) in
              Some (MkFastState l' (MkRTape (runs_push (SW_raw [1; 0]) 1 (r_raw rt')) (d_front rt') (d_back rt') (r_tail rt')) MR)
            | None => None
            end
          else None
        | None => None
        end
      end.

Definition stepML_col (l : Runs) (rt : RTape) : option FastState :=
  match runs_remove [0; 0; 1; 1; 0; 1] l with
  | Some l' =>
    match takeDRTape rt with
    | Some (dn, rt') =>
      let rt1 := match r_raw rt' with [] => rt' | _ :: _ => flushAllToTail rt' end in
      Some (MkFastState l' (MkRTape [] (pushD (dn + 2)%N 1 (d_front rt1)) (d_back rt1) (r_tail rt1)) MJ)
    | None =>
      Some (MkFastState l' (MkRTape (runs_push (SW_raw [1; 1; 1; 1]) 1 (r_raw rt)) (d_front rt) (d_back rt) (r_tail rt)) MJ)
    end
  | None => toRawAndStep l rt ML
  end.

Definition stepML_afterZero1 (l : Runs) (rt : RTape) : option FastState :=
  match takeS l with
  | Some (sn, l') =>
    let rt1 := match r_raw rt with [] => rt | _ :: _ => flushAllToTail rt end in
    Some (MkFastState l' (MkRTape [] (pushD sn 1 (d_front rt1)) (d_back rt1) (r_tail rt1)) ML)
  | None =>
    match runs_remove [1; 1] l with
    | Some l' =>
      match takeDRTape rt with
      | Some (dn, rt') => Some (MkFastState (runs_push (SW_raw [1; 0]) (dn + 1)%N l') rt' MR)
      | None => stepML_col l rt
      end
    | None => stepML_col l rt
    end
  end.

Definition stepML_tailRest (l : Runs) (rt : RTape) : option FastState :=
  match runs_remove [1] l with
  | Some l1 =>
    if runs_zeros l1 then Some (MkFastState [] rt MJ)
    else stepML_afterZero1 l rt
  | None => stepML_afterZero1 l rt
  end.

Definition stepML_tail (l : Runs) (rt : RTape) : option FastState :=
  if runs_zeros l then
    match takeDRTape rt with
    | Some (a, rt1) =>
      match takeDRTape rt1 with
      | Some (b, rt2) =>
        let l' := runs_push (SW_raw [1; 0]) (b + 2)%N (runs_push (SW_raw [1; 1]) a []) in
        Some (MkFastState l' (MkRTape (runs_push (SW_raw [1; 0]) 1 (r_raw rt2)) (d_front rt2) (d_back rt2) (r_tail rt2)) MR)
      | None =>
        match takeBitsRTape [1; 0] rt1 with
        | Some rt2 =>
          let l' :=
            if N.eqb a 0 then [(SW_S 0, 1%N)]
            else runs_push (SW_raw [1; 0]) 2 (runs_push (SW_raw [1; 1]) a []) in
          Some (MkFastState l' (MkRTape (runs_push (SW_raw [1]) 1 (r_raw rt2)) (d_front rt2) (d_back rt2) (r_tail rt2)) MR)
        | None => stepML_tailRest l rt
        end
      end
    | None => stepML_tailRest l rt
    end
  else stepML_tailRest l rt.

Definition stepML (l : Runs) (rt : RTape) : option FastState :=
  match sweepLeftSuper false l rt with
  | Some s' => Some s'
  | None =>
    match l with
    | (SW_raw _, _) :: _ =>
      match stepML_raw l rt with
      | Some s' => Some s'
      | None => stepML_tail l rt
      end
    | _ => stepML_tail l rt
    end
  end.

Definition take10IfRaw (l : Runs) : N * Runs :=
  match l with
  | (SW_raw _, _) :: _ => take10 l
  | _ => (0%N, l)
  end.

Definition stepMJ_turn (l : Runs) (rt : RTape) : option FastState :=
  let '(b, l1) := take10IfRaw l in
  let '(c111, l2) := take111 l1 in
  if N.eqb c111 0 then toRawAndStep l rt MJ
  else
    let b1 := (b + 1)%N in
    match r_raw rt with
    | [] =>
      let '(hd, df', db', rtail') := doCallsDUpto 16 0 (d_front rt) (d_back rt) (r_tail rt) c111 in
      if negb (N.eqb hd 0) then
        let l' := runs_push (SW_raw [1; 0]) b1 (runs_push (SW_raw [1; 1; 1]) (c111 - hd)%N l2) in
        Some (MkFastState l' (MkRTape [] df' db' rtail') ML)
      else
        let l' := runs_push (SW_raw [1; 0]) b1 (runs_push (SW_raw [1; 1; 1]) (c111 - 1)%N l2) in
        Some (MkFastState l' rt MR)
    | _ :: _ =>
      let l' := runs_push (SW_raw [1; 0]) b1 (runs_push (SW_raw [1; 1; 1]) (c111 - 1)%N l2) in
      Some (MkFastState l' rt MR)
    end.

Definition stepMJ_afterZero (l : Runs) (rt : RTape) : option FastState :=
  match takeS l with
  | Some (sn, l') =>
    let rt1 := match r_raw rt with [] => rt | _ :: _ => flushAllToTail rt end in
    Some (MkFastState l' (MkRTape [] (pushD (sn + 1)%N 1 (d_front rt1)) (d_back rt1) (r_tail rt1)) ML)
  | None => stepMJ_turn l rt
  end.

Definition stepMJ (l : Runs) (rt : RTape) : option FastState :=
  match sweepLeftSuper true l rt with
  | Some s' => Some s'
  | None =>
    if runs_zeros l then
      match takeDRTape rt with
      | Some (n, rt1) =>
        let l' := runs_push (SW_raw [1; 0]) 2 (runs_push (SW_raw [1; 1]) (n + 1)%N []) in
        Some (MkFastState l' (MkRTape (runs_push (SW_raw [1]) 1 (r_raw rt1)) (d_front rt1) (d_back rt1) (r_tail rt1)) MR)
      | None => stepMJ_afterZero l rt
      end
    else stepMJ_afterZero l rt
  end.

Definition stepFast (s : FastState) : option FastState :=
  let rt := normRTape (fs_R s) in
  let l := fs_L s in
  match fs_mode s with
  | RAW q d => stepO l rt q d
  | VA => stepRawV l rt A R
  | VB => stepRawV l rt B L
  | VC => stepRawV l rt C L
  | MR => stepMR l rt
  | ML => stepML l rt
  | MJ => stepMJ l rt
  end.

Fixpoint run_pow (k : nat) (s : FastState) : option FastState :=
  match k with
  | O => stepFast s
  | S k' =>
    match run_pow k' s with
    | Some s1 => run_pow k' s1
    | None => None
    end
  end.

Definition initFastC : FastState := MkFastState [] (MkRTape [] [] [] []) (RAW C R).
Definition is_none {A} (o : option A) : bool := match o with None => true | Some _ => false end.

End MO3.
