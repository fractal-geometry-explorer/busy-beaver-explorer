(* 1RB0LE_1RC1RA_1LD0RE_1LA1LD_1LD0RF_0RA--- halts. *)
From BusyCoq Require Import Individual62 Longitudinal ES_v2 Helper.
Require Import List NArith ZifyNat Lia String.
Import ListNotations.
Open Scope list_scope.
Open Scope sym_scope.

Definition tm : TM := Eval compute in (TM_from_str "1RB0LE_1RC1RA_1LD0RE_1LA1LD_1LD0RF_0RA---").

Module MO.

Definition src_tm : TM := Eval compute in (TM_from_str "1RB1RA_1LC0RE_1LD1LB_1RA0LE_1RA0LF_0LB---").
Definition o_tm : TM := Eval compute in (TM_from_str "1LB1RD_1LC0RA_0LD1LB_1LE0LF_0RA1RE_---0LA").
Local Notation "c -->* c'" := (c -[ src_tm ]->* c') (at level 40).

Definition permState (q : Q) : Q :=
  match q with
  | A => D
  | B => A
  | C => B
  | D => C
  | E => E
  | F => F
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



































(* Section 2: Higher-Order CB1 Lemmas & Wrapper Rules                         *)
(* ========================================================================== *)















Definition call (r s : side) : Prop := forall l, CfgR l r -->* CfgL l s.

Inductive calls : nat -> side -> side -> Prop :=
| calls_O r : calls 0 r r
| calls_S n r s t : call r s -> calls n s t -> calls (S n) r t.



























(* ========================================================================== *)
(* Section 3: SymWord, Runs, Digits, RTape & Soundness                        *)
(* ========================================================================== *)


Fixpoint beqListSym (xs ys : list Sym) : bool :=
  match xs, ys with
  | [], [] => true
  | a :: xs', b :: ys' => if sym_eqb a b then beqListSym xs' ys' else false
  | _, _ => false
  end.


Inductive SymWord :=
| SW_raw (w : list Sym)
| SW_D (n : N)
| SW_S (n : N)
| SW_PL (n : N).

Definition sw_toList (w : SymWord) : list Sym :=
  match w with
  | SW_raw lw => lw
  | SW_D n => D_word (N.to_nat n)
  | SW_S n => S_word (N.to_nat n)
  | SW_PL n => PL_word (N.to_nat n)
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
  | _, _ => false
  end.


Definition Runs := list (SymWord * N).

Fixpoint runs_denote (xs : Runs) : side :=
  match xs with
  | [] => 0inf
  | (w, n) :: xs' => (sw_toList w)^^(N.to_nat n) *> runs_denote xs'
  end.

Fixpoint plug (xs : Runs) (t : side) : side :=
  match xs with
  | [] => t
  | (w, n) :: xs' => (sw_toList w)^^(N.to_nat n) *> plug xs' t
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



Fixpoint put (xs ys : Runs) : Runs :=
  match xs with
  | [] => ys
  | (w, n) :: xs' => runs_push w n (put xs' ys)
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
      | [] => takeOnesAux (acc + Npos pk * p)%N xs'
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
  let q := (c1 / 2)%N in
  let ys' := if N.eqb (c1 mod 2) 1 then runs_push (SW_raw [1]) 1 ys else ys in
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
      else if beqListSym w [0; 1; 0; 1] then take01Fuel fuel' (acc + k * 2)%N rest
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
        let q := (k / 2)%N in
        let rest' := if N.eqb (k mod 2) 1 then runs_push (SW_raw [0; 1]) 1 rest else rest in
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
  match xs with
  | (SW_D n, Npos pk) :: rest => Some (n, runs_push (SW_D n) (N.pred (Npos pk)) rest)
  | (SW_raw (b :: _), Npos _) :: _ =>
    if sym_eqb b 1 then
      let '(c1, ys) := takeOnes xs in
      if N.eqb (c1 mod 2) 1 then
        match runs_remove [0; 0] ys with
        | Some zs => Some ((c1 / 2)%N, zs)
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
      if N.eqb (c1 mod 2) 1 then
        match runs_removeStrict [0; 0] ys with
        | Some zs => Some ((c1 / 2)%N, zs)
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


Definition Digits := list (N * N).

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

Fixpoint flushDBack (db : Digits) (rt : Runs) : Runs :=
  match db with
  | [] => rt
  | (n, k) :: rest => flushDBack rest (runs_push (SW_D n) k rt)
  end.


Fixpoint flushDFront (df : Digits) (rt : Runs) : Runs :=
  match df with
  | [] => rt
  | (n, k) :: rest => runs_push (SW_D n) k (flushDFront rest rt)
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


Fixpoint absorbTailD (rt : Runs) (db : Digits) : Runs * Digits :=
  match rt with
  | (SW_D n, k) :: rest => absorbTailD rest (pushD n k db)
  | _ => (rt, db)
  end.


Definition cleanTailZeros (rt : Runs) : Runs :=
  match rt with
  | (w, _) :: _ => if sw_all_zero w then if runs_zeros rt then [] else rt else rt
  | [] => []
  end.


Definition normRTape (rt : RTape) : RTape :=
  let '(rr1, df1) := absorbRawD (r_raw rt) (d_front rt) in
  let '(rt1, db1) :=
    match rr1 with
    | [] => absorbTailD (r_tail rt) (d_back rt)
    | _ :: _ => (r_tail rt, d_back rt)
    end in
  let rt2 := cleanTailZeros rt1 in
  match df1, db1, rr1 with
  | [], [], _ :: _ =>
    let rt3 := put rr1 rt2 in
    let '(rt4, db4) := absorbTailD rt3 [] in
    MkRTape [] [] db4 (cleanTailZeros rt4)
  | _, _, _ => MkRTape rr1 df1 db1 rt2
  end.


Fixpoint popDList (xs : Digits) : option (N * Digits) :=
  match xs with
  | [] => None
  | (_, N0) :: rest => popDList rest
  | (n, Npos pk) :: rest => Some (n, pushD n (N.pred (Npos pk)) rest)
  end.





Definition popDFrontOneAux (df db : Digits) : option (N * Digits * Digits) :=
  match popDList df with
  | Some (n, df') => Some (n, df', db)
  | None =>
    match popDList (pushDRevAux db []) with
    | Some (n, df') => Some (n, df', [])
    | None => None
    end
  end.



Definition popDBackOneAux (df db : Digits) : option (N * Digits * Digits) :=
  match popDList db with
  | Some (n, db') => Some (n, df, db')
  | None =>
    match popDList (pushDRevAux df []) with
    | Some (n, db') => Some (n, [], db')
    | None => None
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


Fixpoint sweepLeft (l : Runs) (df : Digits) : Runs * Digits :=
  match l with
  | (SW_S n, k) :: rest => sweepLeft rest (pushD n k df)
  | _ => (l, df)
  end.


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
      runs_push (SW_raw [1; 0]) 1 (peelRawD 4 rest)
    else xs
  | _ => xs
  end.


Definition doCallsD (df db : Digits) (rtail : Runs) (h : N) (allowDefect : bool)
    : option (N * Digits * Digits * Runs) :=
  if N.eqb h 0 then None
  else
    let rtail1 := normImmTail (cleanTailZeros rtail) in
    match rtail1 with
    | [] => Some (h, df, pushD 0 (h * 2)%N db, [])
    | (SW_raw w1, k1) :: (SW_D dn, kd) :: rest =>
      if (if beqListSym w1 [1; 0] then N.eqb k1 1 else false) then
        if N.eqb dn 0 then
          if N.leb 2 kd then
            match popDBackOneAux df db with
            | Some (j, df1, db1) =>
              let avail := (kd / 2)%N in
              let hd := if N.leb h avail then h else avail in
              let rem := (kd - hd * 2)%N in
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


(* ========================================================================== *)
(* Section 4: FastState, stepFast, run_pow & Soundness                        *)
(* ========================================================================== *)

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

Definition stepO (l : Runs) (rt : RTape) (q : Q) (d : dir) : option FastState :=
  match q, d with
  | E, R => match takeBitsRTape [1] rt with Some rt' => Some (MkFastState l rt' VA) | None => rawStepO l rt q d end
  | B, L => match takeBitsRTape [1] rt with Some rt' => Some (MkFastState l rt' VB) | None => rawStepO l rt q d end
  | C, L => match takeBitsRTape [1] rt with Some rt' => Some (MkFastState l rt' VC) | None => rawStepO l rt q d end
  | _, _ => rawStepO l rt q d
  end.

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


Definition stepMR_D (l : Runs) (df db : Digits) (rtail : Runs) : FastState :=
  let doOne :=
    match doCallsD df db rtail 1 true with
    | Some (hd, df', db', rtail') =>
      if N.eqb hd 1 then MkFastState l (MkRTape [] df' db' rtail') ML
      else MkFastState (sweepRight l df db) (MkRTape [] [] [] rtail) MR
    | None => MkFastState (sweepRight l df db) (MkRTape [] [] [] rtail) MR
    end in
  match l with
  | (SW_raw _, _) :: _ =>
    let '(b1, l1) := take10 l in
    if N.eqb b1 0 then doOne
    else
      let '(c111, l2) := take111 l1 in
      if N.eqb c111 0 then doOne
      else
        match doCallsD df db rtail (c111 + 1)%N true with
        | Some (hd, df', db', rtail') =>
          let rem := (c111 - (hd - 1))%N in
          let l' := runs_push (SW_raw [1; 0]) b1 (runs_push (SW_raw [1; 1; 1]) rem l2) in
          MkFastState l' (MkRTape [] df' db' rtail') ML
        | None => MkFastState (sweepRight l df db) (MkRTape [] [] [] rtail) MR
        end
  | _ => doOne
  end.


Definition stepMR_imm (l rt1 : Runs) : option FastState :=
  match takeD rt1 with
  | None =>
    let '(k0, rt2) := take10 rt1 in
    let k10 := (1 + k0)%N in
    if (if N.leb 2 k10 then N.eqb (k10 mod 2) 0 else false) then
      match takeD rt2 with
      | Some (dn, rt3) =>
        let kp := (k10 / 2)%N in
        let l' := runs_push (SW_raw [1; 0]) dn (runs_push (SW_raw [1; 1; 0; 1]) kp (runs_push (SW_S 0) 1 l)) in
        Some (MkFastState l' (MkRTape [] [] [] rt3) MR)
      | None => None
      end
    else None
  | Some (a, rt2) =>
    match takeD rt2 with
    | Some (m, rt3) =>
      if (if N.leb 2 a then N.eqb m a else false) then
        let '(tot, rt4) :=
          match rt3 with
          | (SW_D a', kex) :: rt3' => if N.eqb a' a then ((2 + kex)%N, rt3') else (2%N, rt3)
          | _ => (2%N, rt3)
          end in
        let kp := (tot / 2)%N in
        let n := (a - 2)%N in
        let rt5 := if N.eqb (tot mod 2) 1 then runs_push (SW_D a) 1 rt4 else rt4 in
        Some (MkFastState (runs_push (SW_PL n) kp l) (MkRTape [] [] [] (runs_push (SW_raw [1; 0]) 1 rt5)) MR)
      else if N.eqb a 0 then
        Some (MkFastState l (MkRTape [] [((m + 2)%N, 1%N)] [] (runs_push (SW_raw [1; 0]) 1 rt3)) MJ)
      else if N.eqb a 1 then
        Some (MkFastState l (MkRTape [] (pushD 0 2 [((m + 1)%N, 1%N)]) [] (runs_push (SW_raw [1; 0]) 1 rt3)) ML)
      else
        let l' := runs_push (SW_raw [1; 0]) (m + 2)%N (runs_push (SW_raw [1; 1]) (a - 2)%N (runs_push (SW_S 0) 2 l)) in
        Some (MkFastState l' (MkRTape [] [] [] (runs_push (SW_raw [1; 0]) 1 rt3)) MR)
    | None =>
      match runs_remove [0; 0] rt2 with
      | Some rt3 =>
        if N.eqb a 0 then
          Some (MkFastState (runs_push (SW_raw [1; 0; 0; 1]) 1 (runs_push (SW_S 0) 1 l)) (MkRTape [] [] [] rt3) MR)
        else
          let l' := runs_push (SW_raw [1; 0]) 1 (runs_push (SW_raw [1; 1]) (a - 1)%N (runs_push (SW_raw [1]) 1 (runs_push (SW_S 0) 2 l))) in
          Some (MkFastState l' (MkRTape [] [] [] rt3) MR)
      | None =>
        let '(c1, rt3) := takeOnes rt2 in
        if N.eqb (c1 mod 2) 1 then
          match runs_remove [0] rt3 with
          | Some rt4 =>
            let mv := (c1 / 2)%N in
            if N.eqb a 0 then
              Some (MkFastState l (MkRTape [] [] [] (runs_push (SW_raw [1; 1; 1; 1]) 1 (runs_push (SW_D mv) 1 (runs_push (SW_raw [1]) 1 rt4)))) MJ)
            else if N.eqb a 1 then
              Some (MkFastState l (MkRTape [] [] [] (runs_push (SW_D 0) 2 (runs_push (SW_D (mv + 1)%N) 1 (runs_push (SW_raw [1]) 1 rt4)))) ML)
            else
              let l' := runs_push (SW_raw [1; 0]) (mv + 2)%N (runs_push (SW_raw [1; 1]) (a - 2)%N (runs_push (SW_S 0) 2 l)) in
              Some (MkFastState l' (MkRTape [] [] [] (runs_push (SW_raw [1]) 1 rt4)) MR)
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
    else if N.eqb (c1 mod 2) 0 then
      match runs_remove [0; 0] rt1 with
      | Some rt2 =>
        Some (MkFastState l (MkRTape [] [((c1 / 2)%N, 1%N)] [] (runs_push (SW_raw [1; 0]) 1 rt2)) ML)
      | None => None
      end
    else
      match runs_remove [0; 0] rt1 with
      | Some rt2 =>
        Some (MkFastState (runs_push (SW_S (c1 / 2)%N) 1 l) (MkRTape [] [] [] rt2) MR)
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
  | (SW_raw w1, k1) :: (SW_D nd, kd) :: rest =>
    if (if beqListSym w1 [1; 0] then if N.eqb k1 1 then if N.leb 2 nd then N.leb 2 kd else false else false else false) then
      let kp := (kd / 2)%N in
      let n := (nd - 2)%N in
      let rest' := if N.eqb (kd mod 2) 1 then runs_push (SW_D nd) 1 rest else rest in
      Some (MkFastState (runs_push (SW_PL n) kp l) (MkRTape [] [] [] (runs_push (SW_raw [1; 0]) 1 rest')) MR)
    else stepMR_tailRest l rt
  | _ => stepMR_tailRest l rt
  end.


Definition stepMR (l : Runs) (rt : RTape) : option FastState :=
  let flush_step rt0 :=
    let rt1 := flushAllToTail rt0 in
    match stepMR_tail l (r_tail rt1) with
    | Some s' => Some s'
    | None => toRawAndStep l rt1 MR
    end in
  match r_raw rt with
  | [] =>
    if hasD rt then Some (stepMR_D l (d_front rt) (d_back rt) (r_tail rt))
    else
      match stepMR_tail l (r_tail rt) with
      | Some s' => Some s'
      | None => toRawAndStep l rt MR
      end
  | [(SW_raw w, k)] =>
    if (if beqListSym w [1] then N.eqb k 1 else false) then
      match popDFrontOneAux (d_front rt) (d_back rt) with
      | Some (n, df', db') =>
        let rtail' := runs_push (SW_raw [1; 0]) 1 (flushDToTail df' db' (r_tail rt)) in
        Some (MkFastState l (MkRTape [] [((n + 1)%N, 1%N)] [] rtail') ML)
      | None => flush_step rt
      end
    else flush_step rt
  | _ => flush_step rt
  end.




Definition availPLCount (cnt step_h : N) (rt1 : RTape) : N :=
  match r_tail rt1 with
  | [] => cnt
  | _ =>
    match normImmTail (cleanTailZeros (r_tail rt1)) with
    | (SW_raw w, k1) :: (SW_D dn, k0) :: _ =>
      if (if beqListSym w [1; 0] then if N.eqb k1 1 then if N.eqb dn 0 then hasD rt1 else false else false else false) then
        let av := ((k0 / 2) / step_h)%N in
        if N.leb cnt av then cnt else av
      else 0%N
    | _ => 0%N
    end
  end.

Definition unfoldPL1 (pl_n cnt : N) (lrest : Runs) : Runs :=
  runs_push (SW_raw [1; 0]) (pl_n + 4)%N
    (runs_push (SW_raw [1; 1]) pl_n
      (runs_push (SW_S 0) 2 (runs_push (SW_PL pl_n) cnt lrest))).


Definition stepML_PL (pl_n cnt : N) (lrest : Runs) (rt : RTape) : FastState :=
  let fallback := MkFastState (unfoldPL1 pl_n cnt lrest) rt ML in
  if (if N.leb 1 pl_n then N.eqb ((pl_n - 1) mod 3) 0 else false) then
    let rt1 := match r_raw rt with [] => rt | _ :: _ => flushAllToTail rt end in
    let n := ((pl_n - 1) / 3)%N in
    let step_h := (1 + n * 2)%N in
    let cnt1 := (cnt + 1)%N in
    let mc := availPLCount cnt1 step_h rt1 in
    if (if N.eqb mc 0 then true else N.ltb cnt1 mc) then fallback
    else
      let req := (mc * step_h)%N in
      match doCallsD (d_front rt1) (d_back rt1) (r_tail rt1) req false with
      | Some (hd, df', db', rtail') =>
        if N.eqb hd req then
          let df'' := pushD (6 + n * 3)%N (mc - 1)%N (pushD (5 + n * 3)%N 1 df') in
          MkFastState (runs_push (SW_PL pl_n) (cnt1 - mc)%N lrest) (MkRTape [] df'' db' rtail') MJ
        else fallback
      | None => fallback
      end
  else fallback.


Definition stepMJ_PL (pl_n cnt : N) (lrest : Runs) (rt : RTape) : FastState :=
  let fallback := MkFastState (unfoldPL1 pl_n cnt lrest) rt MJ in
  if (if N.leb 1 pl_n then N.eqb ((pl_n - 1) mod 3) 0 else false) then
    let rt1 := match r_raw rt with [] => rt | _ :: _ => flushAllToTail rt end in
    let n := ((pl_n - 1) / 3)%N in
    let step_h := (1 + n * 2)%N in
    let cnt1 := (cnt + 1)%N in
    let mc := availPLCount cnt1 step_h rt1 in
    if (if N.eqb mc 0 then true else N.ltb cnt1 mc) then fallback
    else
      let req := (mc * step_h)%N in
      match doCallsD (d_front rt1) (d_back rt1) (r_tail rt1) req false with
      | Some (hd, df', db', rtail') =>
        if N.eqb hd req then
          let df'' := pushD (6 + n * 3)%N mc df' in
          MkFastState (runs_push (SW_PL pl_n) (cnt1 - mc)%N lrest) (MkRTape [] df'' db' rtail') MJ
        else fallback
      | None => fallback
      end
  else fallback.


Definition stepML_raw (l : Runs) (rt : RTape) : option FastState :=
  let '(b1, l1) := take10 l in
  if N.eqb b1 0 then None
  else
    let '(c111, l2) := take111 l1 in
    if negb (N.eqb c111 0) then
      match r_raw rt with
      | [] =>
        match doCallsD (d_front rt) (d_back rt) (r_tail rt) c111 true with
        | Some (hd, df', db', rtail') =>
          let l' := runs_push (SW_raw [1; 0]) b1 (runs_push (SW_raw [1; 1; 1]) (c111 - hd)%N l2) in
          Some (MkFastState l' (MkRTape [] df' db' rtail') ML)
        | None =>
          let l' := runs_push (SW_raw [1; 0]) b1 (runs_push (SW_raw [1; 1; 1]) (c111 - 1)%N l2) in
          Some (MkFastState l' rt MR)
        end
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


Definition stepML_tail (l : Runs) (rt : RTape) : option FastState :=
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


Definition stepML (l : Runs) (rt : RTape) : option FastState :=
  match l with
  | (SW_S _, _) :: _ =>
    let rt1 := match r_raw rt with [] => rt | _ :: _ => flushAllToTail rt end in
    let '(l', df') := sweepLeft l (d_front rt1) in
    Some (MkFastState l' (MkRTape [] df' (d_back rt1) (r_tail rt1)) ML)
  | (SW_PL pl_n, Npos pk) :: lrest =>
    Some (stepML_PL pl_n (N.pred (Npos pk)) lrest rt)
  | (SW_raw _, _) :: _ =>
    match stepML_raw l rt with
    | Some s' => Some s'
    | None => stepML_tail l rt
    end
  | _ => stepML_tail l rt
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
      match doCallsD (d_front rt) (d_back rt) (r_tail rt) c111 true with
      | Some (hd, df', db', rtail') =>
        let l' := runs_push (SW_raw [1; 0]) b1 (runs_push (SW_raw [1; 1; 1]) (c111 - hd)%N l2) in
        Some (MkFastState l' (MkRTape [] df' db' rtail') ML)
      | None =>
        let l' := runs_push (SW_raw [1; 0]) b1 (runs_push (SW_raw [1; 1; 1]) (c111 - 1)%N l2) in
        Some (MkFastState l' rt MR)
      end
    | _ :: _ =>
      let l' := runs_push (SW_raw [1; 0]) b1 (runs_push (SW_raw [1; 1; 1]) (c111 - 1)%N l2) in
      Some (MkFastState l' rt MR)
    end.


Definition stepMJ (l : Runs) (rt : RTape) : option FastState :=
  match takeS l with
  | Some (sn, l') =>
    let rt1 := match r_raw rt with [] => rt | _ :: _ => flushAllToTail rt end in
    Some (MkFastState l' (MkRTape [] (pushD (sn + 1)%N 1 (d_front rt1)) (d_back rt1) (r_tail rt1)) ML)
  | None =>
    match l with
    | (SW_PL pl_n, Npos pk) :: lrest => Some (stepMJ_PL pl_n (N.pred (Npos pk)) lrest rt)
    | _ => stepMJ_turn l rt
    end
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


Definition initFastB : FastState := MkFastState [] (MkRTape [] [] [] []) (RAW A R).
Definition is_none {A} (o : option A) : bool := match o with None => true | Some _ => false end.




End MO.

