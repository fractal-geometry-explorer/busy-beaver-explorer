(* Helpers for topsim.ml: conversions between the extracted engine (od2.ml) and plain token lists. *)
open Od2
open Od2.MO
let rec zp = function XH -> Z.one | XO p -> Z.shift_left (zp p) 1 | XI p -> Z.succ (Z.shift_left (zp p) 1)
let zn = function N0 -> Z.zero | Npos p -> zp p
let rec pz z = (* positive Z -> positive *)
  if Z.equal z Z.one then XH else let h = pz (Z.shift_right z 1) in if Z.testbit z 0 then XI h else XO h
let nz z = if Z.equal z Z.zero then N0 else Npos (pz z)
let rec ol = function Nil -> [] | Cons (x,t) -> x :: ol t
let rec lo = function [] -> Nil | x::t -> Cons (x, lo t)
let sym = function S0 -> "0" | S1 -> "1"
let st = function A->"A"|B->"B"|C->"C"|D->"D"|E->"E"|F->"F"
let mode_s = function MR->"MR"|ML->"ML"|MJ->"MJ"|RAW (q,d)->"RAW"^st q^(match d with L->"L"|R->"R")|VA->"VA"|VB->"VB"|VC->"VC"
let mode_of s = match s with "MR"->MR|"ML"->ML|"MJ"->MJ|"VA"->VA|"VB"->VB|"VC"->VC
  | _ -> let q = match s.[3] with 'A'->A|'B'->B|'C'->C|'D'->D|'E'->E|_->F in RAW (q, if s.[4]='L' then L else R)
(* concrete token: word kind and count *)
type w = Raw of string | Dw of Z.t | Sw of Z.t | Pw of Z.t
type tok = w * Z.t
let w_of = function SW_raw l -> Raw (String.concat "" (List.map sym (ol l))) | SW_D n -> Dw (zn n) | SW_S n -> Sw (zn n) | SW_PL n -> Pw (zn n)
let to_sw = function Raw s -> SW_raw (lo (List.init (String.length s) (fun i -> if s.[i]='1' then S1 else S0)))
  | Dw n -> SW_D (nz n) | Sw n -> SW_S (nz n) | Pw n -> SW_PL (nz n)
let toks_of_runs r = List.map (fun (Pair (w,k)) -> (w_of w, zn k)) (ol r)
let runs_of_toks t = lo (List.map (fun (w,k) -> Pair (to_sw w, nz k)) t)
let tok_s (w,k) = (match w with Raw s -> "w"^s | Dw n -> "D"^Z.to_string n | Sw n -> "S"^Z.to_string n | Pw n -> "P"^Z.to_string n) ^ (if Z.equal k Z.one then "" else "^"^Z.to_string k)
let tok_of_s s =
  let b, k = match String.index_opt s '^' with Some i -> String.sub s 0 i, Z.of_string (String.sub s (i+1) (String.length s - i - 1)) | None -> s, Z.one in
  let body = String.sub b 1 (String.length b - 1) in
  ((match b.[0] with 'w' -> Raw body | 'D' -> Dw (Z.of_string body) | 'S' -> Sw (Z.of_string body) | _ -> Pw (Z.of_string body)), k)
(* an edge state: L empty, R = tail only *)
let edge_toks s = toks_of_runs (flushAllToTail (normRTape s.fs_R)).r_tail
let mk_state mode toks = { fs_L = Nil; fs_R = { r_raw = Nil; d_front = Nil; d_back = Nil; r_tail = runs_of_toks toks }; fs_mode = mode }
let lempty s = match s.fs_L with Nil -> true | _ -> false
(* top near miss: RAW C L reading 0 then 1, with small L *)
type stepres = Edge of coq_FastState * int | Halt of int | Stuck of int | Cap
