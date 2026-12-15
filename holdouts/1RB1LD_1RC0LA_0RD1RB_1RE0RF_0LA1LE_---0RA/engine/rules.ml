(* Tag every fast step of PR 82's engine (OD2.v) on this machine with the rule it applies (15 December 2026).
   usage: ./rules N [full]   MR_pairs = pairsR, MR_def0/1/2 = rule_defect0D/1D/2D, ML_PL/MJ_PL = returnsP_L/J,
   MJ_S = rule_leftJ, ML_S = rule_left, MR_D/ML_raw/MJ_turn = calls and loops; EDGE = head at the top end. *)
open Od2
open Od2.MO
let rec zp = function XH -> Z.one | XO p -> Z.shift_left (zp p) 1 | XI p -> Z.succ (Z.shift_left (zp p) 1)
let zn = function N0 -> Z.zero | Npos p -> zp p
let rec ol = function Nil -> [] | Cons (x,t) -> x :: ol t
let ns x = let z = zn x in if Z.numbits z > 60 then Printf.sprintf "~2^%d" (Z.numbits z) else Z.to_string z
let sym = function S0 -> "0" | S1 -> "1"
let sw = function SW_raw l -> String.concat "" (List.map sym (ol l)) | SW_D n -> "D"^ns n | SW_S n -> "S"^ns n | SW_PL n -> "P"^ns n
let runs r = String.concat " " (List.map (fun (Pair (w,k)) -> let s = sw w in if zn k = Z.one then s else s^"^"^ns k) (ol r))
let digs d = String.concat " " (List.map (fun (Pair (n,k)) -> "D"^ns n^(if zn k = Z.one then "" else "^"^ns k)) (ol d))
let st = function A->"A"|B->"B"|C->"C"|D->"D"|E->"E"|F->"F"
let mode = function MR->"MR"|ML->"ML"|MJ->"MJ"|RAW (q,d)->"RAW"^st q^(match d with L->"L"|R->"R")|VA->"VA"|VB->"VB"|VC->"VC"
let isr10 = function SW_raw (Cons (S1, Cons (S0, Nil))) -> true | _ -> false
let tagMR l rt =
  match ol rt.r_raw with
  | [] -> if hasD rt = True then "MR_D" else
     (match ol rt.r_tail with
      | Pair (w1,k1) :: Pair (SW_D nd, kd) :: _ when isr10 w1 && zn k1 = Z.one && Z.geq (zn nd) (Z.of_int 2) && Z.geq (zn kd) (Z.of_int 2) ->
        Printf.sprintf "MR_pairs D%s^%s" (ns nd) (ns kd)
      | _ -> (match runs_remove (Cons (S1, Cons (S0, Nil))) rt.r_tail with
          | Some rt1 -> (match takeD rt1 with
              | None -> "MR_paired"
              | Some (Pair (a, rt2)) -> (match takeD rt2 with
                 | Some (Pair (m, _)) ->
                    if Z.geq (zn a) (Z.of_int 2) && zn m = zn a then "MR_pairs2 D"^ns a
                    else if zn a = Z.zero then "MR_def0 D0 D"^ns m
                    else if zn a = Z.one then "MR_def1 D1 D"^ns m
                    else Printf.sprintf "MR_def2 D%s D%s" (ns a) (ns m)
                 | None -> "MR_defblank D"^ns a))
          | None -> "MR_noimm"))
  | [Pair (SW_raw (Cons (S1, Nil)), _)] -> "MR_one"
  | _ -> "MR_flush"
let tagML l = match ol l with
  | Pair (SW_S _, _) :: _ -> "ML_S"
  | Pair (SW_PL n, k) :: _ -> Printf.sprintf "ML_PL P%s^%s" (ns n) (ns k)
  | Pair (SW_raw _, _) :: _ -> "ML_raw"
  | _ -> "ML_tail"
let tagMJ l = match takeS l with
  | Some (Pair (n,_)) -> "MJ_S S"^ns n
  | None -> (match ol l with
     | Pair (SW_PL n, k) :: _ -> Printf.sprintf "MJ_PL P%s^%s" (ns n) (ns k)
     | _ -> "MJ_turn")
let () =
  let n = int_of_string Sys.argv.(1) in
  let full = Array.length Sys.argv > 2 in
  let s = ref initFastB in
  let lempty = ref true in
  (try for i = 1 to n do
    let s0 = !s in
    let rt = normRTape s0.fs_R in
    let tag = match s0.fs_mode with MR -> tagMR s0.fs_L rt | ML -> tagML s0.fs_L | MJ -> tagMJ s0.fs_L | _ -> "" in
    (match stepFast s0 with Some s' -> s := s' | None -> (print_endline "STOP"; raise Exit));
    let le = (match ol !s.fs_L with [] -> true | _ -> false) in
    if le && not !lempty then (let r = (!s).fs_R in Printf.printf "EDGE %d %s ## %s ## %s ## %s\n" i (runs r.r_raw) (digs r.d_front) (digs r.d_back) (runs r.r_tail));
    lempty := le;
    if tag <> "" then begin
      let r = (!s).fs_R in
      if full then Printf.printf "%d %s -> %s | %s || %s ## %s ## %s ## %s\n" i tag (mode !s.fs_mode) (runs !s.fs_L) (runs r.r_raw) (digs r.d_front) (digs r.d_back) (runs r.r_tail)
      else Printf.printf "%d %s -> %s\n" i tag (mode !s.fs_mode) end
  done with Exit -> ())
