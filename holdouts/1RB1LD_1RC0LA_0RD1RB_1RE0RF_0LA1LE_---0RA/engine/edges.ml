(* edges N: print every top-end visit of the first N fast steps as
   "E step gap returned tokens" (returned = 1 if a level return happened since the last visit; tokens = the right tape
   from the top end, first 60 runs). Input for engine/zone_rules.py. *)
open Od2
open Od2.MO
let rec zp = function XH -> Z.one | XO p -> Z.shift_left (zp p) 1 | XI p -> Z.succ (Z.shift_left (zp p) 1)
let zn = function N0 -> Z.zero | Npos p -> zp p
let rec ol = function Nil -> [] | Cons (x,t) -> x :: ol t
let ns x = let z = zn x in if Z.numbits z > 40 then "B" ^ (if Z.testbit z 0 then "1" else "0") else Z.to_string z
let sym = function S0 -> "0" | S1 -> "1"
let sw = function SW_raw l -> String.concat "" (List.map sym (ol l)) | SW_D n -> "D"^ns n | SW_S n -> "S"^ns n | SW_PL n -> "P"^ns n
let rec take n l = if n = 0 then [] else match l with [] -> [] | x::t -> x :: take (n-1) t
let runs r = String.concat " " (List.map (fun (Pair (w,k)) -> let s = sw w in if zn k = Z.one then s else s^"^"^ns k) (take 60 (ol r)))
let () =
  let n = int_of_string Sys.argv.(1) in
  let s = ref initFastB in
  let lempty = ref true in
  let pl = ref false in let last = ref 0 in
  (try for i = 1 to n do
    (match (!s).fs_mode, ol (!s).fs_L with (ML|MJ), (Pair (SW_PL _,_)) :: _ -> pl := true | _ -> ());
    (match stepFast !s with Some s' -> s := s' | None -> (print_endline "STOP"; raise Exit));
    let le = (match ol !s.fs_L with [] -> true | _ -> false) in
    if le && not !lempty then (let r = normRTape (!s).fs_R in
      let f = flushAllToTail r in
      Printf.printf "E %d %d %d %s\n" i (i - !last) (if !pl then 1 else 0) (runs f.r_tail); pl := false; last := i);
    lempty := le
  done with Exit -> ())
