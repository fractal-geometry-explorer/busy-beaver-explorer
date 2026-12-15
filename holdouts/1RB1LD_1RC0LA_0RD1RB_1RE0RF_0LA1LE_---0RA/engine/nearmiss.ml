(* Raw-step contexts one cell from a halt (15 December 2026): o_tm halts only when C reads 0 with 1 then 0 next
   (nearest first). Prints, for every raw step where C reads 0 with a 1 next, the first runs of the left side.
   usage: ./nearmiss N *)
open Od2
open Od2.MO
let rec ol = function Nil -> [] | Cons (x,t) -> x :: ol t
let rec zp = function XH -> Z.one | XO p -> Z.shift_left (zp p) 1 | XI p -> Z.succ (Z.shift_left (zp p) 1)
let zn = function N0 -> Z.zero | Npos p -> zp p
let rec take k = function [] -> [] | x::t -> if k=0 then [] else x :: take (k-1) t
let sym = function S0 -> "0" | S1 -> "1"
let ab z = if Z.leq z (Z.of_int 3) then Z.to_string z else "N"
let sw = function SW_raw l -> String.concat "" (List.map sym (ol l)) | SW_D n -> "D"^ab (zn n) | SW_S n -> "S"^ab (zn n) | SW_PL n -> "P"^ab (zn n)
let runs k r = String.concat " " (List.map (fun (Pair (w,n)) -> let s = sw w in if zn n = Z.one then s else s^"^"^ab (zn n)) (take k (ol r)))
let () =
  let n = int_of_string Sys.argv.(1) in
  let s = ref initFastB in
  let c = Hashtbl.create 16 in
  let add k = Hashtbl.replace c k (1 + try Hashtbl.find c k with Not_found -> 0) in
  for _ = 1 to n do
    (match (!s).fs_mode with
     | RAW (C, L) -> (match runs_pop (!s).fs_L with Pair (S0, l1) -> (match runs_pop l1 with Pair (S1, _) -> add (runs 4 (!s).fs_L ^ "  ||  " ^ runs 2 (!s).fs_R.r_raw) | _ -> ()) | _ -> ())
     | _ -> ());
    (match stepFast !s with Some s' -> s := s' | None -> (print_endline "HALT"; exit 0))
  done;
  Hashtbl.iter (fun k v -> Printf.printf "%d\t%s\n" v k) c
