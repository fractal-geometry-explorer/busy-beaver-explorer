open Wceng
let cap = 1 lsl 40
let rec n2i = function N0 -> 0 | Npos p -> let rec pf = function XH -> 1 | XO q -> let v = pf q in if v >= cap then cap else 2*v | XI q -> let v = pf q in if v >= cap then cap else 2*v+1 in pf p
let rec syms = function Nil -> [] | Cons (S0, r) -> 0 :: syms r | Cons (S1, r) -> 1 :: syms r
let ab k = if k < cap then string_of_int k else "big"
let swn = function
  | T4C.SW_raw w -> "[" ^ String.concat "" (List.map string_of_int (syms w)) ^ "]" | T4C.SW_D n -> "D" ^ ab (n2i n) | T4C.SW_S n -> "S" ^ ab (n2i n)
  | T4C.SW_PL n -> "PL" ^ ab (n2i n) | T4C.SW_DEF (a, k) -> "DEF(" ^ ab (n2i a) ^ "," ^ ab (n2i k) ^ ")"
  | T4C.SW_DF d -> "DF" | T4C.SW_DB _ -> "DB"
let rec len = function Nil -> 0 | Cons (_, r) -> 1 + len r
let rec runl k = function Nil -> [] | Cons (Pair (w, c), r) -> if k = 0 then ["...(" ^ string_of_int (len r + 1) ^ " more)"] else (swn w ^ "^" ^ ab (n2i c)) :: runl (k-1) r
let rec digl k = function Nil -> [] | Cons (Pair (n, c), r) -> if k = 0 then ["...(" ^ string_of_int (len r + 1) ^ " more)"] else ("D" ^ ab (n2i n) ^ "^" ^ ab (n2i c)) :: digl (k-1) r
let rec rv acc = function Nil -> acc | Cons (x, r) -> rv (Cons (x, acc)) r
let qs = function A->"A"|B->"B"|C->"C"|D->"D"|E->"E"|F->"F"
let mode s = match T4C.fs_mode s with T4C.MR -> "MR" | T4C.ML -> "ML" | T4C.MJ -> "MJ"
  | T4C.RAW (q, d) -> "RAW" ^ qs q ^ (if d = L then "L" else "R")
let init = function "A" -> T4C.initFastA | "B" -> T4C.initFastB | "C" -> T4C.initFastC | _ -> T4C.initFastD
let () =
  let st = Sys.argv.(1) and lim = int_of_string Sys.argv.(2) and maxl = int_of_string Sys.argv.(3) in
  let s = ref (init st) and i = ref 0 in
  let was = ref false in
  while !i < lim do
    (match T4C.stepFast !s with None -> i := lim | Some s' -> s := s'; incr i);
    let short = len (T4C.fs_L !s) <= maxl in
    if short then begin
      let rt = T4C.normRTape (T4C.fs_R !s) in
      Printf.printf "%d %s  L: %s  ||  R: %s | F: %s | B: %s | T: %s\n" !i (mode !s) (String.concat " " (List.rev (runl 12 (T4C.fs_L !s))))
        (String.concat " " (runl 6 (T4C.r_raw rt))) (String.concat " " (digl 6 (T4C.d_front rt))) (String.concat " " (digl 6 (rv Nil (T4C.d_back rt)))) (String.concat " " (runl 8 (T4C.r_tail rt)))
    end else if !was then print_endline "  ...";
    was := short
  done
