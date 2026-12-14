open Wceng
let cap = 1 lsl 40
let rec n2i = function N0 -> 0 | Npos p -> let rec pf = function XH -> 1 | XO q -> let v = pf q in if v >= cap then cap else 2*v | XI q -> let v = pf q in if v >= cap then cap else 2*v+1 in pf p
let rec syms = function Nil -> [] | Cons (S0, r) -> 0 :: syms r | Cons (S1, r) -> 1 :: syms r
let swn = function
  | T4C.SW_raw w -> String.concat "" (List.map string_of_int (syms w)) | T4C.SW_D _ -> "D" | T4C.SW_S _ -> "S"
  | T4C.SW_PL _ -> "PL" | T4C.SW_DEF _ -> "DEF" | T4C.SW_DF _ -> "D" | T4C.SW_DB _ -> "D"
let cnt c = if c = 1 then "" else "+"
let rec runl = function Nil -> [] | Cons (Pair (w, c), r) -> let s = swn w in (if s = "D" then "D" else s ^ cnt (n2i c)) :: runl r
let rec digl = function Nil -> [] | Cons (_, r) -> "D" :: digl r
let rec dd = function "D" :: "D" :: r -> dd ("D" :: r) | a :: r -> a :: dd r | [] -> []
let mode s = match T4C.fs_mode s with T4C.MR -> "R" | T4C.ML -> "L" | T4C.MJ -> "J" | T4C.RAW _ -> "raw"
let init = function "A" -> T4C.initFastA | "B" -> T4C.initFastB | "C" -> T4C.initFastC | _ -> T4C.initFastD
let () =
  let st = Sys.argv.(1) and lim = int_of_string Sys.argv.(2) in
  let s = ref (init st) and i = ref 0 in
  let tl = Hashtbl.create 100 and tr = Hashtbl.create 100 in
  let add t k = match Hashtbl.find_opt t k with Some (c, f) -> Hashtbl.replace t k (c+1, f) | None -> Hashtbl.add t k (1, !i) in
  while !i < lim do
    (match T4C.stepFast !s with None -> i := lim | Some s' -> s := s'; incr i);
    let m = mode !s in
    if m <> "raw" then begin
      let rt = T4C.normRTape (T4C.fs_R !s) in
      let l = dd (runl (T4C.fs_L !s)) in
      let r = dd (runl (T4C.r_raw rt) @ digl (T4C.d_front rt) @ digl (T4C.d_back rt) @ runl (T4C.r_tail rt)) in
      add tl (m ^ " " ^ String.concat " " l); add tr (m ^ " " ^ String.concat " " r)
    end
  done;
  let pr t = Hashtbl.fold (fun k (c, f) acc -> (f, c, k) :: acc) t [] |> List.sort compare |> List.iter (fun (f, c, k) -> Printf.printf "%9d %9d  %s\n" f c k) in
  print_endline "== LEFT (outward)"; pr tl; print_endline "== RIGHT (outward)"; pr tr
