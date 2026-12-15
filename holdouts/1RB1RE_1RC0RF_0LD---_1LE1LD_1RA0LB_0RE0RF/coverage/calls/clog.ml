open Wcl
let cap = 1 lsl 40
let rec n2i = function N0 -> 0 | Npos p -> let rec pf = function XH -> 1 | XO q -> let v = pf q in if v >= cap then cap else 2*v | XI q -> let v = pf q in if v >= cap then cap else 2*v+1 in pf p
let rec syms = function Nil -> [] | Cons (S0, r) -> 0 :: syms r | Cons (S1, r) -> 1 :: syms r
let sm k = if k <= 3 then string_of_int k else "n"
let rec dl = function Nil -> [] | Cons (Pair (d, k), r) -> let k = n2i k in (List.init (min k 2) (fun _ -> n2i d)) @ (if k > 2 then [-1] else []) @ dl r
(* outward digit list *)
let digits df db = dl df @ List.rev (dl db)
let dstr d = if d < 0 then "D*" else "D" ^ sm d
let rec dfull = function Nil -> "" | Cons (Pair (d, k), r) -> let k = n2i k in "D" ^ string_of_int (n2i d) ^ (if k = 1 then "" else "^" ^ string_of_int k) ^ (match r with Nil -> "" | _ -> " " ^ dfull r)
let lastk k l = let n = List.length l in if n <= k then List.map dstr l else "…" :: List.map dstr (List.filteri (fun i _ -> i >= n-k) l)
let swn = function
  | T4C.SW_raw w -> String.concat "" (List.map string_of_int (syms w)) | T4C.SW_D d -> "D" ^ sm (n2i d) | T4C.SW_S d -> "S" ^ sm (n2i d)
  | T4C.SW_PL d -> "PL" ^ sm (n2i d) | T4C.SW_DEF (a,k) -> "DEF" ^ sm (n2i a) ^ "," ^ sm (n2i k) | T4C.SW_DF ds -> "[" ^ dfull ds ^ "]" | T4C.SW_DB ds -> "[rev " ^ dfull ds ^ "]"
let swnf = function T4C.SW_D d -> "D" ^ string_of_int (n2i d) | T4C.SW_S d -> "S" ^ string_of_int (n2i d) | T4C.SW_PL d -> "PL" ^ string_of_int (n2i d) | T4C.SW_DEF (a,k) -> "DEF" ^ string_of_int (n2i a) ^ "," ^ string_of_int (n2i k) | w -> swn w
let rec runl n = function Nil -> [] | _ when n = 0 -> ["…"] | Cons (Pair (w, c), r) -> let c = n2i c in (swn w ^ (if c = 1 then "" else "^" ^ sm c)) :: runl (n-1) r
let rec runf = function Nil -> [] | Cons (Pair (w, c), r) -> let c = n2i c in (swnf w ^ (if c = 1 then "" else "^" ^ string_of_int c)) :: runf r
let tbl = Hashtbl.create 1000
let add k = Hashtbl.replace tbl k (1 + try Hashtbl.find tbl k with Not_found -> 0)
let ncall = ref 0
let every = try int_of_string (Sys.getenv "EVERY") with _ -> max_int
let init = function "A" -> T4C.initFastA | "B" -> T4C.initFastB | "C" -> T4C.initFastC | _ -> T4C.initFastD
let () =
  T4C.call_hook := (fun df db rt h ad r ->
    let inp = String.concat " " (lastk 2 (digits df db)) ^ " | " ^ String.concat " " (runl 4 rt) in
    let out = match r with None -> "NONE" | Some (Pair (Pair (Pair (hd, df'), db'), rt')) ->
      "h" ^ sm (n2i hd) ^ " → " ^ String.concat " " (lastk 3 (digits df' db')) ^ " | " ^ String.concat " " (runl 4 rt') in
    incr ncall; if !ncall mod every = 0 then Printf.eprintf "#%d req=%d  [%s] [rev %s] | %s  =>  %s\n" !ncall (n2i h) (dfull df) (dfull db) (String.concat " " (runf rt)) (match r with None -> "NONE" | Some (Pair (Pair (Pair (hd, df'), db'), rt')) -> Printf.sprintf "h%d [%s] [rev %s] | %s" (n2i hd) (dfull df') (dfull db') (String.concat " " (runf rt')));
    add (Printf.sprintf "CALL req=%s def=%b  %s  ⇒  %s" (sm (n2i h)) (ad = True) inp out));
  T4C.sweep_hook := (fun df db -> add ("SWEEP " ^ String.concat " " (lastk 2 (digits df db))));
  let st = Sys.argv.(1) and lim = int_of_string Sys.argv.(2) in
  let s = ref (init st) and i = ref 0 in
  while !i < lim do
    (match T4C.stepFast !s with None -> i := lim | Some s' -> s := s'; incr i)
  done;
  Hashtbl.fold (fun k c acc -> (c, k) :: acc) tbl [] |> List.sort compare |> List.rev |> List.iter (fun (c, k) -> Printf.printf "%8d  %s\n" c k)
