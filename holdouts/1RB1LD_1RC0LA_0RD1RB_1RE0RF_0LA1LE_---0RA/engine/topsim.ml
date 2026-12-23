(* Top-end-only simulator for 1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA on busycoq PR 82's engine (OD2.v, extracted)
   (21 December 2026, brainstorm-30 item 17).

   A top-end state is an engine state with the head at the top end (left side empty). Its WINDOW is every word above
   the first level run D(3j)^k with k > C (mirrored frame: the top end is on the left); that run and everything below
   it is the STUB. The simulator keeps the window exactly and grafts it onto stubs cut from real engine states
   (words above K are shifted with the boundary level), then runs the engine to the next top-end visit. In the
   abstraction a word D(n) is written R+o (n = 3B+o, B the boundary level, o >= -8), its value n (n <= K) or Xr
   (n mod 3); counts above C are written n; raw words are written w<bits>.

   usage (after build.sh):
     ./topsim dump N FROM EVERY > st.txt        every EVERY-th top-end state after fast step FROM, of N fast steps
     ./topsim check st.txt C K                  graft each state's window onto 4 random stubs; does the next
                                                top-end window agree with the real one?
     ./topsim bfs st.txt NSTUB C K MAX [MINB]   breadth-first search of abstract windows, NSTUB random stubs per
                                                state (stubs with at least MINB boundary blocks); writes seen.txt
     ./topsim real N C K                        k-grams (k = 1..4) of the abstract windows of the real run; writes
                                                grams1.txt .. grams4.txt
     ./topsim closure st.txt k C K TRIALS w|u   sample windows from the k-gram language of grams<k>.txt (w: weighted by
                                                frequency, u: uniform), run one step on a real stub, and count outputs
                                                with a k-gram outside the language
     ./topsim rreal|sreal|treal N C K           learn grammars from the real run: relabelled k-grams (rgrams*.txt),
                                                pieces P/J/U/V (sgram.txt), zone-tagged k-grams (tgram.txt; env K=k,
                                                VU=1 for one symbol per level with its gap); rreal also writes the
                                                boundary count against the lowest window level count (bcount.txt)
     ./topsim gclosure|sclosure|tclosure st.txt ...   closure samples for those grammars; tclosure writes
                                                tgram_next.txt (grammar plus new pairs) for a widening fixpoint; env
                                                ALPHA=file freezes the word list, BC=bcount.txt draws boundary counts
                                                from the real run's support
     ./topsim cclosure st.txt C K TRIALS [SEED] real counts: the level skeleton (levels with their counts) and the
                                                stub come from a real state, only the words are drawn from tgram.txt
                                                (use VU=1 K=3; CLS=1 makes small top words one class)
     ./topsim chunt st.txt C K TARGET SEED0     the same sampler as a long hunt in batches with checkpoints (env CHAIN=n:
                                                n further top-end visits per sample); keeps every engine stop
   Every run also lists the top near misses (state C reading 0 with a 1 next, left side short) and any state where
   the engine has no next step. All results are observations about the engine, not proofs. *)
open Od2
open Od2.MO
open Topsim_common
let cC = ref 4 and kK = ref 8
(* window split: index of the first level run with count > C *)
let split toks =
  let rec go i = function
    | [] -> None
    | (Dw n, k) :: t -> if Z.gt n Z.zero && Z.equal (Z.rem n (Z.of_int 3)) Z.zero && Z.gt k (Z.of_int !cC) then Some (i, Z.to_int (Z.div n (Z.of_int 3))) else go (i+1) t
    | _ :: t -> go (i+1) t in
  go 0 toks
let rec take n l = if n = 0 then [] else match l with [] -> [] | x::t -> x :: take (n-1) t
let rec drop n l = if n = 0 then l else match l with [] -> [] | _::t -> drop (n-1) t
let cnt_s k = if Z.gt k (Z.of_int !cC) then "^n" else if Z.equal k Z.one then "" else "^" ^ Z.to_string k
let abs_tok b (w,k) = (match w with
  | Raw s -> "w" ^ s
  | Dw n | Sw n | Pw n -> let p = (match w with Dw _ -> "" | Sw _ -> "S" | _ -> "P") in
     let n = Z.to_int n in
     if n >= 3*b-8 then Printf.sprintf "%sR%+d" p (n-3*b) else if n <= !kK then p ^ string_of_int n else Printf.sprintf "%sX%d" p (n mod 3)) ^ cnt_s k
let abstract mode toks = match split toks with
  | None -> "NOBOUNDARY"
  | Some (i,b) -> mode_s mode ^ " | " ^ String.concat " " (List.map (abs_tok b) (take i toks))
(* window with its boundary index *)
let window toks = match split toks with None -> None | Some (i,b) -> Some (take i toks, b, drop i toks)
let reindex b b2 win = List.map (fun (w,k) ->
  (* words above K are read as top-relative: shift them with the boundary level, never below K+1, keeping the residue mod 3 *)
  let f n = let ni = Z.to_int n in if ni > !kK then (let v = ni - 3*b + 3*b2 in if v > !kK then Z.of_int v
    else Z.of_int (let w = ref (!kK + 1) in while (!w - ni) mod 3 <> 0 do incr w done; !w)) else n in
  ((match w with Dw n -> Dw (f n) | Sw n -> Sw (f n) | Pw n -> Pw (f n) | r -> r), k)) win
(* near misses at the top: RAW C L reading 0 with 1 next, L short *)
let nm = Hashtbl.create 16
let rec takes k = function [] -> [] | x::t -> if k=0 then [] else x :: takes (k-1) t
let nm_ctx s = String.concat " " (List.map (fun (w,k) -> let b = 1000000 in abs_tok b (w,k)) (takes 4 (toks_of_runs s.fs_L)))
type res = REdge of coq_FastState | RNone of string | RCap
let last_pl = ref false
let run1 ?(cap=2000000) s0 =
  let s = ref s0 and left = ref false and r = ref RCap in
  last_pl := false;
  (try for _ = 1 to cap do
    (match (!s).fs_mode with
     | RAW (C, L) -> (match runs_pop (!s).fs_L with Pair (S0, l1) -> (match runs_pop l1 with Pair (S1, _) ->
          if List.length (ol (!s).fs_L) < 30 then begin let k = nm_ctx !s in Hashtbl.replace nm k (1 + try Hashtbl.find nm k with Not_found -> 0) end | _ -> ()) | _ -> ())
     | _ -> ());
    (match (!s).fs_mode, ol (!s).fs_L with (ML|MJ), (Pair (SW_PL _,_)) :: _ -> last_pl := true | _ -> ());
    (match stepFast !s with
     | Some s' -> s := s'
     | None -> r := RNone (mode_s (!s).fs_mode ^ " L=" ^ nm_ctx !s); raise Exit);
    if lempty !s then (if !left then (r := REdge !s; raise Exit)) else left := true
  done with Exit -> ());
  !r
let read_states fn =
  let ic = open_in fn in let out = ref [] in
  (try while true do
    let line = input_line ic in
    match String.split_on_char ' ' line with
    | m :: ts -> out := (mode_of m, List.map tok_of_s (List.filter (fun x -> x <> "") ts)) :: !out
    | [] -> ()
  done with End_of_file -> ()); close_in ic; Array.of_list (List.rev !out)
let graft (mode, toks) (_, stoks) = match window toks, window stoks with
  | Some (win, b, _), Some (_, b2, stub) -> Some (mk_state mode (reindex b b2 win @ stub))
  | _ -> None

(* ---- k-gram (regular) closed-set screen ---- *)
let toks_abs mode toks = match split toks with
  | None -> None
  | Some (i,b) -> Some (("^" ^ mode_s mode) :: List.map (abs_tok b) (take i toks) @ ["$"])
let kgrams k l = let a = Array.of_list l in let n = Array.length a in
  List.init (Stdlib.max 0 (n-k+1)) (fun i -> String.concat " " (Array.to_list (Array.sub a i k)))
let concretize b2 (abs : string Stdlib.List.t) =
  (* abs without ^mode and $ ; returns tokens or None *)
  let cnt s = if s = "n" then Z.of_int (!cC + 1 + Random.int 20) else Z.of_string s in
  List.map (fun t ->
    let body, c = match String.index_opt t '^' with Some i -> String.sub t 0 i, cnt (String.sub t (i+1) (String.length t - i - 1)) | None -> t, Z.one in
    let mkv p = (* p = prefix-stripped value spec *)
      if p.[0] = 'R' then Z.of_int (3*b2 + int_of_string (String.sub p 1 (String.length p - 1)))
      else if p.[0] = 'X' then begin let r = int_of_string (String.sub p 1 1) in
        let lo = !kK + 1 and hi = 3*b2 - 9 in
        let v = ref (lo + Random.int (Stdlib.max 1 (hi - lo))) in while !v mod 3 <> r do incr v done; Z.of_int !v end
      else Z.of_string p in
    if body.[0] = 'w' then (Raw (String.sub body 1 (String.length body - 1)), c)
    else if body.[0] = 'S' then (Sw (mkv (String.sub body 1 (String.length body - 1))), c)
    else if body.[0] = 'P' then (Pw (mkv (String.sub body 1 (String.length body - 1))), c)
    else (Dw (mkv body), c)) abs

(* ---- grammar with level order: R words relabelled against the next level run below ---- *)
(* token "R<o>[^c]" (prefix "", S or P): o is the offset from 3B. A level run is an unprefixed R<o> with o > 0, o mod 3 = 0.
   Going right to left, base = level (relative to B) of the nearest level run to the right (0 = boundary).
   Level run -> "L<d>[^c]" (d = levels above base), other R word -> "<p>r<o - 3 base>[^c]". *)
let parse_r t =
  let body, c = match String.index_opt t '^' with Some i -> String.sub t 0 i, String.sub t i (String.length t - i) | None -> t, "" in
  let p, rest = if String.length body > 0 && (body.[0] = 'S' || body.[0] = 'P') then String.make 1 body.[0], String.sub body 1 (String.length body - 1) else "", body in
  if String.length rest > 1 && rest.[0] = 'R' then Some (p, int_of_string (String.sub rest 1 (String.length rest - 1)), c) else None
(* a single D(3j) counts as a level run only when its header D(3j-1) or D(3j-2) comes right after it
   (otherwise it is a top word passing a multiple of 3, e.g. the countdown word) *)
let relabel (l : string Stdlib.List.t) =
  let base = ref 0 and right = ref None in
  List.rev (List.map (fun t -> let pr = parse_r t in let rt = !right in right := pr; match pr with
    | Some ("", o, c) when o > 0 && o mod 3 = 0 && (c <> "" || (match rt with Some ("", o2, _) -> o2 = o-1 || o2 = o-2 | _ -> false)) ->
       let d = o/3 - !base in base := o/3; Printf.sprintf "L%d%s" d c
    | Some (p, o, c) -> Printf.sprintf "%sr%+d%s" p (o - 3 * !base) c
    | None -> t) (List.rev l))
let unrelabel (l : string Stdlib.List.t) =
  let base = ref 0 in
  List.rev (List.map (fun t ->
    let body, c = match String.index_opt t '^' with Some i -> String.sub t 0 i, String.sub t i (String.length t - i) | None -> t, "" in
    if body.[0] = 'L' then (base := !base + int_of_string (String.sub body 1 (String.length body - 1)); Printf.sprintf "R%+d%s" (3 * !base) c)
    else let p, rest = if body.[0] = 'S' || body.[0] = 'P' then String.make 1 body.[0], String.sub body 1 (String.length body - 1) else "", body in
      if rest.[0] = 'r' then Printf.sprintf "%sR%+d%s" p (int_of_string (String.sub rest 1 (String.length rest - 1)) + 3 * !base) c
      else t) (List.rev l))
let rabs mode toks = match toks_abs mode toks with
  | Some l -> let body = List.filter (fun x -> x <> "$") (List.tl l) in Some ((List.hd l :: relabel body) @ ["$"])
  | None -> None
let nlevels (l : string Stdlib.List.t) = List.length (List.filter (fun t -> t.[0] = 'L') l)

(* ---- structured grammar: MODE . P . J . U* . V*  (on relabelled abstract windows) ----
   P: maximal prefix of raw words; J: words up to the first r/L word; U: units "r-word + non-r/L words";
   V: units "L-word + following words up to the next L". *)
type pieces = { pm : string; pp : string; pj : string Stdlib.List.t; pu : string Stdlib.List.t; pv : string Stdlib.List.t }
let isr t = let t' = if t <> "" && (t.[0] = 'S' || t.[0] = 'P') then String.sub t 1 (String.length t - 1) else t in String.length t' > 1 && t'.[0] = 'r'
let isl t = String.length t > 1 && t.[0] = 'L'
let isw t = String.length t > 0 && t.[0] = 'w'
let pieces mode (body : string Stdlib.List.t) =
  let rec pre acc = function t :: r when isw t -> pre (t :: acc) r | r -> (List.rev acc, r) in
  let p, r = pre [] body in
  let rec jun acc = function t :: r when not (isr t || isl t) -> jun (t :: acc) r | r -> (List.rev acc, r) in
  let j, r = jun [] r in
  let units isstart stop l = (* group: start token followed by tokens until next start or stop *)
    let rec go cur acc = function
      | t :: r when isstart t -> go [t] (match cur with [] -> acc | c -> String.concat " " (List.rev c) :: acc) r
      | t :: r when stop t -> ((match cur with [] -> acc | c -> String.concat " " (List.rev c) :: acc) |> List.rev, t :: r)
      | t :: r -> go (t :: cur) acc r
      | [] -> ((match cur with [] -> acc | c -> String.concat " " (List.rev c) :: acc) |> List.rev, []) in
    go [] [] l in
  let u, r = units isr isl r in
  let v, _ = units isl (fun _ -> false) r in
  { pm = mode; pp = String.concat " " p; pj = j; pu = u; pv = v }

(* zone-tagged bigram grammar: h: words before the first r/L word, u: after an r word, v: after the first L word *)
let tagged (l : string Stdlib.List.t) =
  let z = ref "h" in
  List.map (fun t -> if isl t then z := "v" else if isr t && !z = "h" then z := "u"; !z ^ ":" ^ t) l
(* VU=1: each level with its gap (v zone, from one L word to the next) is one symbol, so the level counts sit next
   to each other in the k-grams *)
let vunits (l : string Stdlib.List.t) =
  if Sys.getenv_opt "VU" = None then l else begin
    let out = ref [] and cur = ref [] in
    let flush () = (match !cur with [] -> () | c -> out := ("v:" ^ String.concat "_" (List.rev_map (fun t -> String.sub t 2 (String.length t - 2)) c)) :: !out); cur := [] in
    List.iter (fun t -> if String.length t > 2 && t.[0] = 'v' then (if t.[2] = 'L' then flush (); cur := t :: !cur) else (flush (); out := t :: !out)) l;
    flush (); List.rev !out end
(* CLS=1: in the h and u zones every small word (value <= K or Xr, any count) is the one class "s" *)
let small_words = [| "0"; "0^2"; "1"; "2"; "3"; "4"; "5"; "6"; "7"; "8"; "X0"; "X1"; "X2"; "0^3"; "3^2"; "5^2" |]
let cls (l : string Stdlib.List.t) =
  if Sys.getenv_opt "CLS" = None then l else
  (* small words within two places after a raw word stay exact: the head's work cycle reads them *)
  let isw t = String.length t > 2 && t.[2] = 'w' in
  let p1 = ref "" and p2 = ref "" in
  List.map (fun t -> let near = isw !p1 || isw !p2 in p2 := !p1; p1 := t;
    if not near && String.length t > 2 && (t.[0] = 'h' || t.[0] = 'u') && (match t.[2] with '0'..'9' | 'X' -> true | _ -> false)
    then String.make 1 t.[0] ^ ":s" else t) l
let tbody mode toks = match rabs mode toks with
  | Some l -> let body = List.filter (fun x -> x <> "$") (List.tl l) in Some ((List.hd l :: cls (vunits (tagged body))) @ [">"])
  | None -> None
let untag t = String.sub t 2 (String.length t - 2)
let untagm t = if String.length t = 3 && t.[2] = 's' && t.[1] = ':' then [small_words.(Random.int (Array.length small_words))]
  else String.split_on_char '_' (untag t)
let () =
  match Sys.argv.(1) with
  | "dump" ->
    let n = int_of_string Sys.argv.(2) and from = int_of_string Sys.argv.(3) and every = int_of_string Sys.argv.(4) in
    let s = ref initFastB and was = ref true and e = ref 0 in
    for i = 1 to n do
      (match stepFast !s with Some s' -> s := s' | None -> ());
      let le = lempty !s in
      if le && not !was then begin incr e;
        if i >= from && !e mod every = 0 then
          print_endline (String.concat " " (mode_s (!s).fs_mode :: List.map tok_s (edge_toks !s))) end;
      was := le
    done
  | "check" ->
    cC := int_of_string Sys.argv.(3); kK := int_of_string Sys.argv.(4);
    let st = read_states Sys.argv.(2) in let n = Array.length st in
    let agree = ref 0 and dis = ref 0 and fail = ref 0 and dis_pl = ref 0 and npl = ref 0 in
    Random.init 7;
    for i = 0 to n-1 do
      let (m,t) = st.(i) in
      match run1 (mk_state m t) with
      | REdge s' -> let a = abstract s'.fs_mode (edge_toks s') in let rpl = !last_pl in if rpl then incr npl;
        for _ = 1 to 4 do
          let j = Random.int n in
          match graft st.(i) st.(j) with
          | Some g -> (match run1 g with REdge g' -> let a2 = abstract g'.fs_mode (edge_toks g') in
                         if a = a2 then incr agree else (incr dis; if rpl then incr dis_pl; if not rpl && !dis <= 400 then Printf.printf "DIFF %d<-%d\n  real  %s\n  graft %s\n" i j a a2)
                       | _ -> incr fail)
          | None -> incr fail
        done
      | _ -> incr fail
    done;
    Printf.printf "agree %d disagree %d (in steps with a level return: %d; such steps %d of %d) fail %d\n" !agree !dis !dis_pl !npl n !fail
  | "real" ->
    (* real run: k-gram sets of abstract windows at every edge; writes grams<k>.txt *)
    let n = int_of_string Sys.argv.(2) in cC := int_of_string Sys.argv.(3); kK := int_of_string Sys.argv.(4);
    let g = Array.init 5 (fun _ -> Hashtbl.create 1000) in
    let s = ref initFastB and was = ref true in
    for _ = 1 to n do
      (match stepFast !s with Some s' -> s := s' | None -> ());
      let le = lempty !s in
      if le && not !was then (match toks_abs (!s).fs_mode (edge_toks !s) with
        | Some l -> for k = 1 to 4 do List.iter (fun x -> Hashtbl.replace g.(k) x (1 + try Hashtbl.find g.(k) x with Not_found -> 0)) (kgrams k l) done
        | None -> ());
      was := le
    done;
    for k = 1 to 4 do let oc = open_out (Printf.sprintf "grams%d.txt" k) in
      Hashtbl.iter (fun x c -> Printf.fprintf oc "%d\t%s\n" c x) g.(k); close_out oc;
      Printf.printf "k=%d grams %d\n" k (Hashtbl.length g.(k)) done
  | "closure" ->
    (* sample windows from the k-gram language of the real run, run one top step on real stubs, check the output *)
    let st = read_states Sys.argv.(2) in let ns = Array.length st in
    let k = int_of_string Sys.argv.(3) in cC := int_of_string Sys.argv.(4); kK := int_of_string Sys.argv.(5);
    let trials = int_of_string Sys.argv.(6) in let weighted = Sys.argv.(7) = "w" in
    Random.init 5;
    let g = Hashtbl.create 1000 and succ = Hashtbl.create 1000 in
    let ic = open_in (Printf.sprintf "grams%d.txt" k) in
    (try while true do match String.split_on_char '\t' (input_line ic) with
      | [c; x] -> Hashtbl.replace g x (); let w = String.split_on_char ' ' x in
        let ctx = String.concat " " (take (k-1) w) and nx = List.nth w (k-1) in
        Hashtbl.replace succ ctx ((nx, int_of_string c) :: (try Hashtbl.find succ ctx with Not_found -> []))
      | _ -> () done with End_of_file -> ()); close_in ic;
    let starts = Hashtbl.fold (fun x _ acc -> if x.[0] = '^' then x :: acc else acc) g [] |> Array.of_list in
    let pick l = if weighted then (let tot = List.fold_left (fun a (_,c) -> a + c) 0 l in let r = ref (Random.int tot) in
        Stdlib.fst (List.find (fun (_,c) -> r := !r - c; !r < 0) l)) else Stdlib.fst (List.nth l (Random.int (List.length l))) in
    let bad = Hashtbl.create 100 and nbad = ref 0 and ok = ref 0 and gen_fail = ref 0 and run_fail = ref 0 and nones = ref 0 in
    for _ = 1 to trials do
      (* random walk *)
      let w = ref (String.split_on_char ' ' starts.(Random.int (Array.length starts))) and fin = ref false and steps = ref 0 in
      while not !fin && !steps < 40 do incr steps;
        if List.nth !w (List.length !w - 1) = "$" then fin := true
        else let ctx = String.concat " " (drop (List.length !w - (k-1)) !w) in
          match Hashtbl.find_opt succ ctx with Some l -> w := !w @ [pick l] | None -> steps := 99 done;
      if not !fin then incr gen_fail else begin
        let l = !w in let mode = mode_of (String.sub (List.hd l) 1 (String.length (List.hd l) - 1)) in
        let body = List.filter (fun x -> x <> "$") (List.tl l) in
        let (_, stoks) = st.(Random.int ns) in
        match window stoks with None -> incr gen_fail | Some (_, b2, stub) ->
          let s0 = mk_state mode (concretize b2 body @ stub) in
          match run1 ~cap:300000 s0 with
          | REdge s' -> (match toks_abs s'.fs_mode (edge_toks s') with
              | Some o -> let nb = List.filter (fun x -> not (Hashtbl.mem g x)) (kgrams k o) in
                if nb = [] then incr ok else (incr nbad; List.iter (fun x -> Hashtbl.replace bad x (1 + try Hashtbl.find bad x with Not_found -> 0)) nb)
              | None -> incr run_fail)
          | RNone _ -> incr nones | RCap -> incr run_fail end
    done;
    Printf.printf "k=%d trials %d closed %d violating %d genfail %d runfail %d none %d\n" k trials !ok !nbad !gen_fail !run_fail !nones;
    let l = Hashtbl.fold (fun x c a -> (c,x)::a) bad [] |> List.sort compare |> List.rev in
    List.iteri (fun i (c,x) -> if i < 25 then Printf.printf "  new %d  %s\n" c x) l;
    Hashtbl.iter (fun k v -> Printf.printf "NEARMISS %d %s\n" v k) nm
  | "rreal" ->
    (* like real, on relabelled windows; also the boundary count given the lowest window level count *)
    let n = int_of_string Sys.argv.(2) in cC := int_of_string Sys.argv.(3); kK := int_of_string Sys.argv.(4);
    let g = Array.init 5 (fun _ -> Hashtbl.create 1000) in let bc = Hashtbl.create 100 in
    let s = ref initFastB and was = ref true in
    for _ = 1 to n do
      (match stepFast !s with Some s' -> s := s' | None -> ());
      let le = lempty !s in
      if le && not !was then begin let tk = edge_toks !s in (match rabs (!s).fs_mode tk with
        | Some l -> for k = 1 to 4 do List.iter (fun x -> Hashtbl.replace g.(k) x (1 + try Hashtbl.find g.(k) x with Not_found -> 0)) (kgrams k l) done
        | None -> ());
        (match window tk with Some (win, _, (_, cb) :: _) ->
           let lc = List.fold_left (fun acc (w,k) -> match w with Dw v when Z.gt v Z.zero && Z.equal (Z.rem v (Z.of_int 3)) Z.zero -> Z.to_int k | _ -> acc) 0 win in
           let key = Printf.sprintf "%d %s" lc (if Z.gt cb (Z.of_int 99) then "big" else Z.to_string cb) in
           Hashtbl.replace bc key (1 + try Hashtbl.find bc key with Not_found -> 0) | _ -> ()) end;
      was := le
    done;
    for k = 1 to 4 do let oc = open_out (Printf.sprintf "rgrams%d.txt" k) in
      Hashtbl.iter (fun x c -> Printf.fprintf oc "%d\t%s\n" c x) g.(k); close_out oc;
      Printf.printf "k=%d grams %d\n" k (Hashtbl.length g.(k)) done;
    let oc = open_out "bcount.txt" in Hashtbl.iter (fun x c -> Printf.fprintf oc "%d\t%s\n" c x) bc; close_out oc
  | "gclosure" ->
    (* sample relabelled windows from rgrams<k>, boundary count >= max(LB, F * lowest window level count), check output *)
    let st = read_states Sys.argv.(2) in let ns = Array.length st in
    let k = int_of_string Sys.argv.(3) in cC := int_of_string Sys.argv.(4); kK := int_of_string Sys.argv.(5);
    let trials = int_of_string Sys.argv.(6) in let lb = int_of_string Sys.argv.(7) and fct = int_of_string Sys.argv.(8) in
    let hi = int_of_string Sys.argv.(9) in
    Random.init 5;
    let g = Hashtbl.create 1000 and succ = Hashtbl.create 1000 in
    let ic = open_in (Printf.sprintf "rgrams%d.txt" k) in
    (try while true do match String.split_on_char '\t' (input_line ic) with
      | [c; x] -> Hashtbl.replace g x (); let w = String.split_on_char ' ' x in
        let ctx = String.concat " " (take (k-1) w) and nx = List.nth w (k-1) in
        Hashtbl.replace succ ctx ((nx, int_of_string c) :: (try Hashtbl.find succ ctx with Not_found -> []))
      | _ -> () done with End_of_file -> ()); close_in ic;
    let starts = Hashtbl.fold (fun x _ acc -> if x.[0] = '^' then x :: acc else acc) g [] |> Array.of_list in
    let pick l = let tot = List.fold_left (fun a (_,c) -> a + c) 0 l in let r = ref (Random.int tot) in
        Stdlib.fst (List.find (fun (_,c) -> r := !r - c; !r < 0) l) in
    let bad = Hashtbl.create 100 and nbad = ref 0 and ok = ref 0 and gen_fail = ref 0 and run_fail = ref 0 and nones = ref 0 and tall = ref 0 in
    let bads = ref [] in
    for _ = 1 to trials do
      let w = ref (String.split_on_char ' ' starts.(Random.int (Array.length starts))) and fin = ref false and steps = ref 0 in
      while not !fin && !steps < 40 do incr steps;
        if List.nth !w (List.length !w - 1) = "$" then fin := true
        else let ctx = String.concat " " (drop (List.length !w - (k-1)) !w) in
          match Hashtbl.find_opt succ ctx with Some l -> w := !w @ [pick l] | None -> steps := 99 done;
      if not !fin then incr gen_fail else begin
        let l = !w in let mode = mode_of (String.sub (List.hd l) 1 (String.length (List.hd l) - 1)) in
        let body = List.filter (fun x -> x <> "$") (List.tl l) in
        let (_, stoks) = st.(Random.int ns) in
        match window stoks with Some (_, b2, (bw, _) :: stub) ->
          let win = concretize b2 (unrelabel body) in
          let lc = List.fold_left (fun acc (w,k) -> match w with Dw v when Z.gt v Z.zero && Z.equal (Z.rem v (Z.of_int 3)) Z.zero -> Z.to_int k | _ -> acc) 0 win in
          let lo = Stdlib.max lb (fct * lc) in
          let cb = lo + Random.int (Stdlib.max 1 (hi - lo + 1)) in
          let s0 = mk_state mode (win @ ((bw, Z.of_int cb) :: stub)) in
          (match run1 ~cap:300000 s0 with
          | REdge s' -> (match rabs s'.fs_mode (edge_toks s') with
              | Some o -> if nlevels o > 4 then incr tall;
                let nb = List.filter (fun x -> not (Hashtbl.mem g x)) (kgrams k o) in
                if nb = [] then incr ok else (incr nbad; if List.length !bads < 12 then bads := (String.concat " " l, cb, String.concat " " o) :: !bads;
                   List.iter (fun x -> Hashtbl.replace bad x (1 + try Hashtbl.find bad x with Not_found -> 0)) nb)
              | None -> incr run_fail)
          | RNone _ -> incr nones | RCap -> incr run_fail)
        | _ -> incr gen_fail end
    done;
    Printf.printf "k=%d trials %d closed %d violating %d genfail %d runfail %d none %d tall %d\n" k trials !ok !nbad !gen_fail !run_fail !nones !tall;
    let l = Hashtbl.fold (fun x c a -> (c,x)::a) bad [] |> List.sort compare |> List.rev in
    List.iteri (fun i (c,x) -> if i < 20 then Printf.printf "  new %d  %s\n" c x) l;
    List.iter (fun (a,cb,o) -> Printf.printf "EX in  %s  [cB=%d]\n   out %s\n" a cb o) !bads;
    Hashtbl.iter (fun k v -> Printf.printf "NEARMISS %d %s\n" v k) nm
  | "sreal" ->
    let n = int_of_string Sys.argv.(2) in cC := int_of_string Sys.argv.(3); kK := int_of_string Sys.argv.(4);
    let tbl = Hashtbl.create 1000 in
    let add k = Hashtbl.replace tbl k (1 + try Hashtbl.find tbl k with Not_found -> 0) in
    let s = ref initFastB and was = ref true in
    for _ = 1 to n do
      (match stepFast !s with Some s' -> s := s' | None -> ());
      let le = lempty !s in
      if le && not !was then (match rabs (!s).fs_mode (edge_toks !s) with
        | Some l -> let body = List.filter (fun x -> x <> "$") (List.tl l) in let pc = pieces (List.hd l) body in
          add ("P\t" ^ pc.pm ^ " " ^ pc.pp); List.iter (fun t -> add ("J\t" ^ t)) pc.pj;
          List.iter (fun g -> add ("JB\t" ^ g)) (kgrams 2 (("<" :: pc.pj) @ [">"])); add (Printf.sprintf "JL\t%d" (List.length pc.pj));
          (match pc.pj with [] -> () | _ -> add ("JF\t" ^ List.hd pc.pj));
          List.iter (fun t -> add ("U\t" ^ t)) pc.pu; add (Printf.sprintf "UL\t%d" (List.length pc.pu));
          List.iter (fun t -> add ("V\t" ^ t)) pc.pv; add (Printf.sprintf "VL\t%d" (List.length pc.pv))
        | None -> ());
      was := le
    done;
    let oc = open_out "sgram.txt" in Hashtbl.iter (fun k c -> Printf.fprintf oc "%d\t%s\n" c k) tbl; close_out oc
  | "sclosure" ->
    (* sample MODE.P.J.U*.V* from sgram.txt (J: iid words, length from the real distribution), boundary count in
       [max(LB, F*lowest window level count), HI], one step, check that the output parses into known pieces *)
    let st = read_states Sys.argv.(2) in let ns = Array.length st in
    cC := int_of_string Sys.argv.(3); kK := int_of_string Sys.argv.(4);
    let trials = int_of_string Sys.argv.(5) in let lb = int_of_string Sys.argv.(6) and fct = int_of_string Sys.argv.(7) in
    let hi = int_of_string Sys.argv.(8) in let jmode = Sys.argv.(9) in
    Random.init 9;
    let cls = Hashtbl.create 8 in
    let ic = open_in "sgram.txt" in
    (try while true do match String.split_on_char '\t' (input_line ic) with
      | [c; k; x] -> Hashtbl.replace cls k ((x, int_of_string c) :: (try Hashtbl.find cls k with Not_found -> []))
      | _ -> () done with End_of_file -> ()); close_in ic;
    let get k = try Hashtbl.find cls k with Not_found -> [] in
    let mem k x = List.exists (fun (y,_) -> y = x) (get k) in
    let pick l = let tot = List.fold_left (fun a (_,c) -> a + c) 0 l in let r = ref (Random.int tot) in
        Stdlib.fst (List.find (fun (_,c) -> r := !r - c; !r < 0) l) in
    let pickn k = int_of_string (pick (get k)) in
    let ok = ref 0 and nbad = ref 0 and nones = ref 0 and rf = ref 0 in
    let why = Hashtbl.create 50 in let addw k = Hashtbl.replace why k (1 + try Hashtbl.find why k with Not_found -> 0) in
    let exs = ref [] in
    for _ = 1 to trials do
      let pickc k = if jmode = "uu" || jmode = "mu" then (let l = get k in Stdlib.fst (List.nth l (Random.int (List.length l)))) else pick (get k) in
      let pm = pickc "P" in let pw = String.split_on_char ' ' pm in
      let mode = mode_of (String.sub (List.hd pw) 1 (String.length (List.hd pw) - 1)) in
      let p = List.filter (fun x -> x <> "") (List.tl pw) in
      let jl = pickn "JL" in
      let jw = if jmode <> "w" then List.map Stdlib.fst (get "J") else [] in
      let j = if jmode.[0] = 'm' then begin
          (* Markov walk on the J bigrams from "<" to ">" *)
          let succ a = List.filter_map (fun (x,c) -> match String.split_on_char ' ' x with [p; q] when p = a -> Some (q,c) | _ -> None) (get "JB") in
          let rec walk a n acc = if n > 40 then List.rev acc else
            let l = succ a in let l = if jmode = "mu" then List.map (fun (q,_) -> (q,1)) l else l in
            match l with [] -> List.rev acc | _ -> let q = pick l in if q = ">" then List.rev acc else walk q (n+1) (q :: acc) in
          walk "<" 0 [] end
        else List.init jl (fun _ -> if jmode <> "w" then List.nth jw (Random.int (List.length jw)) else pick (get "J")) in
      let u = List.init (pickn "UL") (fun _ -> pickc "U") in
      let v = List.init (pickn "VL") (fun _ -> pickc "V") in
      let body = p @ j @ List.concat_map (String.split_on_char ' ') (u @ v) in
      let (_, stoks) = st.(Random.int ns) in
      match window stoks with Some (_, b2, (bw, _) :: stub) ->
        let win = concretize b2 (unrelabel body) in
        let lc = List.fold_left (fun acc (w,k) -> match w with Dw x when Z.gt x Z.zero && Z.equal (Z.rem x (Z.of_int 3)) Z.zero -> Z.to_int k | _ -> acc) 0 win in
        let lo = Stdlib.max lb (fct * lc) in
        let cb = lo + Random.int (Stdlib.max 1 (hi - lo + 1)) in
        if Sys.getenv_opt "TRACE" <> None then prerr_endline (String.concat " " body);
        (match (try run1 ~cap:300000 (mk_state mode (win @ ((bw, Z.of_int cb) :: stub))) with Stack_overflow -> RNone "stack") with
         | REdge s' -> (match rabs s'.fs_mode (edge_toks s') with
            | Some o -> let ob = List.filter (fun x -> x <> "$") (List.tl o) in let pc = pieces (List.hd o) ob in
              let w = ref [] in
              if not (mem "P" (pc.pm ^ " " ^ pc.pp)) then w := ("P " ^ pc.pm ^ " " ^ pc.pp) :: !w;
              List.iter (fun t -> if not (mem "J" t) then w := ("J " ^ t) :: !w) pc.pj;
              List.iter (fun g -> if not (mem "JB" g) then w := ("JB " ^ g) :: !w) (kgrams 2 (("<" :: pc.pj) @ [">"]));
              if not (mem "JL" (string_of_int (List.length pc.pj))) then w := ("JL " ^ string_of_int (List.length pc.pj)) :: !w;
              List.iter (fun t -> if not (mem "U" t) then w := ("U " ^ t) :: !w) pc.pu;
              if not (mem "UL" (string_of_int (List.length pc.pu))) then w := ("UL " ^ string_of_int (List.length pc.pu)) :: !w;
              List.iter (fun t -> if not (mem "V" t) then w := ("V " ^ t) :: !w) pc.pv;
              if not (mem "VL" (string_of_int (List.length pc.pv))) then w := ("VL " ^ string_of_int (List.length pc.pv)) :: !w;
              if !w = [] then incr ok else begin incr nbad; List.iter addw !w;
                if List.length !exs < 10 then exs := (String.concat " " ((("^" ^ mode_s mode)) :: body), cb, String.concat " " o) :: !exs end
            | None -> incr rf)
         | RNone why -> incr nones; Printf.printf "NONE %s  <- %s [cB=%d]\n" why (String.concat " " body) cb | RCap -> incr rf)
      | _ -> incr rf
    done;
    Printf.printf "trials %d in-grammar %d outside %d none %d fail %d\n" trials !ok !nbad !nones !rf;
    (* the grammar plus every new piece, for the next round of the fixpoint *)
    let oc = open_out "sgram_next.txt" in
    Hashtbl.iter (fun k l -> List.iter (fun (x,c) -> Printf.fprintf oc "%d\t%s\t%s\n" c k x) l) cls;
    Hashtbl.iter (fun x c -> match String.index_opt x ' ' with
      | Some i -> let k = String.sub x 0 i and v = String.sub x (i+1) (String.length x - i - 1) in
        Printf.fprintf oc "%d\t%s\t%s\n" c k v; if k = "J" then Printf.fprintf oc "%d\tJ\t%s\n" 0 v
      | None -> ()) why;
    close_out oc;
    let l = Hashtbl.fold (fun x c a -> (c,x)::a) why [] |> List.sort compare |> List.rev in
    List.iteri (fun i (c,x) -> if i < 25 then Printf.printf "  %d  %s\n" c x) l;
    List.iter (fun (a,cb,o) -> Printf.printf "EX in  %s  [cB=%d]\n   out %s\n" a cb o) !exs;
    Hashtbl.iter (fun k v -> Printf.printf "NEARMISS %d %s\n" v k) nm
  | "treal" ->
    let kk = try int_of_string (Sys.getenv "K") with _ -> 2 in
    let n = int_of_string Sys.argv.(2) in cC := int_of_string Sys.argv.(3); kK := int_of_string Sys.argv.(4);
    let g = Hashtbl.create 1000 in
    let s = ref initFastB and was = ref true in
    for _ = 1 to n do
      (match stepFast !s with Some s' -> s := s' | None -> ());
      let le = lempty !s in
      if le && not !was then (match tbody (!s).fs_mode (edge_toks !s) with
        | Some l -> List.iter (fun x -> Hashtbl.replace g x (1 + try Hashtbl.find g x with Not_found -> 0)) (kgrams kk l)
        | None -> ());
      was := le
    done;
    let oc = open_out "tgram.txt" in Hashtbl.iter (fun x c -> Printf.fprintf oc "%d\t%s\n" c x) g; close_out oc;
    Printf.printf "tagged bigrams %d\n" (Hashtbl.length g)
  | "tclosure" ->
    (* Markov walk on tagged bigrams (w: weighted, u: uniform), boundary count in [max(LB, F*lowest level count), HI];
       one step; new bigrams are reported and added to tgram_next.txt *)
    let kk = try int_of_string (Sys.getenv "K") with _ -> 2 in
    let st = read_states Sys.argv.(2) in let ns = Array.length st in
    cC := int_of_string Sys.argv.(3); kK := int_of_string Sys.argv.(4);
    let trials = int_of_string Sys.argv.(5) in let lb = int_of_string Sys.argv.(6) and fct = int_of_string Sys.argv.(7) in
    let hi = int_of_string Sys.argv.(8) in let uni = Sys.argv.(9) = "u" in
    Random.init (try int_of_string Sys.argv.(10) with _ -> 9);
    let g = Hashtbl.create 1000 and succ = Hashtbl.create 1000 in
    let ic = open_in "tgram.txt" in
    (try while true do match String.split_on_char '\t' (input_line ic) with
      | [c; x] -> Hashtbl.replace g x (int_of_string c); let w = String.split_on_char ' ' x in
          let a = String.concat " " (take (kk-1) w) and b = List.nth w (kk-1) in
          Hashtbl.replace succ a ((b, if uni then 1 else Stdlib.max 1 (int_of_string c)) :: (try Hashtbl.find succ a with Not_found -> []))
      | _ -> () done with End_of_file -> ()); close_in ic;
    let starts = Hashtbl.fold (fun a _ acc -> if a.[0] = '^' then a :: acc else acc) succ [] |> Array.of_list in
    let pick l = let tot = List.fold_left (fun a (_,c) -> a + c) 0 l in let r = ref (Random.int tot) in
        Stdlib.fst (List.find (fun (_,c) -> r := !r - c; !r < 0) l) in
    let ok = ref 0 and nbad = ref 0 and nones = ref 0 and rf = ref 0 and tall = ref 0 and gf = ref 0 in
    let bad = Hashtbl.create 100 in let exs = ref [] in
    (* optional fixed alphabet (ALPHA=file of tokens): outputs with another token are escapes, not added *)
    let alpha = Hashtbl.create 300 and escn = ref 0 and escs = Hashtbl.create 50 in
    (* optional BC=file of "count<TAB>lc cB" from rreal: boundary counts drawn from the real support given lc *)
    let bsup = Hashtbl.create 10 in
    (match Sys.getenv_opt "BC" with Some f -> let ic = open_in f in
       (try while true do match String.split_on_char '\t' (input_line ic) with
         | [_; x] -> (match String.split_on_char ' ' x with [a; b] when b <> "big" ->
             let a = int_of_string a and b = int_of_string b in
             Hashtbl.replace bsup a (b :: (try Hashtbl.find bsup a with Not_found -> [])) | _ -> ())
         | _ -> () done with End_of_file -> ()); close_in ic | None -> ());
    (match Sys.getenv_opt "ALPHA" with Some f -> let ic = open_in f in (try while true do Hashtbl.replace alpha (input_line ic) () done with End_of_file -> ()); close_in ic | None -> ());
    for _ = 1 to trials do
      let m0 = starts.(Random.int (Array.length starts)) in
      (* context = last k-1 tokens, starting from a context whose first token is the mode *)
      let rec walk ctx n acc = if n > 45 then None else
        match Hashtbl.find_opt succ (String.concat " " ctx) with None -> None | Some l -> let b = pick l in
          if b = ">" then Some (List.rev acc) else walk (List.tl ctx @ [b]) (n+1) (b :: acc) in
      let c0 = String.split_on_char ' ' m0 in
      match walk c0 0 (List.rev (List.tl c0)) with None -> incr gf | Some tb ->
      let body = List.concat_map untagm tb in
      let m1 = List.hd c0 in let mode = mode_of (String.sub m1 1 (String.length m1 - 1)) in
      let (_, stoks) = st.(Random.int ns) in
      match window stoks with Some (_, b2, (bw, _) :: stub) ->
        let win = concretize b2 (unrelabel body) in
        let lc = List.fold_left (fun acc (w,k) -> match w with Dw x when Z.gt x Z.zero && Z.equal (Z.rem x (Z.of_int 3)) Z.zero -> Z.to_int k | _ -> acc) 0 win in
        let lo = Stdlib.max lb (fct * lc) in
        let cb = match Hashtbl.find_opt bsup lc with
          | Some l when l <> [] -> List.nth l (Random.int (List.length l))   (* BC: a count seen in the real run with this lc *)
          | _ -> lo + Random.int (Stdlib.max 1 (hi - lo + 1)) in
        (match (try run1 ~cap:300000 (mk_state mode (win @ ((bw, Z.of_int cb) :: stub))) with Stack_overflow -> RNone "stack") with
         | REdge s' -> (match tbody s'.fs_mode (edge_toks s') with
            | Some o -> if List.length (List.filter (fun t -> String.length t > 2 && t.[2] = 'L') o) > 4 then incr tall;
              let nb = List.filter (fun x -> not (Hashtbl.mem g x)) (kgrams kk o) in
              let esc = List.filter (fun t -> Hashtbl.length alpha > 0 && not (Hashtbl.mem alpha t)) o in
              if esc <> [] then (incr escn; if !escn <= 6 then Printf.printf "ESCEX in  %s %s [cB=%d]\n   out %s\n" m0 (String.concat " " body) cb (String.concat " " o); List.iter (fun t -> Hashtbl.replace escs t (1 + try Hashtbl.find escs t with Not_found -> 0)) esc)
              else if nb = [] then incr ok else begin incr nbad; List.iter (fun x -> Hashtbl.replace bad x (1 + try Hashtbl.find bad x with Not_found -> 0)) nb;
                if List.length !exs < 8 then exs := (String.concat " " (m0 :: body), cb, String.concat " " o) :: !exs end
            | None -> incr rf)
         | RNone why -> incr nones; Printf.printf "NONE %s  <- %s %s [cB=%d]\n" why m0 (String.concat " " body) cb
         | RCap -> incr rf)
      | _ -> incr rf
    done;
    Printf.printf "trials %d in-grammar %d outside %d genfail %d none %d fail %d tall %d escapes %d\n" trials !ok !nbad !gf !nones !rf !tall !escn;
    Hashtbl.iter (fun t c -> Printf.printf "ESC %d %s\n" c t) escs;
    let l = Hashtbl.fold (fun x c a -> (c,x)::a) bad [] |> List.sort compare |> List.rev in
    List.iteri (fun i (c,x) -> if i < 20 then Printf.printf "  new %d  %s\n" c x) l;
    List.iter (fun (a,cb,o) -> Printf.printf "EX in  %s  [cB=%d]\n   out %s\n" a cb o) !exs;
    let oc = open_out "tgram_next.txt" in
    Hashtbl.iter (fun x c -> Printf.fprintf oc "%d\t%s\n" c x) g; Hashtbl.iter (fun x c -> Printf.fprintf oc "%d\t%s\n" c x) bad; close_out oc;
    Hashtbl.iter (fun k v -> Printf.printf "NEARMISS %d %s\n" v k) nm
  | "chunt" ->
    (* long hunt with real counts (longrun contract): cclosure's sampler in batches of 2,000 trials, seed = SEED0 + batch,
       fixed grammar tgram.txt; env CHAIN=n runs the engine n further top-end visits after each sample. Any state where
       the engine has no next step is kept, with the full start state, in nones.txt. State: chunt.ckpt in $LR_CKPT. *)
    let kk = try int_of_string (Sys.getenv "K") with _ -> 3 in
    let chain = try int_of_string (Sys.getenv "CHAIN") with _ -> 0 in
    let st = read_states Sys.argv.(2) in let ns = Array.length st in
    cC := int_of_string Sys.argv.(3); kK := int_of_string Sys.argv.(4);
    let target = int_of_string Sys.argv.(5) and seed0 = int_of_string Sys.argv.(6) in
    let g = Hashtbl.create 1000 and succ = Hashtbl.create 1000 and vun = Hashtbl.create 100 in
    let ic = open_in "tgram.txt" in
    (try while true do match String.split_on_char '\t' (input_line ic) with
      | [c; x] -> Hashtbl.replace g x (int_of_string c); let w = String.split_on_char ' ' x in
          let a = String.concat " " (take (kk-1) w) and b = List.nth w (kk-1) in
          Hashtbl.replace succ a ((b, Stdlib.max 1 (int_of_string c)) :: (try Hashtbl.find succ a with Not_found -> []));
          List.iter (fun t -> if String.length t > 2 && t.[0] = 'v' then begin
             let hd = List.hd (String.split_on_char '_' t) in
             let l = try Hashtbl.find vun hd with Not_found -> [] in if not (List.mem t l) then Hashtbl.replace vun hd (t :: l) end) w
      | _ -> () done with End_of_file -> ()); close_in ic;
    let pick l = let tot = List.fold_left (fun a (_,c) -> a + c) 0 l in let r = ref (Random.int tot) in
        Stdlib.fst (List.find (fun (_,c) -> r := !r - c; !r < 0) l) in
    let dir = try Sys.getenv "LR_CKPT" with Not_found -> "." in
    let atomic name f = let p = Filename.concat dir name in let oc = open_out_bin (p ^ ".tmp") in f oc; close_out oc; Sys.rename (p ^ ".tmp") p in
    (* counters: 0 batch, 1 trials, 2 in-grammar, 3 outside, 4 genfail, 5 none at the sampled step, 6 none in the chain,
       7 fail/cap, 8 chain steps run *)
    let cnt = Array.make 9 0 and nones = ref [] and secs0 = ref 0.0 in
    (let p = Filename.concat dir "chunt.ckpt" in if Sys.file_exists p then begin
       let ic = open_in_bin p in let (c, n, t, nmi) : int array * string Stdlib.List.t * float * (string * int) Stdlib.List.t = Marshal.from_channel ic in close_in ic;
       Array.blit c 0 cnt 0 9; nones := n; secs0 := t; List.iter (fun (k,v) -> Hashtbl.replace nm k v) nmi end);
    let t0 = Unix.gettimeofday () -. !secs0 in let last = ref (Unix.gettimeofday ()) in
    let save () =
      let secs = Unix.gettimeofday () -. t0 in
      atomic "chunt.ckpt" (fun oc -> Marshal.to_channel oc (cnt, !nones, secs, Hashtbl.fold (fun k v a -> (k,v) :: a) nm []) []);
      atomic "nones.txt" (fun oc -> List.iter (fun l -> output_string oc l; output_char oc '\n') (List.rev !nones));
      atomic "nearmiss.txt" (fun oc -> Hashtbl.iter (fun k v -> Printf.fprintf oc "%d\t%s\n" v k) nm);
      atomic "PROGRESS" (fun oc -> Printf.fprintf oc "batch %d: %d trials of %d, %d runs (in-grammar %d, outside %d), genfail %d, NO-NEXT-STEP %d at the sampled step and %d in %d chain steps, fail %d, %.0f s\n"
        cnt.(0) cnt.(1) target (cnt.(2)+cnt.(3)) cnt.(2) cnt.(3) cnt.(4) cnt.(5) cnt.(6) cnt.(8) cnt.(7) secs) in
    let bump i = cnt.(i) <- cnt.(i) + 1 in
    let note kind why seq m toks = if List.length !nones < 300 then
      nones := Printf.sprintf "%s batch %d | %s | sample: %s | start: %s %s" kind cnt.(0) why (String.concat " " seq) (mode_s m) (String.concat " " (List.map tok_s toks)) :: !nones in
    while cnt.(1) < target do
      Random.init (seed0 + cnt.(0));
      for _ = 1 to 2000 do
        bump 1;
        let (m, t) = st.(Random.int ns) in
        match tbody m t, window t with
        | Some real, Some (_, b2, stub) ->
          let mtok = List.hd real in
          let vs = List.filter (fun x -> String.length x > 2 && x.[0] = 'v') real in
          let rec walk ctx n acc = if n > 45 then None else
            match Hashtbl.find_opt succ (String.concat " " ctx) with None -> None | Some l ->
              let b = pick l in if b = ">" || (String.length b > 2 && b.[0] = 'v') then Some (List.rev acc) else walk (List.tl ctx @ [b]) (n+1) (b :: acc) in
          let starts = Hashtbl.fold (fun a _ acc -> if List.hd (String.split_on_char ' ' a) = mtok then a :: acc else acc) succ [] in
          let starts = List.sort compare starts in
          if starts = [] then bump 4 else begin
          let c0 = String.split_on_char ' ' (List.nth starts (Random.int (List.length starts))) in
          match walk c0 0 (List.rev (List.tl c0)) with None -> bump 4 | Some top ->
          let vs' = List.map (fun v -> let hd = List.hd (String.split_on_char '_' v) in
            match Hashtbl.find_opt vun hd with Some l -> List.nth l (Random.int (List.length l)) | None -> v) vs in
          let seq = (mtok :: top @ vs') @ [">"] in
          if List.exists (fun x -> not (Hashtbl.mem g x)) (kgrams kk seq) then bump 4 else begin
          let body = List.concat_map untagm (top @ vs') in
          let toks0 = concretize b2 (unrelabel body) @ stub in
          let go s = try run1 ~cap:300000 s with Stack_overflow -> RNone "stack" in
          match go (mk_state m toks0) with
          | REdge s' ->
            (match tbody s'.fs_mode (edge_toks s') with
             | Some o -> if List.for_all (fun x -> Hashtbl.mem g x) (kgrams kk o) then bump 2 else bump 3
             | None -> bump 7);
            let s = ref s' and j = ref 0 in
            (try while !j < chain do incr j; bump 8;
               match go !s with REdge s2 -> s := s2
               | RNone why -> bump 6; note (Printf.sprintf "CHAIN(%d)" !j) why seq m toks0; raise Exit
               | RCap -> raise Exit done with Exit -> ())
          | RNone why -> bump 5; note "FIRST" why seq m toks0
          | RCap -> bump 7 end end
        | _ -> bump 7
      done;
      bump 0;
      if Unix.gettimeofday () -. !last > 150.0 then (save (); last := Unix.gettimeofday ())
    done; save (); print_endline "TARGET REACHED"
  | "cclosure" ->
    (* real counts: the level skeleton (L words with their counts) and the stub come from a real state; the words above
       the top level are a k-gram walk, each level's gap is a level unit with the same L word, all from tgram.txt (VU=1) *)
    let kk = try int_of_string (Sys.getenv "K") with _ -> 3 in
    let st = read_states Sys.argv.(2) in let ns = Array.length st in
    cC := int_of_string Sys.argv.(3); kK := int_of_string Sys.argv.(4);
    let trials = int_of_string Sys.argv.(5) in Random.init (try int_of_string Sys.argv.(6) with _ -> 9);
    let g = Hashtbl.create 1000 and succ = Hashtbl.create 1000 and vun = Hashtbl.create 100 in
    let ic = open_in "tgram.txt" in
    (try while true do match String.split_on_char '\t' (input_line ic) with
      | [c; x] -> Hashtbl.replace g x (int_of_string c); let w = String.split_on_char ' ' x in
          let a = String.concat " " (take (kk-1) w) and b = List.nth w (kk-1) in
          Hashtbl.replace succ a ((b, Stdlib.max 1 (int_of_string c)) :: (try Hashtbl.find succ a with Not_found -> []));
          List.iter (fun t -> if String.length t > 2 && t.[0] = 'v' then begin
             let hd = List.hd (String.split_on_char '_' t) in
             let l = try Hashtbl.find vun hd with Not_found -> [] in if not (List.mem t l) then Hashtbl.replace vun hd (t :: l) end) w
      | _ -> () done with End_of_file -> ()); close_in ic;
    let alpha = Hashtbl.create 300 in
    (match Sys.getenv_opt "ALPHA" with Some f -> let ic = open_in f in (try while true do Hashtbl.replace alpha (input_line ic) () done with End_of_file -> ()); close_in ic | None -> ());
    let pick l = let tot = List.fold_left (fun a (_,c) -> a + c) 0 l in let r = ref (Random.int tot) in
        Stdlib.fst (List.find (fun (_,c) -> r := !r - c; !r < 0) l) in
    let ok = ref 0 and nbad = ref 0 and nones = ref 0 and rf = ref 0 and gf = ref 0 and escn = ref 0 in
    let bad = Hashtbl.create 100 and escs = Hashtbl.create 50 in
    for _ = 1 to trials do
      let (m, t) = st.(Random.int ns) in
      match tbody m t, window t with
      | Some real, Some (_, b2, stub) ->
        let mtok = List.hd real in
        let vs = List.filter (fun x -> String.length x > 2 && x.[0] = 'v') real in
        (* walk the top words until the walk wants a level or the end *)
        let rec walk ctx n acc = if n > 45 then None else
          match Hashtbl.find_opt succ (String.concat " " ctx) with None -> None | Some l ->
            let b = pick l in if b = ">" || (String.length b > 2 && b.[0] = 'v') then Some (List.rev acc) else walk (List.tl ctx @ [b]) (n+1) (b :: acc) in
        let starts = Hashtbl.fold (fun a _ acc -> if List.hd (String.split_on_char ' ' a) = mtok then a :: acc else acc) succ [] in
        if starts = [] then incr gf else begin
        let c0 = String.split_on_char ' ' (List.nth starts (Random.int (List.length starts))) in
        match walk c0 0 (List.rev (List.tl c0)) with None -> incr gf | Some top ->
        let vs' = List.map (fun v -> let hd = List.hd (String.split_on_char '_' v) in
          match Hashtbl.find_opt vun hd with Some l -> List.nth l (Random.int (List.length l)) | None -> v) vs in
        let seq = (mtok :: top @ vs') @ [">"] in
        if List.exists (fun x -> not (Hashtbl.mem g x)) (kgrams kk seq) then incr gf else begin
        let body = List.concat_map untagm (top @ vs') in
        let win = concretize b2 (unrelabel body) in
        match (try run1 ~cap:300000 (mk_state m (win @ stub)) with Stack_overflow -> RNone "stack") with
        | REdge s' -> (match tbody s'.fs_mode (edge_toks s') with
            | Some o ->
              let esc = List.filter (fun t -> Hashtbl.length alpha > 0 && not (Hashtbl.mem alpha t)) o in
              let nb = List.filter (fun x -> not (Hashtbl.mem g x)) (kgrams kk o) in
              if esc <> [] then (incr escn; List.iter (fun t -> Hashtbl.replace escs t (1 + try Hashtbl.find escs t with Not_found -> 0)) esc)
              else if nb = [] then incr ok else (incr nbad; List.iter (fun x -> Hashtbl.replace bad x (1 + try Hashtbl.find bad x with Not_found -> 0)) nb)
            | None -> incr rf)
        | RNone why -> incr nones; Printf.printf "NONE %s <- %s\n" why (String.concat " " seq)
        | RCap -> incr rf end end
      | _ -> incr rf
    done;
    Printf.printf "trials %d in-grammar %d outside %d genfail %d none %d fail %d escapes %d\n" trials !ok !nbad !gf !nones !rf !escn;
    Hashtbl.iter (fun t c -> Printf.printf "ESC %d %s\n" c t) escs;
    let oc = open_out "tgram_next.txt" in
    Hashtbl.iter (fun x c -> Printf.fprintf oc "%d\t%s\n" c x) g; Hashtbl.iter (fun x c -> Printf.fprintf oc "%d\t%s\n" c x) bad; close_out oc;
    Hashtbl.iter (fun k v -> Printf.printf "NEARMISS %d %s\n" v k) nm
  | "bfs" ->
    let st = read_states Sys.argv.(2) in
    let nst = int_of_string Sys.argv.(3) in cC := int_of_string Sys.argv.(4); kK := int_of_string Sys.argv.(5);
    let maxs = int_of_string Sys.argv.(6) in
    (* optional: only stubs whose boundary run has at least MINB blocks *)
    let minb = if Array.length Sys.argv > 7 then int_of_string Sys.argv.(7) else 0 in
    let bcount (_,t) = match window t with Some (_,_,(_,k)::_) -> Z.to_int k | _ -> 0 in
    let st = Array.of_list (List.filter (fun x -> bcount x >= minb) (Array.to_list st)) in let n = Array.length st in
    Printf.printf "stubs %d\n" n;
    Random.init 11;
    let seen = Hashtbl.create 100000 in
    let q = ref [] in
    (* seeds: the real states themselves *)
    Array.iter (fun (m,t) -> let a = abstract m t in if not (Hashtbl.mem seen a) then (Hashtbl.add seen a 0; q := (m,t) :: !q)) st;
    let nones = Hashtbl.create 16 and caps = ref 0 and depth = ref 0 in
    Printf.printf "depth 0 states %d\n%!" (Hashtbl.length seen);
    while !q <> [] && Hashtbl.length seen < maxs do
      incr depth; let nq = ref [] and edges = ref 0 in
      List.iter (fun (m,t) ->
        let tried = Hashtbl.create 8 in
        for _ = 1 to nst do
          let j = Random.int n in
          if not (Hashtbl.mem tried j) then begin Hashtbl.add tried j ();
          match graft (m,t) st.(j) with
          | None -> ()
          | Some g -> (match run1 g with
            | REdge s' -> incr edges; let tk = edge_toks s' in let a = abstract s'.fs_mode tk in
              if a <> "NOBOUNDARY" && not (Hashtbl.mem seen a) then (Hashtbl.add seen a !depth; nq := (s'.fs_mode, tk) :: !nq)
            | RNone k -> Hashtbl.replace nones k (1 + try Hashtbl.find nones k with Not_found -> 0)
            | RCap -> incr caps) end
        done) !q;
      q := !nq;
      Printf.printf "depth %d new %d states %d edges %d nones %d caps %d\n%!" !depth (List.length !nq) (Hashtbl.length seen) !edges (Hashtbl.length nones) !caps
    done;
    Hashtbl.iter (fun k v -> Printf.printf "NONE %d %s\n" v k) nones;
    Hashtbl.iter (fun k v -> Printf.printf "NEARMISS %d %s\n" v k) nm;
    let oc = open_out "seen.txt" in Hashtbl.iter (fun k d -> Printf.fprintf oc "%d\t%s\n" d k) seen; close_out oc
  | _ -> ()
