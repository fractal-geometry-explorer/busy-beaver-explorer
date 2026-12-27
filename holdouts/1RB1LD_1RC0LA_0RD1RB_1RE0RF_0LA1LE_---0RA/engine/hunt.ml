(* Long halt hunt on the extracted PR 82 engine (od2.ml) for 1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA.
   usage: hunt run TARGET     run fast steps up to TARGET, checkpointing in $LR_CKPT (longrun contract)
          hunt info           tape length and largest level of the checkpoint in $LR_CKPT
          hunt verify         replay the last 100,000 steps of the checkpoint in $LR_CKPT (default: current directory)
   Checkpoint: hunt.ckpt (Marshal). PROGRESS: step, top-end visits, near misses, state size, digest.
   When the engine has no next step it writes STOP.txt and stop.bin and exits 0. *)
open Od2
open Od2.MO
open Topsim_common
type ck = { i : int; s : coq_FastState; pi : int; ps : coq_FastState; visits : int; nmtot : int;
            nm : (string * Stdlib.Int.t) Stdlib.List.t; secs : float }
let replay_len = 100000
let nmh : (string, int) Hashtbl.t = Hashtbl.create 64
let rec takes k = function [] -> [] | x::t -> if k=0 then [] else x :: takes (k-1) t
let abs1 (w,k) = (match w with Raw b -> "w" ^ b
  | Dw n | Sw n | Pw n -> let p = (match w with Dw _ -> "D" | Sw _ -> "S" | _ -> "P") in
    if Z.leq n (Z.of_int 8) then p ^ Z.to_string n else p ^ "X" ^ Z.to_string (Z.rem n (Z.of_int 3)))
  ^ (if Z.equal k Z.one then "" else if Z.leq k (Z.of_int 4) then "^" ^ Z.to_string k else "^n")
let nm_ctx s = String.concat " " (List.map abs1 (takes 4 (toks_of_runs s.fs_L)))
let dir () = try Sys.getenv "LR_CKPT" with Not_found -> "."
let atomic name f =
  let p = Filename.concat (dir ()) name in let oc = open_out_bin (p ^ ".tmp") in f oc; close_out oc; Sys.rename (p ^ ".tmp") p
let load d = let p = Filename.concat d "hunt.ckpt" in
  if Sys.file_exists p then (let ic = open_in_bin p in let c : ck = Marshal.from_channel ic in close_in ic; Some c) else None
let digest s = Digest.to_hex (Digest.string (Marshal.to_string s [Marshal.No_sharing]))
let () =
  match Sys.argv.(1) with
  | "verify" -> (match load (dir ()) with
      | None -> print_endline "no checkpoint (fresh start)"
      | Some c ->
        let s = ref c.ps in
        for _ = c.pi + 1 to c.i do (match stepFast !s with Some s' -> s := s' | None -> (print_endline "VERIFY FAILED: stop in replay"; exit 1)) done;
        if !s = c.s then Printf.printf "verify ok: replayed %d..%d\n" c.pi c.i else (print_endline "VERIFY FAILED: state differs"; exit 1))
  | "info" -> (match load (dir ()) with
      | None -> print_endline "no checkpoint"
      | Some c ->
        (* tape length in cells: D(n) has 2n+3 cells, S(n) 2n+3, PL(n) 4n+14 (D_word, S_word, PL_word in OD2.v) *)
        let wl = function Raw b -> Z.of_int (String.length b) | Dw n | Sw n -> Z.add (Z.mul n (Z.of_int 2)) (Z.of_int 3)
          | Pw n -> Z.add (Z.mul n (Z.of_int 4)) (Z.of_int 14) in
        let len toks = List.fold_left (fun a (w,k) -> Z.add a (Z.mul (wl w) k)) Z.zero toks in
        let t = Z.add (len (toks_of_runs c.s.fs_L)) (len (edge_toks c.s)) in
        let tl = edge_toks c.s in
        let maxlev = List.fold_left (fun a (w,_) -> match w with Dw n -> Z.max a n | _ -> a) Z.zero tl in
        Printf.printf "fast step %d, tape about 2^%d cells (10^%d), %d words on the right, largest D word D(%s)\n" c.i (Z.numbits t)
          (int_of_float (float_of_int (Z.numbits t) *. 0.30103)) (List.length tl) (Z.to_string maxlev))
  | _ ->
    let target = int_of_string Sys.argv.(2) in
    let every = try float_of_string (Sys.getenv "CKPT_S") with Not_found -> 150.0 in
    let c0 = match load (dir ()) with Some c -> c | None ->
      { i = 0; s = initFastB; pi = 0; ps = initFastB; visits = 0; nmtot = 0; nm = []; secs = 0.0 } in
    List.iter (fun (k,v) -> Hashtbl.replace nmh k v) c0.nm;
    let s = ref c0.s and i = ref c0.i and visits = ref c0.visits and nmtot = ref c0.nmtot in
    let t0 = Unix.gettimeofday () -. c0.secs in let last = ref (Unix.gettimeofday ()) in
    let pend = ref None in
    let save pi ps =
      let c = { i = !i; s = !s; pi; ps; visits = !visits; nmtot = !nmtot;
                nm = Hashtbl.fold (fun k v a -> (k,v) :: a) nmh []; secs = Unix.gettimeofday () -. t0 } in
      atomic "hunt.ckpt" (fun oc -> Marshal.to_channel oc c []);
      atomic "nearmiss.txt" (fun oc -> List.iter (fun (k,v) -> Printf.fprintf oc "%d\t%s\n" v k) (List.sort compare c.nm));
      atomic "PROGRESS" (fun oc -> Printf.fprintf oc "fast step %d of %d, %d steps at the top end, %d near misses (%d kinds), state %d bytes, %.0f s, md5 %s\n"
        !i target !visits !nmtot (Hashtbl.length nmh) (String.length (Marshal.to_string !s [])) c.secs (digest !s)) in
    (try while !i < target do
      (match (!s).fs_mode with
       | RAW (C, L) -> (match runs_pop (!s).fs_L with Pair (S0, l1) -> (match runs_pop l1 with Pair (S1, _) ->
            incr nmtot;
            let k = nm_ctx !s in if Hashtbl.length nmh < 5000 || Hashtbl.mem nmh k then Hashtbl.replace nmh k (1 + try Hashtbl.find nmh k with Not_found -> 0) | _ -> ()) | _ -> ())
       | _ -> ());
      (match stepFast !s with
       | Some s' -> s := s'; incr i; if lempty s' then incr visits
       | None ->
         atomic "stop.bin" (fun oc -> Marshal.to_channel oc (!i, !s) []);
         atomic "STOP.txt" (fun oc -> Printf.fprintf oc "engine has no next step after fast step %d\nmode %s\nL (nearest first): %s\nmd5 %s\n"
           !i (mode_s (!s).fs_mode) (String.concat " " (List.map tok_s (takes 40 (toks_of_runs (!s).fs_L)))) (digest !s));
         save !i !s; print_endline "STOP"; raise Exit);
      (match !pend with
       | Some (pi, ps) when !i = pi + replay_len -> save pi ps; pend := None; last := Unix.gettimeofday ()
       | _ -> ());
      if !i land 16383 = 0 && !pend = None && Unix.gettimeofday () -. !last > every then pend := Some (!i, !s)
    done; save !i !s; print_endline "TARGET REACHED" with Exit -> ())
