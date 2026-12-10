open S144
let z = Big_int_Z.big_int_of_int
let ( +! ) = Big_int_Z.add_big_int
let ( *! ) = Big_int_Z.mult_big_int
let s_ = Big_int_Z.string_of_big_int
let ic it = match it with
  | Ia1 -> (z 3, z 2) | Ic0 -> (z 3, z 1) | Ic1 -> (z 4, z 1)
  | Iz k -> (z 2 +! (z 2 *! k), k +! z 1)
  | It0 d -> (z 4 +! d, z 3 +! d) | It1 d -> (z 4 +! d, z 2 +! d) | It2 d -> (z 5 +! d, z 1)
let sc l = List.fold_left (fun (c, o) it -> let (c', o') = ic it in (c +! c', o +! o')) (z 0, z 0) l
let pc (MkPref (es, _)) = List.fold_left (fun (c, o) (PE (u, v, _, _)) -> (c +! z 10 +! (z 2 *! (u +! v)), o +! z 6 +! u +! v)) (z 0, z 0) es
let () =
  let s = ref BInit0 and prev = ref BInit0 and i = ref 0 in
  while not (is_halt_bstate !s) do prev := !s; s := stepB !s; incr i done;
  Printf.printf "stepB calls: %d\n" !i;
  match !prev with
  | BSt (m, l, r, pf) ->
    let d = (match m with MHalt5 d | MHalt6 d -> d | _ -> failwith "not a halt mode") in
    let (lc, lo) = sc l and (pcc, po) = pc pf and (rc, ro) = sc r in
    let (MkPref (es, _)) = pf in
    Printf.printf "mode %s d=%s l items=%d r items=%d pref entries=%d\n" (match m with MHalt5 _ -> "MHalt5" | _ -> "MHalt6") (s_ d) (List.length l) (List.length r) (List.length es);
    let ones = z 1 +! d +! lo +! po +! z 1 +! ro in
    let cells = z 1 +! d +! lc +! pcc +! z 2 +! rc in
    Printf.printf "ones on tape at the halting configuration: %s\nencoded cells (left part + right part, incl. some trailing 0s): %s\n" (s_ ones) (s_ cells);
    Printf.printf "left: l=%s pref=%s   right: r=%s\n" (s_ lc) (s_ pcc) (s_ rc);
    List.iteri (fun j (PE (u, v, ds, mr)) -> if j < 5 || j > List.length es - 3 then Printf.printf "  PE %d: u=%s v=%s ds=%s mr=%s\n" j (s_ u) (s_ v) (s_ ds) (s_ mr)) es
  | _ -> print_endline "?"
