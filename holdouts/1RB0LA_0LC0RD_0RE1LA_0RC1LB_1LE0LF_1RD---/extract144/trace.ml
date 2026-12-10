open S144
let z = Big_int_Z.big_int_of_int
let ( +! ) = Big_int_Z.add_big_int
let ( *! ) = Big_int_Z.mult_big_int
let icells it = match it with
  | Ia1 -> z 3 | Ic0 -> z 3 | Ic1 -> z 4
  | Iz k -> z 2 +! (z 2 *! k)
  | It0 d -> z 4 +! d | It1 d -> z 4 +! d | It2 d -> z 5 +! d
let lcells l = List.fold_left (fun a it -> a +! icells it) (z 0) l
let pcells (MkPref (es, _)) = List.fold_left (fun a (PE (u, v, _, _)) -> a +! z 10 +! (z 2 *! (u +! v))) (z 0) es
let mname m = match m with M0->"M0"|M1->"M1"|M2->"M2"|M3->"M3"|M4->"M4"|M5->"M5"|M6->"M6"|MHalt5 _->"H5"|MHalt6 _->"H6"
let () =
  let every = int_of_string Sys.argv.(1) in
  let s = ref BInit0 and i = ref 0 in
  while not (is_halt_bstate !s) do
    s := stepB !s; incr i;
    if !i mod every = 0 || is_halt_bstate !s then
      match !s with
      | BSt (m, l, r, (MkPref (es, _) as pf)) ->
        Printf.printf "%d %s l=%d r=%d pref=%d lcells=%s pcells=%s rcells=%s\n%!" !i (mname m) (List.length l) (List.length r) (List.length es)
          (Big_int_Z.string_of_big_int (lcells l)) (Big_int_Z.string_of_big_int (pcells pf)) (Big_int_Z.string_of_big_int (lcells r))
      | BHalt -> Printf.printf "%d BHalt\n%!" !i
      | BInit0 -> ()
  done;
  Printf.printf "halt after %d stepB\n" !i
