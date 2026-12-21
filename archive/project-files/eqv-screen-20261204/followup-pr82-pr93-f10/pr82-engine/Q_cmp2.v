From BusyCoq Require Import PD OD2.
Require Import List NArith Bool.
Import ListNotations.
Set Printing Width 250. Set Printing Depth 100000.
Definition iterP (m:N) (o:option PD.M244.FastState) := N.iter m (fun o => match o with Some s => PD.M244.stepFast s | None => None end) o.
Definition Pfin := Eval vm_compute in iterP (2160350 - 4)%N (Some PD.M244.initFastB).
(* convert P state to O-representation via printing-equivalence: same Runs type? different modules -> compare structurally via projection *)
Fixpoint swP (w:PD.M244.SymWord) : OD2.MO.SymWord := match w with
 | PD.M244.SW_raw l => OD2.MO.SW_raw l | PD.M244.SW_D n => OD2.MO.SW_D n | PD.M244.SW_S n => OD2.MO.SW_S n | PD.M244.SW_PL n => OD2.MO.SW_PL n end.
Definition runsP (xs:PD.M244.Runs) : OD2.MO.Runs := map (fun '(w,k) => (swP w, k)) xs.
Definition rtP (rt:PD.M244.RTape) : OD2.MO.RTape := OD2.MO.MkRTape (runsP (PD.M244.r_raw rt)) (PD.M244.d_front rt) (PD.M244.d_back rt) (runsP (PD.M244.r_tail rt)).
Definition modeP (m:PD.M244.FMode) : OD2.MO.FMode := match m with PD.M244.MR => OD2.MO.MR | PD.M244.ML => OD2.MO.ML | PD.M244.MJ => OD2.MO.MJ | PD.M244.RAW q d => OD2.MO.RAW q d end.
Definition target := match Pfin with Some s => Some (runsP (PD.M244.fs_L s), OD2.MO.normRTape (rtP (PD.M244.normRTape (PD.M244.fs_R s))), modeP (PD.M244.fs_mode s)) | None => None end.
Eval vm_compute in (match Pfin with Some s => Some (PD.M244.fs_mode s) | None => None end).
Fixpoint sw_eqb (a b:OD2.MO.SymWord) := OD2.MO.sw_beq a b.
Fixpoint runs_eqb (a b:OD2.MO.Runs) : bool := match a,b with [],[] => true | (w,k)::a',(v,m)::b' => OD2.MO.sw_beq w v && N.eqb k m && runs_eqb a' b' | _,_ => false end.
Fixpoint dig_eqb (a b:list (N*N)) : bool := match a,b with [],[] => true | (x,y)::a',(u,v)::b' => N.eqb x u && N.eqb y v && dig_eqb a' b' | _,_ => false end.
Definition rt_eqb (a b:OD2.MO.RTape) := runs_eqb (OD2.MO.r_raw a) (OD2.MO.r_raw b) && dig_eqb (OD2.MO.d_front a) (OD2.MO.d_front b) && dig_eqb (OD2.MO.d_back a) (OD2.MO.d_back b) && runs_eqb (OD2.MO.r_tail a) (OD2.MO.r_tail b).
Definition wlenO (w:OD2.MO.SymWord) : N := match w with
 | OD2.MO.SW_raw l => N.of_nat (length l) | OD2.MO.SW_D n => 2*n+3 | OD2.MO.SW_S n => 2*n+3 | OD2.MO.SW_PL n => 2*(n+4)+2*n+6 end.
Fixpoint rlenO (xs:OD2.MO.Runs) : N := match xs with [] => 0 | (w,k)::t => wlenO w * k + rlenO t end.
Fixpoint dlen (xs:list (N*N)) : N := match xs with [] => 0 | (n,k)::t => (2*n+3)*k + dlen t end.
Definition tlenO (s:OD2.MO.FastState) : N := let rt := OD2.MO.fs_R s in rlenO (OD2.MO.fs_L s) + rlenO (OD2.MO.r_raw rt) + dlen (OD2.MO.d_front rt) + dlen (OD2.MO.d_back rt) + rlenO (OD2.MO.r_tail rt).
Definition tgtL := match target with Some (l,_,_) => rlenO l | None => 0%N end.
Definition tgtT := match target with Some (l,r,m) => tlenO (OD2.MO.MkFastState l r m) | None => 0%N end.
Eval vm_compute in (tgtL, tgtT).
Definition is_tgt (s:OD2.MO.FastState) := N.eqb (rlenO (OD2.MO.fs_L s)) tgtL && N.eqb (tlenO s) tgtT.
Fixpoint findO (fuel:nat) (j:N) (s:OD2.MO.FastState) : option (N * OD2.MO.FastState) :=
  match fuel with O => None | S f => if is_tgt s then Some (j,s) else match OD2.MO.stepFast s with Some s' => findO f (j+1)%N s' | None => None end end.
Definition found := Eval vm_compute in findO 3000000 0 OD2.MO.initFastB.
Eval vm_compute in (match found with Some (j,_) => Some j | None => None end).
Fixpoint trailO (n:nat) (s:OD2.MO.FastState) acc := match n with O => rev acc | S n' => match OD2.MO.stepFast s with Some s' => trailO n' s' ((OD2.MO.fs_mode s', firstn 6 (OD2.MO.fs_L s'), firstn 3 (OD2.MO.r_raw (OD2.MO.fs_R s')))::acc) | None => rev (( OD2.MO.MR, [], [])::acc) end end.
Eval vm_compute in (match target with Some (l,r,m) => Some (m, firstn 8 l, firstn 3 (OD2.MO.r_raw r)) | None => None end).
Eval vm_compute in (match found with Some (_,s) => Some (OD2.MO.fs_mode s, firstn 8 (OD2.MO.fs_L s), firstn 3 (OD2.MO.r_raw (OD2.MO.normRTape (OD2.MO.fs_R s)))) | None => None end).
Eval vm_compute in (match found with Some (_,s) => trailO 40 s [] | None => [] end).
