From BusyCoq Require Import Individual62 OD3.
Require Import List NArith.
Import ListNotations.
Import OD3.MO3.
Set Printing Width 100000.
Fixpoint rflat (xs:Runs) : list Sym := match xs with [] => [] | (w,k)::t => concat (repeat (sw_toList w) (N.to_nat k)) ++ rflat t end.
Fixpoint dflat (xs:Digits) : list Sym := match xs with [] => [] | (n,k)::t => concat (repeat (D_word (N.to_nat n)) (N.to_nat k)) ++ dflat t end.
Definition rtflat (rt:RTape) : list Sym := rflat (r_raw rt) ++ dflat (d_front rt) ++ dflat (rev (d_back rt)) ++ rflat (r_tail rt).
Fixpoint runk (k:nat) (s:FastState) : option FastState := match k with O => Some s | S k' => match stepFast s with Some s' => runk k' s' | None => None end end.
Definition init93 : FastState := MkFastState [] (MkRTape [] [] [] []) (RAW B R).
Definition show (k:nat) := match runk k init93 with Some s => Some (fs_mode s, rflat (fs_L s), rtflat (fs_R s)) | None => None end.
Eval vm_compute in show 50.
Eval vm_compute in show 200.
Eval vm_compute in show 400.
Eval vm_compute in show 700.
