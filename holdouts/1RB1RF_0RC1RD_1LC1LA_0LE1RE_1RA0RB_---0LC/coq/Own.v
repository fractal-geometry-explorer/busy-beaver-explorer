(* Our own statement of the machine: own table, a tape Z -> bool, own step function. transfer: busycoq's "never halts" implies ours. *)
From Coq Require Import ZArith Lia Streams Bool String.
From BusyCoq Require Import Individual62.
Local Open Scope Z_scope.
Module Own.
Inductive st := a | b | c | d | e | f.
(* (written, right?, next) ; None = halt *)
Definition table (q:st) (s:bool) : option (bool*bool*st) :=
 match q,s with
 | a,false => Some (true,true,b)   | a,true => Some (true,true,f)
 | b,false => Some (false,true,c)  | b,true => Some (true,true,d)
 | c,false => Some (true,false,c)  | c,true => Some (true,false,a)
 | d,false => Some (false,false,e) | d,true => Some (true,true,e)
 | e,false => Some (true,true,a)   | e,true => Some (false,true,b)
 | f,false => None                 | f,true => Some (false,false,c)
 end.
Record cfg := mk { state : st; head : Z; tape : Z -> bool }.
Definition next (x:cfg) : option cfg :=
 match table (state x) (tape x (head x)) with
 | None => None
 | Some (w,r,q) => Some (mk q (if r then head x + 1 else head x - 1) (fun i => if i =? head x then w else tape x i))
 end.
Definition start := mk a 0 (fun _ => false).
Fixpoint run (n:nat) (x:cfg) : option cfg := match n with O => Some x | S m => match run m x with Some y => next y | None => None end end.
End Own.
Import Own.
Definition tm := TM_from_str "1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC"%string.
Definition qs (q:st) : Q := match q with a=>A|b=>B|c=>C|d=>D|e=>E|f=>F end.
Definition sy (s:bool) : Sym := if s then S1 else S0.
Definition sim (x:cfg) (y:Q*(Stream Sym*Sym*Stream Sym)) : Prop :=
 let '(q,(l,m,r)) := y in q = qs (state x) /\ m = sy (tape x (head x)) /\
 (forall n, Str_nth n l = sy (tape x (head x - 1 - Z.of_nat n))) /\ (forall n, Str_nth n r = sy (tape x (head x + 1 + Z.of_nat n))).
Lemma nth0 (s:Stream Sym) : hd s = Str_nth 0 s. Proof. reflexivity. Qed.
Lemma nthS (s:Stream Sym) n : Str_nth n (tl s) = Str_nth (S n) s. Proof. reflexivity. Qed.
Lemma eqf i j : i<>j -> (i =? j) = false. Proof. apply Z.eqb_neq. Qed.
Lemma sim_step x y : sim x y ->
 match next x with Some x' => exists y', step tm y y' /\ sim x' y' | None => halted tm y end.
Proof.
 destruct y as [q [[l m] r]], x as [q0 h t]. unfold sim, next; cbn [state head tape].
 intros (-> & -> & HL & HR).
 assert (T: tm (qs q0, sy (t h)) = match table q0 (t h) with None => None | Some (w,r0,p) => Some (sy w, if r0 then R else L, qs p) end)
  by (destruct q0, (t h); reflexivity).
 destruct (table q0 (t h)) as [[[w r0] p]|]; [|exact T].
 destruct r0; eexists; (split; [first [exact (step_right T)|exact (step_left T)]|]); cbn [move_left move_right state head tape].
 - split; [reflexivity|]. split; [|split].
   + rewrite nth0, HR, eqf by lia. do 2 f_equal; lia.
   + intros [|n].
     * change (sy w = sy (if h + 1 - 1 - 0 =? h then w else t (h + 1 - 1 - 0))). replace (h+1-1-0) with h by lia. now rewrite Z.eqb_refl.
     * change (Str_nth n l = sy (if h + 1 - 1 - Z.of_nat (S n) =? h then w else t (h + 1 - 1 - Z.of_nat (S n)))). rewrite eqf, HL by lia. do 2 f_equal; lia.
   + intro n. rewrite nthS, HR, eqf by lia. do 2 f_equal; lia.
 - split; [reflexivity|]. split; [|split].
   + rewrite nth0, HL, eqf by lia. do 2 f_equal; lia.
   + intro n. rewrite nthS, HL, eqf by lia. do 2 f_equal; lia.
   + intros [|n].
     * change (sy w = sy (if h - 1 + 1 + 0 =? h then w else t (h - 1 + 1 + 0))). replace (h-1+1+0) with h by lia. now rewrite Z.eqb_refl.
     * change (Str_nth n r = sy (if h - 1 + 1 + Z.of_nat (S n) =? h then w else t (h - 1 + 1 + Z.of_nat (S n)))). rewrite eqf, HR by lia. do 2 f_equal; lia.
Qed.
Lemma const_nth (s:Sym) n : Str_nth n (const s) = s.
Proof. induction n; [reflexivity|exact IHn]. Qed.
Lemma sim_start : sim start c0.
Proof. unfold sim, start, c0, tape0. cbn [state head tape]. repeat split; intro n; apply const_nth. Qed.
Theorem transfer : ~ halts tm c0 -> forall n, run n start <> None.
Proof.
 intros NH n.
 enough (H: exists x y, run n start = Some x /\ multistep tm n c0 y /\ sim x y) by (destruct H as (x & y & -> & _); discriminate).
 induction n as [|n (x & y & E & M & S)].
 - exists start, c0. split; [reflexivity|]. split; [constructor|exact sim_start].
 - pose proof (sim_step x y S) as H. cbn [run]. rewrite E. destruct (next x) as [x'|].
   + destruct H as (y' & T & S'). exists x', y'. split; [reflexivity|]. split; [|exact S'].
     replace (Datatypes.S n) with (n+1)%nat by lia. eapply multistep_trans; [exact M|]. econstructor; [exact T|constructor].
   + exfalso. apply NH. exists n, y. split; assumption.
Qed.
Print Assumptions transfer.
