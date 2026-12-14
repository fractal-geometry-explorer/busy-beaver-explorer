# emit Coq: every round law as a segRLs fact (non-end) or sideRLs fact (end), checked by small/edge
import sys
from model import *
ws=[l.split()[1] for l in open('kw.txt')]
Z=tok(ws[0][4:])
for r in range(int(__import__('sys').argv[1])):
  Z=applyP(Z); Z=tok(''.join(Z).rstrip('0'))
laws=dict((k,v) for k,v in memo.items() if v is not None)
for t,ops in [('1110',['V','V']),('01110',['V']),('000',[]),('010',['V'])]:
  laws.setdefault(('V',(t,),False),([ {'000':'010','010':'000'}.get(t,t) ],ops,1))
def cl(s): return '['+';'.join(s)+']' if s else '[]'
H={'V':'cV','P':'cP'}
out=[]
names={}
for i,(k,v) in enumerate(sorted(laws.items(),key=lambda kv:(kv[0][2],kv[0][0],kv[0][1]))):
  op,toks,end=k; o,ops,n=v
  IN=''.join(toks); OUT=''.join(o)
  nm=('%s_%s%s'%(op,'_'.join(toks),'_end' if end else ''))
  desc='%s(%s%s) = %s %s'%(op,' '.join(toks),' |end' if end else ' X',' '.join(o),' '.join(reversed(ops))+(' X' if not end else ''))
  if end:
    out.append('(* %s *)\nLemma %s : sideRLs tm [%s] (%s *> 0inf) (%s *> 0inf).\nProof. edge. Qed.'%(desc,nm,H[op],cl(IN),cl(OUT.rstrip('0'))))
  else:
    out.append('(* %s *)\nLemma %s : segRLs tm [%s] %s %s %s.\nProof. small. Qed.'%(desc,nm,H[op],cl([H[x] for x in ops]),cl(IN),cl(OUT)))
print(len(laws),file=__import__('sys').stderr)
hdr='''(* Round laws of 1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_---1RE.
   Two call kinds into a right half-tape X, both returning in C on the
   cell left of X:  V enters X in A;  P enters X in C with 110 on its left
   (an A-call on 110 X).  Each law says what one call does to a word
   prefix and which calls it forwards to the rest, in order. *)
From BusyCoq Require Import Individual62 Longitudinal.
Require Import String List.
Open Scope list.
Module BinDblRound.
Definition tm := Eval compute in (TM_from_str "1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_---1RE").
Notation hR := (A,@nil Sym).
Notation hQ := (C,[0;1;1]).
Notation hL := (C,@nil Sym).
Notation cV := (hR,hL).
Notation cP := (hQ,hL).
Ltac small := apply BoundedConfig.segRLs_c_spec with (T:=200); vm_compute; reflexivity.
Ltac edge := eapply sideRLs_c_spec with (T:=400); [vm_compute; reflexivity|st; reflexivity].
'''
footer='''
(* The round: the configuration K Z (head in C on the 0 left of 1110 Z,
   all zeros further left) comes back as K Z' after one P-call on Z.
   So the machine runs forever if every reachable word admits a P-call. *)
Definition K Z := 0inf {{C}}> [0;1;1;1;0] *> Z.
Lemma round Z Z' : sideRLs tm [cP] Z Z' -> K Z -[tm]->+ K Z'.
Proof. intro H; unfold K; er. follow100 (sideRLs_1 _ _ _ _ _ H). cbn[to_DH_config]; er. Qed.
'''
open(sys.argv[2] if len(sys.argv)>2 else 'BinDblRound.v','w').write(hdr+'\n'.join(out)+'\n'+footer+'End BinDblRound.\n')
