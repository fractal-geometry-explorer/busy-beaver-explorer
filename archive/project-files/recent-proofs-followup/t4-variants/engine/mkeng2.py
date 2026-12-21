"""mkeng.py engine93.v OUT.v SRC_TABLE : PR 93 engine definitions (unpatched T3 macro rules) with raw steps from SRC_TABLE."""
import sys
src=open(sys.argv[1]).read()
T3=sys.argv[4] if len(sys.argv)>4 else "\"1RB1RA_1LC0RD_1LD1LB_1RA0LE_0LB0LF_0LB---\""
assert src.count(T3)==1
src=src.replace(T3,'"%s"'%sys.argv[3])
a='(TM_from_str "%s").\n'%sys.argv[3]
assert src.count(a)==1
src=src.replace(a,a+'Local Notation "c -->* c\'" := (c -[ src_tm ]->* c\') (at level 40).\n',1)
hdr='''From BusyCoq Require Import Individual62.
Require Import List PeanoNat NArith PArith ZifyNat Lia String.
Import ListNotations.
Open Scope list_scope.
Open Scope sym_scope.
'''
inf='Local Infix "/" := Nat.div : nat_scope.\nLocal Infix "mod" := Nat.modulo (at level 40, no associativity) : nat_scope.\n'
extra=open(sys.argv[5] if len(sys.argv)>5 else 'extra.v').read()
open(sys.argv[2],'w').write(hdr+'\nModule T4C.\n'+inf+src+'\n'+extra+'\nEnd T4C.\n')
