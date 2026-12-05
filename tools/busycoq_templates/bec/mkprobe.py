import itertools,sys
def parse(t): return [[s[0:3],s[3:6]] for s in t.split('_')]
def unparse(tt): return '_'.join(a+b for a,b in tt)
def mirror(t): return t.replace('L','x').replace('R','L').replace('x','R')
def rename(t,p):
    tt=parse(t); new=[None]*6
    for i in range(6):
        new[p[i]]=[(x if x[2]=='-' else x[0]+x[1]+chr(65+p[ord(x[2])-65])) for x in tt[i]]
    return new
def dist(a,b): return sum(1 for i in range(6) for j in range(2) if not(a[i][j][2]=='-' and b[i][j][2]=='-') and a[i][j]!=b[i][j])
N='1LB0LE_1RC1LB_1RD0RC_0LE0RC_1LA1LF_0LA---'
cert='E C B C [0] [1] [1] [] [] [0;1] [0;1] [0] [] [] [0;1;0;0] [1;1;0;1] [1;1;0;1;0;1;0;1] [0;1;0;1;0;0] 1 0 0'
ms={'100684':'1RB0RE_1LC1RD_1LD0LD_0RE0LC_1RA1RF_0RA---','75094':'1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB---','164326':'1RB0RB_0LC0RA_1LE1LD_0LE---_1LF0LC_1RA1LB'}
out=['From BusyCoq Require Import Individual62.','From BusyCoq Require Import BECv1.','Require Import ZArith.','Require Import String.','Set Default Goal Selector "!".']
names=['HL0','HL1','HL2','HL3','HL4','HL5','HR1','HR2','HR3','HE0','HE1','HE2','HE3']
for k,m in ms.items():
    best=None
    for mm in (m,mirror(m)):
        for p in itertools.permutations(range(6)):
            d=dist(rename(mm,p),parse(N))
            if best is None or d<best[0]: best=(d,mm,p)
    d,mm,p=best
    print(k,'dist',d,'mirrored',mm!=m,'perm',p,file=sys.stderr)
    # TM in Coq: mm as is (start A). Cert states are in N's naming; map back: N-state X corresponds to mm-state p^-1(X)
    inv={p[i]:i for i in range(6)}
    toks=cert.split(' ')
    st=[chr(65+inv[ord(s)-65]) for s in toks[:4]]
    c=' '.join(st+toks[4:])
    out.append(f'Definition tm{k} := Eval compute in (TM_from_str "{mm}").')
    out.append(f'Goal ~halts tm{k} c0.\nProof.\n  match constr:(Build_BEC_cert_v1 {c}) with (Build_BEC_cert_v1 ?QL ?QR ?QL\' ?QR\' ?d0 ?d1 ?d1\' ?d ?d\' ?w0 ?w0\' ?w1 ?w ?w\' ?m0 ?m1 ?m2 ?m3 ?a ?k0 ?k1) =>')
    out.append("  apply (nonhalt tm"+k+" QL QR QL' QR' d0 d1 d1' d d' w0 w0' w1 w w' m0 m1 m2 m3 a k0 k1) end.")
    for i,n in enumerate(names):
        tac = 'execute' if n=='HL3' else ('simpl_tape; steps' if n=='HL0' else 'steps')
        out.append(f'  1: first [ timeout 120 solve [ {tac} ]; idtac "{k} {n} proved" | idtac "{k} {n} OPEN"; admit ].')
    out.append(f'  1: idtac "{k} init skipped (concrete run from blank tape)"; admit.')
    out.append(f'  1: first [ reflexivity; idtac "{k} H_a_k0_k1 proved" | idtac "{k} H_a_k0_k1 OPEN"; admit ].')
    out.append('Admitted.')
open(sys.argv[1] if len(sys.argv)>1 else 'ProbeBEC.v','w').write('\n'.join(out)+'\n')
