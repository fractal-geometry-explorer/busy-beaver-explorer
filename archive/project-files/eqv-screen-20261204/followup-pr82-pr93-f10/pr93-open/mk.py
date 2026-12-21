import re,sys
src=open('/home/user/bb6/verify/P93.v').read()
# 1. split into sentences (top level), respecting comments
out=[];i=0;n=len(src);cur=''
def sentences(s):
    i=0;n=len(s);buf=[];depth=0
    start=0
    while i<n:
        if s.startswith('(*',i):
            d=1;i+=2
            while d and i<n:
                if s.startswith('(*',i): d+=1;i+=2
                elif s.startswith('*)',i): d-=1;i+=2
                else: i+=1
            continue
        if s[i]=='"':
            j=s.index('"',i+1); i=j+1; continue
        if s[i]=='.' and (i+1==n or s[i+1] in ' \n\t') and not s[i-1]=='.':
            buf.append(s[start:i+1]); start=i+1
        i+=1
    buf.append(s[start:])
    return buf
S=sentences(src)
keep=[];skip=False
DROP=('Lemma','Theorem','Corollary','Fact','Remark','Example','Ltac','Tactic','Hint','#[','Arguments','Opaque','Transparent')
for s in S:
    t=re.sub(r'\(\*.*?\*\)','',s,flags=re.S).strip()
    if skip:
        if t in('Qed.','Defined.','Admitted.','Abort.') or t.endswith('Qed.') or t.endswith('Defined.'): skip=False
        continue
    if t.startswith(DROP) or t.startswith('Local Ltac'):
        if t.startswith(('Lemma','Theorem','Corollary','Fact','Remark','Example')): skip=True
        continue
    if t.startswith('Proof'):
        skip=True; continue
    keep.append(s)
txt=''.join(keep)
# 2. engine changes
txt=txt.replace('Definition src_tm','Definition o_tm : TM := Eval compute in (TM_from_str "1LB1RD_1LC0RA_0LD1LB_1LE0LF_0RA1RE_---0LA").\nDefinition src_tm',1)
txt=txt.replace('| RAW (q : Q) (d : dir).','| RAW (q : Q) (d : dir)\n| VA | VB | VC.',1)
txt=txt.replace("  | RAW q L => (runs_denote (fs_L s)) <{{q}} (rt_denote (fs_R s))\n  end.","  | RAW q L => (runs_denote (fs_L s)) <{{q}} (rt_denote (fs_R s))\n  | _ => CfgR (runs_denote (fs_L s)) (rt_denote (fs_R s))\n  end.",1)
extra='''
Definition rawStepO (l : Runs) (rt : RTape) (q : Q) (d : dir) : option FastState :=
  let '(b, l', rt') :=
    match d with
    | L => let '(b, l') := runs_pop l in (b, l', rt)
    | R => let '(b, rt') := popBitRTape rt in (b, l, rt')
    end in
  match o_tm (q, b) with
  | Some (b', L, q') =>
    Some (MkFastState l' (MkRTape (runs_push (SW_raw [b']) 1 (r_raw rt')) (d_front rt') (d_back rt') (r_tail rt')) (RAW q' L))
  | Some (b', R, q') =>
    Some (MkFastState (runs_push (SW_raw [b']) 1 l') rt' (RAW q' R))
  | None => None
  end.
Definition pushRaw (w : list Sym) (rt : RTape) : RTape :=
  MkRTape (runs_push (SW_raw w) 1 (r_raw rt)) (d_front rt) (d_back rt) (r_tail rt).
Definition devirt (l : Runs) (rt : RTape) (q : Q) (d : dir) : option FastState :=
  rawStepO l (pushRaw [1] rt) q d.
'''
i=txt.index('Definition toRawAndStep')
txt=txt[:i]+extra+txt[i:]
txt=txt.replace("  | MR => rawStep l (MkRTape (runs_push (SW_raw [0; 1; 0; 0]) 1 (r_raw rt)) (d_front rt) (d_back rt) (r_tail rt)) A R\n  | ML => rawStep l (MkRTape (runs_push (SW_raw [1]) 1 (r_raw rt)) (d_front rt) (d_back rt) (r_tail rt)) B L\n  | MJ => rawStep l (MkRTape (runs_push (SW_raw [1; 0; 0]) 1 (r_raw rt)) (d_front rt) (d_back rt) (r_tail rt)) C L\n  | RAW q d => rawStep l rt q d\n  end.",
"  | MR => rawStepO l (pushRaw [1; 0; 1; 0; 0] rt) E R\n  | ML => rawStepO l (pushRaw [1; 1] rt) B L\n  | MJ => rawStepO l (pushRaw [1; 1; 0; 0] rt) C L\n  | RAW q d => rawStepO l rt q d\n  | _ => None\n  end.",1)
assert 'pushRaw [1; 0; 1; 0; 0]' in txt
# stepRawA0Scan + stepRaw: replace raw states by virtual
a=txt.index('Definition stepRawA0Scan'); b=txt.index('Definition stepFast')
seg=txt[a:b]
seg=seg.replace('(RAW A R)','VA').replace('(RAW B L)','VB').replace('(RAW C L)','VC')
seg=seg.replace('| None => rawStep l rt A R','| None => devirt l rt E R')
seg=seg.replace('if N.eqb k 0 then rawStep l rt B L','if N.eqb k 0 then devirt l rt B L')
seg=seg.replace('if N.eqb k 0 then rawStep l rt C L','if N.eqb k 0 then devirt l rt C L')
seg=seg.replace('Definition stepRaw (l','Definition stepRawV (l')
seg=seg.replace('  | _, _ => rawStep l rt q d\n  end.','  | _, _ => None\n  end.\nDefinition stepO (l : Runs) (rt : RTape) (q : Q) (d : dir) : option FastState :=\n  match q, d with\n  | E, R => match takeBitsRTape [1] rt with Some rt\' => Some (MkFastState l rt\' VA) | None => rawStepO l rt q d end\n  | B, L => match takeBitsRTape [1] rt with Some rt\' => Some (MkFastState l rt\' VB) | None => rawStepO l rt q d end\n  | C, L => match takeBitsRTape [1] rt with Some rt\' => Some (MkFastState l rt\' VC) | None => rawStepO l rt q d end\n  | _, _ => rawStepO l rt q d\n  end.\n')
txt=txt[:a]+seg+txt[b:]
txt=txt.replace("  | RAW q d => stepRaw l rt q d\n","  | RAW q d => stepO l rt q d\n  | VA => stepRawV l rt A R\n  | VB => stepRawV l rt B L\n  | VC => stepRawV l rt C L\n",1)
txt=txt.replace('Module M489.','Module MO3.').replace('End M489.','End MO3.')
open('/home/user/bb6/verify/OD3.v','w').write(txt)
print(len(txt), txt.count('VA'), txt.count('rawStep l'), txt.count('(RAW A R)'))
