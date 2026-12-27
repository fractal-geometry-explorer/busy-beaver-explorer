"""Write the generated visit lemmas of tools/trio/lean/Digits3.lean (the part between "The visit lemmas" and "Phases").

usage: python3 tools/trio/digits3.py > /tmp/part.lean
The table is the common table of the trio (FullBlock.lean, trans); the tape Z behind the block is left open: each entry
into it is assumed to come back in state B one cell to the left."""
T={('A',0):(1,1,'B'),('A',1):(1,1,'F'),('B',0):(1,-1,'C'),('B',1):(0,-1,'B'),('C',0):(1,1,'E'),('C',1):(1,-1,'D'),
('D',0):(1,1,'E'),('D',1):(0,-1,'B'),('E',0):(1,1,'A'),('E',1):(0,1,'E'),('F',1):(0,1,'C')}
ND={0:'1001',1:'1000',2:'1011'}
def blkcells(v): return [int(c) for c in ''.join(ND[(v//3**i)%3] for i in range(3))+'1011']
def sim(cells,s,p=0):
    """black-box Z: entering Z returns B at cell 15. returns list of segments"""
    t=list(cells); segs=[]; n=0
    while True:
        a,d,s=T[(s,t[p])]; t[p]=a; p+=d; n+=1
        if p==16:
            segs.append((n,list(t),'Z',s)); n=0; p=15; s='B'
        elif p<0:
            segs.append((n,list(t),'L',s)); return segs,t
def b(l): return 'bits ['+','.join(map(str,l))+']'
def rv(l): return list(reversed(l))
out=[]; H=[]
def visit_lemma(name,state,cin,cin_expr,cout_expr_fn):
    segs,t=sim(cin,state)
    zs=[sg[3] for sg in segs if sg[2]=='Z']
    assert segs[-1][3]=='C',(name,segs[-1])
    r=len(zs)
    hyps=' '.join(f'(h{i+1} : AnsB .{zs[i]} Z{i} Z{i+1} j{i+1})' for i in range(r))
    imp='{'+' '.join(f'Z{i}' for i in range(r+1))+(' '+' '.join(f'j{i+1}' for i in range(r)) if r else '')+' : _}'
    imp='{'+' '.join(f'Z{i}' for i in range(r+1))+' : Tape}'+(' {'+' '.join(f'j{i+1}' for i in range(r))+' : Nat}' if r else '')
    tot=' + '.join(str(segs[0][0]) if i==0 else f'j{i} + {segs[i][0]}' for i in range(len(segs)))
    L=[f'theorem {name} {imp} {hyps} :',f'    Ans .{state} ({cin_expr("Z0")}) ({cout_expr_fn(t, f"Z{r}")}) ({tot}) := by','  intro L']
    chain=None
    for i,(n,cells,kind,s) in enumerate(segs):
        src = f'⟨L, {cin_expr("Z0")}, .{state}⟩' if i==0 else f'(onL (app ({b(rv(segs[i-1][1]))}) L) Z{i} .B)'
        if kind=='Z': dst=f'some ⟨app ({b(rv(cells))}) L, Z{i}, .{s}⟩'
        else: dst=f'some (onL L ({cout_expr_fn(cells, f"Z{r}")}) .C)'
        L.append(f'  have s{i} : steps {n} {src} = {dst} := rfl')
        chain = f's{i}' if chain is None else f'steps_seq trans ({chain}) s{i}'
        if kind=='Z': chain=f'steps_seq trans ({chain}) (h{i+1} _)'
    L.append(f'  exact {chain}')
    out.append('\n'.join(L)+'\n')
    return t,zs
def isblk(t):
    for v in range(27):
        if t==blkcells(v): return v
    return None
def tapeexpr(t,Z):
    v=isblk(t)
    return f'blk {v} {Z}' if v is not None else f'app ({b(t)}) {Z}'
# E visits
for v in range(27):
    t,zs=visit_lemma(f'incE{v}','E',blkcells(v),lambda Z,v=v:f'blk {v} {Z}',tapeexpr)
    assert isblk(t)==(v+1)%27 and zs==(['C'] if v==26 else []),(v,zs)
# F visits: zero pass and wipes
W={};F={}
t,zs=visit_lemma('passF','F',blkcells(0),lambda Z:'blk 0 '+Z,tapeexpr); assert zs==['E','E'] and isblk(t)==0
for u in range(1,27):
    cells=blkcells(u); k=0; ws=[]; names=[]
    while isblk(cells)!=0:
        cin=cells
        t,zs=visit_lemma(f'wipe{u}_{k}','F',cin,lambda Z,c=cin:tapeexpr(c,Z),tapeexpr)
        names.append((f'wipe{u}_{k}',len(zs))); ws+=zs; cells=t; k+=1
        assert k<8
    W[u]=(ws,names)




# ---- dispatchers
D=[]
D.append('def W : Nat → List St')
for u in range(1,27):
    if W[u][0]: D.append(f'  | {u} => [{", ".join("."+s for s in W[u][0])}]')
D.append('  | _ => []\n')
D.append('def f : Nat → Nat')
for u in range(1,27): D.append(f'  | {u} => {len(W[u][1])}')
D.append('  | _ => 0\n')
for u in range(1,27):
    ws,names=W[u]
    L=[f'theorem wipeAll{u} {{Z Z\' : Tape}} (h : ZAns (W {u}) Z Z\') : Answers .F (f {u}) (blk {u} Z) (blk 0 Z\') := by']
    for i in range(len(ws)): L.append(f'  obtain ⟨_, _, h{i+1}, h⟩ := zans_cons h')
    L.append('  cases zans_nil h')
    chain='Answers.zero _'; idx=len(ws)
    parts=[]; k=1
    for nm,r in names:
        parts.append(f'{nm} '+' '.join(f'h{k+i}' for i in range(r))); k+=r
    for p in reversed(parts): chain=f'Answers.succ ({p}) ({chain})'
    L.append(f'  exact {chain}')
    D.append('\n'.join(L)+'\n')
L=['theorem wipe (u : Nat) (hu : u < 27) {Z Z\' : Tape} (h : ZAns (W u) Z Z\') : Answers .F (f u) (blk u Z) (blk 0 Z\') :=',
   '  match u, hu, h with','  | 0, _, h => by cases zans_nil h; exact Answers.zero _']
for u in range(1,27): L.append(f'  | {u}, _, h => wipeAll{u} h')
L.append('  | n + 27, hu, _ => absurd hu (by omega)\n')
D.append('\n'.join(L))
L=['theorem incE (v : Nat) (hv : v < 26) (Z : Tape) : ∃ j, Ans .E (blk v Z) (blk (v + 1) Z) j :=','  match v, hv with']
for v in range(26): L.append(f'  | {v}, _ => ⟨_, incE{v}⟩')
L.append('  | n + 26, hv => absurd hv (by omega)\n')
D.append('\n'.join(L))
print('\n'.join(out)); print(); print('\n'.join(D))
