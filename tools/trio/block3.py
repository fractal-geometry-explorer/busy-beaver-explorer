"""Write the generated visit lemmas of tools/trio/lean/Block3.lean (the part between "The visit lemmas" and "Phases").

usage: python3 tools/trio/block3.py > /tmp/part.lean
The table is the common table of the trio (FullBlock.lean, trans); the tape Z behind the block is left open: each entry
into it is assumed to come back in state B one cell to the left."""
T={('A',0):(1,1,'B'),('A',1):(1,1,'F'),('B',0):(1,-1,'C'),('B',1):(0,-1,'B'),('C',0):(1,1,'E'),('C',1):(1,-1,'D'),
('D',0):(1,1,'E'),('D',1):(0,-1,'B'),('E',0):(1,1,'A'),('E',1):(0,1,'E'),('F',1):(0,1,'C')}
ZD={0:'0011',1:'0001',2:'0111'}
def bc(v): return [int(c) for c in ''.join(ZD[(v//3**i)%3] for i in range(4))]
def isb(t):
    for v in range(81):
        if t==bc(v): return v
def sim(cells,s):
    t=list(cells); segs=[]; n=0; p=0
    while True:
        a,d,s=T[(s,t[p])]; t[p]=a; p+=d; n+=1
        if p==16: segs.append((n,list(t),'Z',s)); n=0; p=15; s='B'
        elif p<0: segs.append((n,list(t),'L',s)); return segs,t
def b(l): return 'bits ['+','.join(map(str,l))+']'
def rv(l): return list(reversed(l))
def tx(t,Z):
    v=isb(t)
    return f'zb {v} {Z}' if v is not None else f'app ({b(t)}) {Z}'
out=[]
def lemma(name,state,cin):
    segs,t=sim(cin,state)
    zs=[sg[3] for sg in segs if sg[2]=='Z']; assert segs[-1][3]=='B'
    r=len(zs)
    imp='{'+' '.join(f'Z{i}' for i in range(r+1))+' : Tape}'+(' {'+' '.join(f'j{i+1}' for i in range(r))+' : Nat}' if r else '')
    hyps=' '.join(f'(h{i+1} : AnsB .{zs[i]} Z{i} Z{i+1} j{i+1})' for i in range(r))
    tot=' + '.join(str(segs[0][0]) if i==0 else f'j{i} + {segs[i][0]}' for i in range(len(segs)))
    L=[f'theorem {name} {imp} {hyps} :',f'    AnsB .{state} ({tx(cin,"Z0")}) ({tx(t,f"Z{r}")}) ({tot}) := by','  intro L']
    chain=None
    for i,(n,cells,kind,s) in enumerate(segs):
        src=f'⟨L, {tx(cin,"Z0")}, .{state}⟩' if i==0 else f'(onL (app ({b(rv(segs[i-1][1]))}) L) Z{i} .B)'
        dst=f'some ⟨app ({b(rv(cells))}) L, Z{i}, .{s}⟩' if kind=='Z' else f'some (onL L ({tx(cells,f"Z{r}")}) .B)'
        L.append(f'  have s{i} : steps {n} {src} = {dst} := rfl')
        chain=f's{i}' if chain is None else f'steps_seq trans ({chain}) s{i}'
        if kind=='Z': chain=f'steps_seq trans ({chain}) (h{i+1} _)'
    L.append(f'  exact {chain}')
    out.append('\n'.join(L)+'\n'); return t,zs
for v in range(81):
    t,zs=lemma(f'zinc{v}','E',bc(v)); assert isb(t)==(v+1)%81 and zs==(['E'] if v==80 else [])
t,zs=lemma('zpassC','C',bc(0)); assert isb(t)==0 and zs==['C']
W={}
done={}
for u in range(1,81):
    c=bc(u); names=[]; ws=[]
    while isb(c)!=0:
        key=tuple(c)
        if key not in done:
            nm=f'zw{len(done)}'; t,zs=lemma(nm,'C',c); done[key]=(nm,t,zs)
        nm,t,zs=done[key]; names.append((nm,len(zs))); ws+=zs; c=t
    W[u]=(ws,names)
D=['def W3 : Nat → List St']
for u in range(1,81):
    if W[u][0]: D.append(f'  | {u} => [{", ".join("."+s for s in W[u][0])}]')
D.append('  | _ => []\n'); D.append('def f3 : Nat → Nat')
for u in range(1,81): D.append(f'  | {u} => {len(W[u][1])}')
D.append('  | _ => 0\n')
for u in range(1,81):
    ws,names=W[u]
    L=[f"theorem zwipeAll{u} {{Z Z' : Tape}} (h : ZAns (W3 {u}) Z Z') :",
       f"    ZAns [{', '.join(['.C']*len(names))}] (zb {u} Z) (zb 0 Z') := by"]
    for i in range(len(ws)): L.append(f'  obtain ⟨_, _, h{i+1}, h⟩ := zans_cons h')
    L.append('  cases zans_nil h')
    chain='ZAns.nil _'; parts=[]; k=1
    for nm,r in names: parts.append(f'{nm} '+' '.join(f'h{k+i}' for i in range(r))); k+=r
    for p in reversed(parts): chain=f'ZAns.cons ({p}) ({chain})'
    L.append(f'  exact {chain}'); D.append('\n'.join(L)+'\n')
L=["theorem zwipe (u : Nat) (hu : u < 81) {Z Z' : Tape} (h : ZAns (W3 u) Z Z') :",
   "    ZAns (List.replicate (f3 u) .C) (zb u Z) (zb 0 Z') :=",'  match u, hu, h with','  | 0, _, h => by cases zans_nil h; exact ZAns.nil _']
for u in range(1,81): L.append(f'  | {u}, _, h => zwipeAll{u} h')
L.append('  | n + 81, hu, _ => absurd hu (by omega)\n'); D.append('\n'.join(L))
L=['theorem zinc (v : Nat) (hv : v < 80) (Z : Tape) : ∃ j, AnsB .E (zb v Z) (zb (v + 1) Z) j :=','  match v, hv with']
for v in range(80): L.append(f'  | {v}, _ => ⟨_, zinc{v}⟩')
L.append('  | n + 80, hv => absurd hv (by omega)\n'); D.append('\n'.join(L))
print('\n'.join(out)); print(); print('\n'.join(D))
