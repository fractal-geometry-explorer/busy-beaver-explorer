exec(open('gen_exits.py').read().split("todo=[(k,tuple(v))")[0])
DN={'m':'Dm','0':'D0','1':'D1','2':'D2','3':'D3'}
def cl(xs): return '['+';'.join(map(str,xs))+']'
Zs={'Zb0':[1,1,1,0,0]+[1]*10,'Zb1':[0,1,1,1,0,0,0]+[1]*10,'Zb2':[0,1,1,1,0,0]+[1]*10,'Zb3':[0,0,1,1,1,0,0,0]+[1]*10,'Zc1':[1,1,1,0]+[1]*10,'Zc2':[1]*13,'Zc3':[1,1,1,0,0,0]+[1]*10}
out=[]
for zn,Z in Zs.items():
    out.append(f"Definition {zn} : list Sym := {cl(Z)}.")
for zn,Z in Zs.items():
    cases={}
    for e in 'm012':
        o=stable(e,Z).pop()
        if o[0]=='done':
            P=list(o[1]); f=None
            for a in 'm0123':
                for b in 'm0123':
                    if P==[1,0]+Rl[a]+Rl[b]+[1]: f=(a,b)
            cases[e]=('done',f)
        else:
            Zn=[k for k,v in Zs.items() if tuple(v)==o[2]][0]
            cases[e]=('pass',o[1],Zn)
    # group into wrapper lemmas
    groups={}
    for e,c in cases.items():
        if c[0]=='done' and c[1] is None: continue
        if c[0]=='done': key=('done',c[1][0]); val=c[1][1]
        else: key=('pass',c[2]); val=c[1]
        groups.setdefault(key,[]).append((e,val))
    for key,lst in groups.items():
        es=[e for e,_ in lst]
        hyp=' \\/ '.join(f"(e = {DN[e]} /\\ x = {DN[v]})" for e,v in lst)
        if key[0]=='done':
            concl=f"l <* [1] <* Rl x <* Rl {DN[key[1]]} <* [1;0] {{{{C}}}}> [1;1;1;1;1;1] *> r"
            nm=f"X_{zn}_done"
        else:
            concl=f"l <* [1] {{{{SA}}}}> [0] *> Er x *> {key[1]} *> r"
            nm=f"X_{zn}_pass"
        out.append(f"Lemma {nm} e x l r: {hyp} ->\n  l <* dec e {{{{C}}}}> [1;1] *> {zn} *> r -->* {concl}.\nProof.\n  intros H; repeat match goal with H: _ \\/ _ |- _ => destruct H | H: _ /\\ _ |- _ => destruct H end; subst; unfold {zn};\n  first ["+' | '.join(f"exact (Borrow.ex_{zn}_{e} l r)" for e,_ in lst)+"].\nQed.")
open('/tmp/wrap.v','w').write('\n'.join(out)+'\n')
print('\n'.join(out))
