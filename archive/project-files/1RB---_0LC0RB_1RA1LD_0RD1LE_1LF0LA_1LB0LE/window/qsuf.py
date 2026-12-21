import sys,random; QS=sys.argv[:]; sys.argv=['x','1','0']; sys.path.insert(0,'.')
exec(open('/tmp/w/fracv.py').read().split('random.seed(int(FV[1]))')[0])
I1=Is[0]; TAIL=list('baaaaaaa')
random.seed(int(QS[1])); st={}; ex={}
for _ in range(int(QS[2])):
    mode=random.random()
    if mode<0.3:
        k=random.randint(8,40); F=['D']*k+[random.choice('ab') for _ in range(k)]+TAIL
    else:
        F=[]; w=-16; L=random.randint(10,150); pD=random.choice([0.45,0.5,0.55])
        while len(F)<L or w!=0:
            t='D' if (w>=1 or random.random()<pD) else random.choice('ab')
            F.append(t); w+= -1 if t=='D' else 1
            if len(F)>4*L: break
        if w!=0: continue
        F=F+TAIL
    # F must go from -8: adjust by prefix check
    if not okf(F) or Sof(Pt+F)>9: st['skip']=st.get('skip',0)+1; continue
    out=toks(epoch(P+''.join(T[c] for c in ''.join(F)+I1)))
    r=('inv' if inv(out) else 'NOTINV')+(' Q' if ''.join(out[-25:])==''.join(TAIL)+I1 else ' noQ')
    st[r]=st.get(r,0)+1; ex.setdefault(r,''.join(F))
print(st); print({k:v[:60] for k,v in ex.items()})
