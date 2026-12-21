import collections,sys
def parse(s):
    f=s.split(',')
    w,B,v,K,kn,a,nm=map(int,f[:7]); ms=[tuple(map(int,x.split(':'))) for x in f[7].split('|')] if f[7] else []
    ms=[(p,r,g,p+g//3) for p,r,g in ms]
    return dict(w=w,B=B,v=v,K=K,kn=kn,a=a,nm=nm,ms=ms,sig='|'.join(str(r) for _,r,_,_ in ms) or '-')
traces=collections.defaultdict(list)
for l in open(sys.argv[1]):
    p=l.strip().split(';'); traces[p[0]].append(p)
st=collections.defaultdict(lambda: collections.defaultdict(lambda: None))
def upd(d,k,x,f=min):
    d[k]=x if d[k] is None else f(d[k],x)
cut=0; lostafter=0
for t,ps in traces.items():
    for p in ps:
        if p[1] in('END','FAIL'): break
        if p[1]=='LOST': lostafter+=1; print('LOST w/o AN0',t); break
        c0=parse(p[2])
        if p[1] in('AN1','AN2','XANU') and c0['sig']=='0': cut+=1; break
        for c in (parse(p[3]),):
            d=st[c['sig']]; w,v,B,K=c['w'],c['v'],c['B'],c['K']
            upd(d,'n',1,lambda a,b:a+b); upd(d,'B-K',B-K); upd(d,'K-B',K-B)
            if c['ms']:
                e1=c['ms'][0][3]; assert e1==c['kn']
                upd(d,'B-e1',B-e1); upd(d,'w+2v-2^(e1+1)',w+2*v-2**(e1+1))
                upd(d,'K-e1',K-e1)
            if len(c['ms'])>1:
                e2=c['ms'][1][3]; s2=c['ms'][1][0]
                upd(d,'e2-e1',e2-e1); upd(d,'s2-e1',s2-e1); upd(d,'B-e2',B-e2); upd(d,'K-e2',K-e2); upd(d,'K-e2 max',K-e2,max)
                upd(d,'w+2v-2^(e2+1)',w+2*v-2**(e2+1)); upd(d,'w+2v-2^(e2+2)',w+2*v-2**(e2+2)); upd(d,'w+2v-2^(e2+3)',w+2*v-2**(e2+3))
print('cut',cut)
for s,d in st.items(): print(s,dict(d))
