import collections,sys
exec(open('an3.py').read().split('traces=')[0])
traces=collections.defaultdict(list)
for f in sys.argv[1:]:
  for l in open(f):
    p=l.strip().split(';'); traces[p[0]].append(p)
st=collections.defaultdict(dict)
def upd(d,k,x,ex):
    if k not in d or x<d[k][0]: d[k]=(x,ex)
def feats(c):
    w,v,B,K=c['w'],c['v'],c['B'],c['K']; m=c['ms']; F={}
    F['2^(B+1)-(w+2v)']=2**(B+1)-(w+2*v); F['B-K']=B-K
    if m:
        e1=m[0][3]; F['B-e1']=B-e1; F['w+2v-2^(e1+1)']=w+2*v-2**(e1+1); F['2^(B+1)-T']=2**(B+1)-(w+2*v+2**(e1+1)); F['K-e1']=K-e1
    if len(m)>1:
        e2=m[1][3]; F['B-e2']=B-e2; F['w+2v-2^(e2+1)']=w+2*v-2**(e2+1); F['e2-e1']=e2-e1;F['K-e2']=K-e2
    return F
for t,ps in traces.items():
    for p in ps:
        if p[1] in('END','FAIL','LOST'): break
        c0=parse(p[2])
        if p[1] in('AN1','AN2','XANU') and c0['sig']=='0': break
        for c,tag in ((c0,'pre-'+p[1]),(parse(p[3]),'post')):
            for k,x in feats(c).items(): upd(st[(c['sig'],tag)],k,x,(t,p[1]))
for s in sorted(st): print(s,{k:v[0] for k,v in st[s].items()})
