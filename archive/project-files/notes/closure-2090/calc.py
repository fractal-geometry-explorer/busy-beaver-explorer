import pickle, sys
sys.path.insert(0,'.')
from subrun import predict, leaves
L=leaves(80)
ep,ev=pickle.load(open('/tmp/far.pkl','rb'))
# data per epoch
D=[]
for e in range(len(ep)-1):
    st,A=ep[e]; st2=ep[e+1][0]
    rem=2*A+2; ch=[]
    for x in ev:
        kind,s_,a,b,n,k=x
        if kind=='gap' and st<s_<st2 and 0<=rem-n<200: ch.append((rem-n,)+x); rem=n-6*k
    if len(ch)==2:
        (o,_,_,a1,b1,_,_),(o2,_,_,f,bf,_,kf)=ch
        D.append(dict(A=A,o=o,a1=a1,b1=b1,f=f,kf=kf,z=rem,A2=ep[e+1][1]))
def cut(g):
    """K, zeros left, rounds made by leaf K, owed"""
    P=0;k=0
    while P+6*L[k]+6<=g: P+=6*L[k]+10; k+=1
    z=6+((g-4*k)%6); made=(g-P-z)//6
    return k+1,z,made,L[k]-made
def step(s):
    A,o,a1,b1,fprev=s['A'],s['o'],s['a1'],s['b1'],s['fprev']
    g0=2*A+2
    assert o+6*a1+6<=g0
    g1=2*fprev-4
    K,z1,made,owed=cut(g1)
    d1=owed if z1==6 else 0
    f=3*a1+b1+2-d1
    start=o+6*a1+10
    assert start+6*f+6>g0, 'fresh leaf fits'
    z=6+((g0-start)%6); kf=(g0-start-z)//6
    return dict(A=3*A+2,o=z-4,a1=f-kf-(z-4),b1=3*kf+z,fprev=f), dict(f=f,kf=kf,z=z,d1=d1,K=K,z1=z1)
for i in range(len(D)-1):
    d=D[i]; dn=D[i+1]
    if d['A']<120000: continue
    s=dict(A=d['A'],o=d['o'],a1=d['a1'],b1=d['b1'],fprev=None)
    # infer fprev from previous epoch's f
    prev=[x for x in D if x['A2']==d['A']]
    if not prev: continue
    s['fprev']=prev[0]['f']
    try:
        s2,info=step(s)
    except AssertionError as ex:
        print('A=%d assertion'%d['A'],ex); continue
    print('A=%d f %s(%d vs %d) kf %s z %s | next a1 %s b1 %s o %s  [K=%d z1=%d d1=%d]'%(d['A'],
        'OK' if info['f']==d['f'] else 'X',info['f'],d['f'],'OK' if info['kf']==d['kf'] else 'X','OK' if info['z']==d['z'] else 'X',
        'OK' if s2['a1']==dn['a1'] else 'X(%d vs %d)'%(s2['a1'],dn['a1']),'OK' if s2['b1']==dn['b1'] else 'X(%d vs %d)'%(s2['b1'],dn['b1']),'OK' if s2['o']==dn['o'] else 'X',info['K'],info['z1'],info['d1']))
