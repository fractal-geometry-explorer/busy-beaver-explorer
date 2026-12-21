import sys
exec(open('/home/user/work/model/roundsim.py').read())
E1={'inc':((0,0),False),'abs':(M6,False),'odd':(ODD,True),'trest':(TREST,False)}
EV={'inc':['inc'],'iiA':['inc','inc','abs'],'ioA':['inc','odd','abs'],'iAT':['inc','abs','trest']}
def event_seq(w,d0,seq):
    for e in seq:
        rp,mk=E1[e]; r=event(w,d0,rp,mk)
        w,d0=r[1],r[2]
    return ('done',w,d0)
start=(((3,3),(3,3)),(3,3))
par={start:None}; fr=[start]; LMAX=int(sys.argv[1])
N={(3,2):'m',(2,2):'0',(3,3):'1',(2,3):'2',(3,4):'3'}
f=lambda x:N.get(x,'<%d%d>'%x)
def show(s): return ''.join(f(x) for x in s[0])+'|'+f(s[1])
bad=[]
while fr:
    nf=[]
    for s in fr:
        for name,seq in EV.items():
            try:
                r=event_seq(list(s[0]),s[1],seq); t=(tuple(r[1]),r[2])
            except Exception as e:
                bad.append((s,name,str(e)[:60])); continue
            if len(t[0])>LMAX or t in par: continue
            par[t]=(s,name); nf.append(t)
    fr=nf
print(len(par),'bad',len(bad))
for s,name,e in bad[:5]:
    path=[name]; x=s
    while par[x]: path.append(par[x][1]+'<-'+show(x)); x=par[x][0]
    print(show(s),e); print('   ',' '.join(reversed(path)))
