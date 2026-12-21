import sys,time,pickle
sys.path.insert(0,'/home/user/eqv/rp'); sys.path.insert(0,'/home/user/eqv/walk')
from rpw import *
from loadbr import load
H='1RB1RD_1LC0RE_1LD1LC_1RA0LE_1LC0RF_0RD---'; O='1RB0LE_0RC1RA_1RD0RF_0LE1LD_1RA1LC_---0RE'
which=sys.argv[1]; T=float(sys.argv[2])
L,R,mode=load('/tmp/p93_j7259.txt'); assert mode==('ML',) and L==[((0,),1)]
tmL=[((1,),1)]+R
if which=='O': tmL=[((1,),2)]+tmL; M=O; q=1
else: M=H; q=3
s=SimW(M,verbose=False); s.fullrules_on=True; s.L=to_Lstack(tmL); s.R=Stk([],1); s.q=q; s.d=1
if len(sys.argv)>3:
    import pickle; _L,_R,_q,_d,_r=pickle.load(open(sys.argv[3],'rb')); s.L=Stk(_L,0); s.R=Stk(_R,1); s.q=_q; s.d=_d
t=time.time(); r='max'; last=t
def stat():
    mx=max([c for _,c in s.L+s.R if isinstance(c,int)]+[0])
    return 'full %d macro %d rules %d applied %d maxcount~10^%d stack %d %d state %s dir %d cache %d'%(s.nfull,s.nmacro,s.nrules,s.napply,len(str(mx))-1,len(s.L),len(s.R),chr(65+s.q),s.d,len(s.cache))
while time.time()-t<T:
    s.canon(s.L,0); s.canon(s.R,1)
    try: r=s.run(s.nmacro+500)
    except LongWord as e: r=('LONGWORD',e.args); break
    if r!='max': break
    if time.time()-last>45: last=time.time(); print('%.0fs'%(time.time()-t),stat(),flush=True)
print('END',which,r if r=='max' or r[0]!='H' else (r[0],r[2],r[3],len(r[1])),stat(),'%.0fs'%(time.time()-t),flush=True)
pickle.dump((s.L,s.R,s.q,s.d,r),open('/tmp/run93_%s.pkl'%which,'wb'))
