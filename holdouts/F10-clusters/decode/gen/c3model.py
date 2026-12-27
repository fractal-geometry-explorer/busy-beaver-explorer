import sys;import os;sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from model import *
S=Sys4("1RB---_1RC0LD_0LB0RE_1LB1LC_1RD1RF_1RD1RA",'B',{'a':'10','b':'110'},maxs=2e10)
if __name__=="__main__":
    N=int(sys.argv[1]); mode=sys.argv[2] if len(sys.argv)>2 else 'phases'
    Mo=Model(S)
    L=[];R=[('0',1),('a',2),('b',3),('1',1)]   # first descent event of the run from blank tape (step 79)
    t0=time.time();out=open(sys.argv[3],'w') if len(sys.argv)>3 else sys.stdout
    for i in range(N):
        if mode=='all': out.write(show_rle(L)+' | '+show_rle(R)+'\n')
        elif mode=='edge' and not L: out.write(show_rle(R)+'\n')
        elif mode=='phases':
            sk=[t for t,n in R]
            if not L and sk[:8]==['0','a','b','1','b','a','0','a'] : out.write(f'{i} {time.time()-t0:.0f}s  {show_rle(R)}\n');out.flush()
        r=Mo.step(L,R)
        if isinstance(r,str): out.write(f'{r} at event {i}: {show_rle(L)} | {show_rle(R)}\n');break
        L,R=r
    print(Mo.stats,len(Mo.DB),'templates',f'{time.time()-t0:.0f}s',file=sys.stderr)
