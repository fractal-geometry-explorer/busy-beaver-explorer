import sys,time
sys.path.insert(0,'/home/user/w'); sys.path.insert(0,'/home/user/bbe/tools/py')
from mtab import *
m=Machine.parse('1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0RD---')
s="0^inf D> 1000 1000 1000 1000 1000 1000 1000 1000 1000 1000 1000 1000 (1000)^x 1001100 1001100 1000 1000 1000 1000 1000 1000 1000 1000 (1000)^y 1001 1000 1000 1000 1000 1000 1000 (1000)^z R"
c=symtm.Config.parse(s)
for i in range(30):
    c=symtm.run(m,c,sample,max_moves=40000,rotate=True); st=tstr(c.right); c=symtm.Config(c.left,c.state,c.right,0)
    if STD.match(st): print('std after',i+1); break
t=time.time()
c0=symtm.Config.parse(s)
# end: rerun with stop at i+1-th sample
cnt=[0]
def stop(x):
    if sample(x):
        cnt[0]+=1; return cnt[0]==i+1
    return False
e=symtm.run(m,c0,stop,max_moves=400000,rotate=True)
print('end',e)
lean,_=symtm.prove(m,'merge_test',s,str(e),rotate=True,count_first=True,max_seg=200)
print(time.time()-t, len(lean)); open('merge_test.lean','w').write(lean)
