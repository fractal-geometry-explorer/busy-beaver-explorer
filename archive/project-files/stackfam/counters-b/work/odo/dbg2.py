import sys, collections; sys.path.insert(0,'.')
import macro as M, odorun as O, odojump as J
M.use_machine('1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RD')
st,t=O.start(); R=O.Run(st,t)
while R.moves<2*10**7: R.step()
cnt=collections.Counter(); ex={}
orig=M.move
def mv(s):
    k=(tuple(s[2][:4]), tuple(min(x,9) for x in s[1][:5]))
    cnt[k]+=1; ex.setdefault(k,(s[0],s[1][:8],s[2][:8]))
    return orig(s)
M.move=mv
for i in range(300000): R.step()
for k,v in cnt.most_common(12): print(v,k,ex[k])
print(R.nj,R.nc)
