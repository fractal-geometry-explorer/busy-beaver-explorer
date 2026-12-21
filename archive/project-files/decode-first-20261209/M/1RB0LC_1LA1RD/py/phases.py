from seg import *
import itertools
def cross(q,u,k):
    tape=bits(u+'01'*k+'0'); side,s2,out,n=runseg(tape,q,len(u))
    if side!='R': return None
    return (s2, st(out[-len(u):])), st(out[:-len(u)]), n
start=(0,'011')
todo=[start]; seen={start}; tab={}
while todo:
    p=todo.pop()
    for k in range(1,13):
        r=None
        # try with longer behind-context (u up to 5 cells) to check dependency
        r=cross(p[0],p[1],k)
        tab[(p,k)]=r
        if r and r[0] not in seen: seen.add(r[0]); todo.append(r[0])
for p in sorted(seen): 
    print(S[p[0]],p[1],' '.join('%d:%s'%(k,(S[tab[(p,k)][0][0]]+'/'+tab[(p,k)][0][1]) if tab[(p,k)] else 'turn') for k in range(1,13)))
