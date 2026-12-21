from Tg import Tg
import sys
s=('A',6); N=int(sys.argv[1]); mins={}
def upd(k,v,i):
    if k not in mins or v<mins[k][0]: mins[k]=(v,i)
for i in range(N):
    if s[0]=='S':
        a,cs=s[1],s[2]
        upd('a_odd' if a%2 else 'a_even',a,i)
        for j,c in enumerate(cs): upd('c_odd_pos' if j%2==0 else 'c_even_pos',c,i)
    else: upd('A',s[1],i)
    s=Tg(s)
    if i==15: print('after 16:',mins); mins={}
print(mins)
