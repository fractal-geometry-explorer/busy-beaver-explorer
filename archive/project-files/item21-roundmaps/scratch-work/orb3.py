from T3 import T
import collections,sys
def orbit(n):
    s=('A',6); out=[]
    for i in range(n):
        out.append(s); s=T(s)
        if s[0]=='halt': print('halt'); break
    return out
if __name__=='__main__':
    O=orbit(int(sys.argv[1]))
    cnt=collections.Counter()
    for s in O:
        if s[0]=='S':
            a,cs=s[1],s[2]
            cnt[(len(cs),a%4)+tuple(c%4 for c in cs[:4])]+=1
    for k,v in sorted(cnt.items()): print(k,v)
