import sys; sys.path.insert(0,'.')
from tailcheck import parse
M='1RB1RD_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LC---'.split('_')
ENC={'.':'000','X':'101','b':'001','a':'100','|':'0101'}
def enc(s): return ''.join(ENC[c] for c in s)
def read(s, extra_left='1010'):
    left=extra_left+'010'; t=list(left+enc(s)+'0'*12); h=len(left); q='D'; n=0
    while h>=len(left)-2 and n<10**6:
        y=int(t[h]); a=M[ord(q)-65][3*y:3*y+3]
        if a[2]=='-': return 'HALT'
        t[h]=a[0]; h+=1 if a[1]=='R' else -1; q=a[2]; n+=1
    out=''.join(t)
    return q, h-len(left), out[:len(left)], parse(out[len(left):],0)[0], n
for s in sys.argv[1:]:
    print(s, '->', read(s))

def val(s): return sum({'.':0,'X':1,'b':2,'a':0}[c]*3**i for i,c in enumerate(s))
