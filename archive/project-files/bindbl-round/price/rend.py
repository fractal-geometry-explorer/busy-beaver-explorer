import sys
from model import *
ws=[l.split()[1] for l in open('kw.txt') if len(l.split())>1]
Z=tok(ws[1][4:]); M={'1110':'D','01110':'o','000':'0','010':'1'}
N=int(sys.argv[1]); S=int(sys.argv[2])
for r in range(N):
    Z=applyP(Z); Z=tok(''.join(Z).rstrip('0'))
    if r>=S:
        j=len(Z)-1
        while j>0 and Z[j-1] in ('000','010'): j-=1
        print(r, j, len(Z)-1-j, ' '.join(M.get(x,'['+x+']') for x in Z[j-25:j]), '|', ''.join(M.get(x,'?') for x in Z[j:-1])[:60])
