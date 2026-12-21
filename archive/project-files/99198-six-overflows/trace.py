import sys
from nft import stepL, ovf_nft, run
from show2 import rle
def ovf_list(V):
    x=[]
    for v in V[:-1]: x+= [2]*v+[4]
    x+=[2]*V[-1]
    return x
V=eval(sys.argv[1]); x=ovf_list(V)
k,x=stepL(x); i=0; prev=None
while True:
    j=0
    while j<len(x) and x[j]==2: j+=1
    s=rle(x[j:])
    shape=' '.join(t if '^' not in t or not t.startswith('2^') else '2^*' for t in s.split())
    if shape!=prev or len(sys.argv)>2: print(i,f'[2^{j}]',s)
    prev=shape
    k,y=stepL(x)
    if k!='R': print('END',k); break
    x=y; i+=1
