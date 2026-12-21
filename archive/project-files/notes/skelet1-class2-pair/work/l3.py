import sys,pickle,collections; sys.path.insert(0,'py'); sys.path.insert(0,'.')
from fastabs import split, step
from counter import next_special, fast_forward, value
it,a,b=pickle.load(open('abs_A_5000.pkl','rb')); TH=2**30
def cut(it):
    for i,x in enumerate(it):
        if i>=6 and isinstance(x,tuple) and len(x)==3 and x[1]>=TH and x[2]>=TH: return i
    return len(it)
gap=0; maxgap=0; ovbelow=0; minmargin=10**9; rules=collections.Counter()
for n in range(int(sys.argv[1])):
    top,seg=split(it); ds=seg[::-1]; X=value(ds); j,why=next_special(ds,X); K=j-1
    c=cut(it)
    # margin before the carries: digits from cut down to cut+5 ; load on LSB-index q is about K/2^q+1
    for i in range(c,min(c+6,len(it))):
        q=len(it)-1-i; load=(K>>q)+2
        m=it[i][2].bit_length()-load.bit_length(); minmargin=min(minmargin,m)
    if K>0: ds,a,b,_=fast_forward(ds,a,b,X,K); it=top+ds[::-1]
    pos=len(it)-1-why if why!='overflow' else len(top)-1
    it,a,b,r=step(it,a,b); rules[r]+=1
    if r in('wall','O-M0','O-M1','O-Z','WM','WM1','O-top','wall-Y','wall-M'):
        if pos>=c: ovbelow+=1
        maxgap=max(maxgap,gap); gap=0
    else: gap+=1
print('overflow-type rules with blocker at/below the cut:',ovbelow,'| longest run of steps without an overflow-type rule:',maxgap,'| min log2(fuel)-log2(load) for the 6 digits from the cut down:',minmargin,rules)
