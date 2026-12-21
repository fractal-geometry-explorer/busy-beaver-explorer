import sys,re,collections
from canon2 import canon, rle
# reads rt output; for each consecutive pair compute minimal diff with 1 token of context, abstract exponents
cnt=collections.Counter(); ex={}
prev=None
def abst(toks):
    return ' '.join(re.sub(r'\^\d+','^n',x) for x in toks)
for line in sys.stdin:
    p=line.split(); T=rle(canon(p[-1]))
    if prev is not None:
        i=0
        while i<min(len(T),len(prev)) and T[i]==prev[i]: i+=1
        j=0
        while j<min(len(T),len(prev))-i and T[-1-j]==prev[-1-j]: j+=1
        a=prev[max(0,i-1):len(prev)-j+1]; b=T[max(0,i-1):len(T)-j+1]
        tail=len(prev)-j  # distance from right end in tokens
        key=(abst(a),abst(b), 'END' if j<=1 else 'mid%d'%min(j,3))
        cnt[key]+=1
        if key not in ex: ex[key]=(p[0],' '.join(a),' '.join(b))
    prev=T
for k,v in cnt.most_common(): print(v,'|',k[2],'|',k[0],'==>',k[1],'   eg',ex[k][0],':',ex[k][1][:80],'==>',ex[k][2][:80])
