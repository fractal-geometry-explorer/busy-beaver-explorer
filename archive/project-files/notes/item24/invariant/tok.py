import re,sys
from collections import Counter
from kp import expand
def tokl(L):
    # left word: tokens read left to right
    if not L.startswith('100'): return None
    i=3; out=['T']
    while i<len(L):
        m=re.match(r'((?:10)*)',L[i:]); k=len(m.group(1))//2; i+=2*k
        rest=L[i:]
        if rest=='' : out.append('a%d'%k if k else ''); break
        if k>=1 and rest.startswith('00'):
            out.append(('a%d '%(k-1) if k>1 else '')+'t0'); i+=2; continue
        for t,name in (('1100','t1'),('0100','t2')):
            if rest.startswith(t): out.append(('a%d '%k if k else '')+name); i+=4; break
        else:
            out.append(('a%d '%k if k else '')+'z'+rest[0]); i+=1
    return ' '.join(o for o in out if o)
def tokr(R):
    R=R.rstrip('0'); out=[]; i=0
    while i<len(R):
        m=re.match(r'((?:10)*)',R[i:]); k=len(m.group(1))//2; i+=2*k
        if k: out.append('a%d'%k)
        if i<len(R): out.append('s'+R[i]); i+=1
    return ' '.join(out)
if __name__=='__main__':
    sh=Counter(); ex={}
    for l in open(sys.argv[1]):
        a,b=l.split(': ',1); L,R=b.rstrip('\n').split('|'); L=expand(L); R=expand(R)
        tl=tokl(L); tr=tokr(R)
        shape=re.sub(r'a\d+','a',(tl or '?')+' | '+tr)
        shape=re.sub(r'(?:a )?t[012]',lambda m:'D',shape)
        shape=re.sub(r'(D )+','D+ ',shape)
        sh[shape]+=1; ex.setdefault(shape,(tl,tr))
    for s,n in sh.most_common(40): print(n,s,'   e.g.',str(ex[s])[:120])
