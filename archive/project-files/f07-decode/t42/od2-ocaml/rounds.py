import re,sys,collections
def rounds(fn):
    ev=[]
    for l in open(fn):
        if l.startswith('EDGE'): continue
        p=l.split(' -> '); a=p[0].split(' ',1)
        if len(a)<2: continue
        ev.append((int(a[0]),a[1]))
    out=[];cur=None;pend=[]
    for i,tag in ev:
        if tag.startswith('MR_pairs') or tag.startswith('MR_def'):
            if tag.startswith('MR_pairs') and (cur is None or cur['ret']):
                cur={'sw':pend+[],'ret':[],'i':i}; out.append(cur); pend=[]
            if cur is not None and not cur['ret']: cur['sw'].append(tag)
            else: pend.append(tag)
        elif tag.startswith(('ML_PL','MJ_PL')):
            if cur: cur['ret'].append(tag)
            pend=[]
        elif tag.startswith('M') and cur is not None and not cur['ret']:
            cur['sw'].append(tag)   # keep J/L excursions inside sweep
    return out
def analyse(r):
    """per level j: d (eaten before pairing), x (blocks at pairing), L (return arrival mode)"""
    sw=r['sw']; lv={}
    for k,t in enumerate(sw):
        m=re.match(r'MR_pairs D(\d+)\^(\d+)',t)
        if m and int(m.group(1))%3==0:
            j=int(m.group(1))//3; x=int(m.group(2))
            d=0
            for q in range(k-1,-1,-1):
                if sw[q].startswith('MR_def'):
                    mm=re.match(r'MR_def\d \D*(\d+) D(\d+)',sw[q])
                    if mm and int(mm.group(2))==3*j: d=1
                    break
            lv.setdefault(j,{'x':0,'d':0}); lv[j]['x']+=x; lv[j]['d']+=d
    for t in r['ret']:
        m=re.match(r'(M[LJ])_PL P(\d+)\^(\d+)',t)
        n=int(m.group(2))
        if (n+2)%3==0:
            j=(n+2)//3
            if j in lv and 'mode' not in lv[j]: lv[j]['mode']=m.group(1)
    return lv
if __name__=='__main__':
    R=rounds(sys.argv[1])
    A=[analyse(r) for r in R]
    st=collections.Counter(); bad=[]
    for a,b in zip(A,A[1:]):
        for j,v in a.items():
            if j+1 in b and 'mode' in v and j>=1:
                c=v['x']+v['d']
                pred=v['x']//2-(v['mode']=='ML')
                act=b[j+1]['x']+b[j+1]['d']
                st[(pred==act)]+=1
                if pred!=act: bad.append((j,v,b[j+1]))
    print(len(R),st); print(bad[:10])
