# validate.py det.jsonl : keep pair hits whose substitution iterates (s(v) appears as a later snapshot, up to end junk)
import sys,json,gzip,collections
import os
SNAPS=os.environ.get('MORPH_SNAPS','/tmp/morph/snaps')  # gzipped msnap output of candidate machines
from detect import views
def seqs(m):
    groups=collections.defaultdict(list)
    for l in gzip.open(os.path.join(SNAPS,'%s.txt.gz'%m),'rt'):
        f=l.split()
        if len(f)==5: groups[f[1]+f[2]].append((int(f[0]),f[4]))
    out={}
    for g,L in groups.items():
        seq=[];last=None
        for st,w in L:
            if w!=last: seq.append((st,w)); last=w
        out[g]=seq
    return out
def view(w,name):
    return dict(views(w))[name]
def img(s,x,a,b):
    o=[]
    for t in x[a:len(x)-b]:
        k=str(t)
        if k not in s: return None
        o.append(s[k])
    return '|'+'|'.join(o)+'|' if isinstance(x,tuple) and x and isinstance(x[0],int) else ''.join(o)
def trivial(seq,h):
    # a letter fixed by s (s(a) = a) that makes up most of u: the 'substitution' only copies a periodic bulk
    x=view(seq[h['i']][1],h['view']); n=len(x)
    c=collections.Counter(str(t) for t in x)
    for a,k in c.items():
        if h['s'].get(a)==a and k>0.5*n: return True
    return False
def chain(seq,h,J=4):
    s=h['s']; name=h['view']; j=h['j']; length=1; steps=[(h['i'],j)]
    while True:
        x=view(seq[j][1],name)
        if not isinstance(x,str): x=tuple(x)
        found=None
        for a in range(0,3):
            for b in range(0,3):
                im=img(s,x,a,b)
                if im is None or len(im)==0: continue
                for l in range(j+1,len(seq)):
                    y=view(seq[l][1],name); ys=('|'+'|'.join(str(t) for t in y)+'|') if (isinstance(y,tuple) and y and isinstance(y[0],int)) else ''.join(y)
                    if len(ys)>len(im)+2*J*4+8: break
                    k=ys.find(im)
                    if 0<=k<=J*4 and len(ys)-k-len(im)<=J*4: found=l; break
                if found: break
            if found: break
        if not found: return length,steps
        length+=1; steps.append((j,found)); j=found
if __name__=='__main__':
    for line in open(sys.argv[1]):
        d=json.loads(line)
        hs=[x for x in d.get('found',[]) if x['kind']=='pair']
        if not hs: continue
        S=seqs(d['m']); best=(0,None)
        for h in hs:
            if trivial(S[h['group']],h): continue
            L,st=chain(S[h['group']],h)
            if L>best[0]: best=(L,h,st)
        print(d['m'],best[0],json.dumps(best[1])[:250] if best[0]>=2 else '', best[2] if best[0]>=2 else '')
