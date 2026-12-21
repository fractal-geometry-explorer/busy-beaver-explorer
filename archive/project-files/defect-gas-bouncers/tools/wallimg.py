import sys,subprocess
from PIL import Image
M,N,side,frm,every,out=sys.argv[1:7]
lines=subprocess.run(['./walls',M,N,side,frm,every],capture_output=True,text=True).stdout.split('\n')
rows=[]
for l in lines:
    if ':' not in l: continue
    h,w=l.split(':');n,span,tn=map(int,h.split())
    rows.append((n,span,tn,[(int(t[:-1]),t[-1]) for t in w.split()]))
# only keep every other row (one per round trip, from fast-side records: each record line appears in pairs)
X=max(r[1] for r in rows)+1; Y=len(rows)
img=Image.new('RGB',(X,Y),(255,255,255))
px=img.load()
for y,(n,span,tn,ws) in enumerate(rows):
    px[min(tn,X-1),y]=(0,160,0)
    if tn+1<X: px[tn+1,y]=(0,160,0)
    for x,t in ws:
        par=(x+y)%2
        px[x,y]=(200,0,0) if t=='b' else (0,0,200)
img.save(out);print(X,Y)
