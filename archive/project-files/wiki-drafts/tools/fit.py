import sys,subprocess
sys.path.insert(0,'/home/user/wiki/gen')
from render import run,img_rows
tnf,mode,W,out=sys.argv[1],sys.argv[2],int(sys.argv[3]),sys.argv[4]
xs=int(sys.argv[5]) if len(sys.argv)>5 else 1
ys=int(sys.argv[6]) if len(sys.argv)>6 else 1
rows=run(tnf,10**9,mode,1) if False else None
# binary search step limit where width<=W using record mode end
def width(s):
    o=subprocess.run(['/home/user/wiki/gen/tm',tnf,str(s),'l','10000000000000000'],capture_output=True).stdout.split()
    return int(o[-1])-int(o[-2])+1
lo,hi=1000,10**9
while hi-lo>hi//100:
    m=(lo+hi)//2
    if width(m)<=W: lo=m
    else: hi=m
rows=run(tnf,lo,mode,1)
k=max(1,len(rows)//700)
rows=rows[::k]
im=img_rows(rows,maxw=W*xs,maxh=10**6,avg=0,xs=xs,ys=ys,scale=1)
im.save(out); print(out,lo,len(rows),k,im.size)
