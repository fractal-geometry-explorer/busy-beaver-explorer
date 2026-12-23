import os,sys
p=os.path.join(os.environ.get("LR_CKPT","."),"state.txt")
if not os.path.exists(p): sys.exit(0)
L=open(p).read().split("\n")
h=L[0].split(); assert h[0] in ("orbit","scan") and len(h)==8, "header"
n,calls=int(h[1]),int(h[3]); hist=[int(x) for x in L[1].split()]; assert len(hist)==64
bad=int(h[4]); assert sum(hist)+bad==calls or (h[0]=="orbit" and sum(hist)+bad>=calls), "counts"
if h[0]=="orbit": assert n%3==2 and n==2+3*sum(j*c for j,c in enumerate(hist)) or bad, "orbit sum"
print("ok",h[0],n)
