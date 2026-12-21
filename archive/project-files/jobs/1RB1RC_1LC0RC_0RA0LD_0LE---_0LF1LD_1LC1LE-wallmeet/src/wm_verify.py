import os,sys
d=os.environ.get("LR_CKPT",".")
p=os.path.join(d,"state.txt")
if not os.path.exists(p): sys.exit(0)
a=open(p).read().split("\n")
nb,ts,nj,j=a[0].split(); assert int(nb)>0 and int(ts)>0
t=a[1].split(); assert t[0]==".0"
prevblk=None
for x in t:
    blk=not x.startswith("."); assert blk!=prevblk, "tokens must alternate"; prevblk=blk
    if blk: assert int(x)>0
    else: assert set(x[1:])<=set("01") and x[1:]
print("ok",nb,len(t))
