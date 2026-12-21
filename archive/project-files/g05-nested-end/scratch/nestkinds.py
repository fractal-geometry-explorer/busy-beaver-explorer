import subprocess,random,sys,re
from stok import stoks
from collections import Counter
random.seed(int(sys.argv[1])); K=Counter(); halts=0
def kind(S):
    t=S.split()
    return " ".join(re.sub(r"\d+",lambda m: m.group(0) if int(m.group(0))<=2 else ("b%d"%(int(m.group(0))%3)),x) for x in t[:3])
for it in range(int(sys.argv[2])):
    j=random.randint(0,4); m=random.randint(1,12)
    ds=[1]+[random.choice([1,1,1,3,5,7]) for _ in range(m-1)]
    if random.random()<0.5: ds=[random.randint(0,5) for _ in range(m)]
    r=random.choice([6*j+6,3,9,6*j+9]) 
    out=subprocess.run(["./nest",str(r),",".join(map(str,ds)),"0001",sys.argv[3],"1"],capture_output=True,text=True).stdout.split("\n")
    prev=None
    for line in out:
        if line.startswith("HALT"): halts+=1; print("HALT",r,ds)
        if not line.startswith("E"): continue
        _,n,rr,dd,TT=line.split()
        if int(rr)%3: continue
        S=stoks(TT[1:])
        if prev and S.startswith("D1 o A1") and S.endswith(prev[1]) and len(S)>len(prev[1]):
            K[kind(prev[1])+"  | lastdig "+prev[0].split(",")[-1]]+=1
        prev=(dd,S)
print("halts",halts); 
for k,c in K.most_common(): print(c,k)
