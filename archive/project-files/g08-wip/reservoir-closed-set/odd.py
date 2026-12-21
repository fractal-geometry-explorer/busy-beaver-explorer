import sc,pickle,subprocess,sys
H=pickle.load(open(sc.HERE+'harvest_21000.pkl','rb'))
idx={}
for i,h in enumerate(H[:400]): idx.setdefault((h[2],h[4],h[5],h[6]),i)
def recs3(tape,mode=3):
    p=subprocess.Popen([sc.HERE+'dump3',sc.M,str(10**13),tape,str(mode)],stdout=subprocess.PIPE,text=True)
    try:
        for l in p.stdout:
            f=l.rstrip("\n").split(" ")
            if f[0] in ("HALT","END","OUT"): yield (f[0],); return
            if f[0]=="EPOCH": yield ("EPOCH",int(f[1]),int(f[2]),f[3] if len(f)>3 else ""); return
            yield (int(f[0]),int(f[1]),int(f[2]),int(f[3]),f[5],int(f[6]),f[7],f[8][1:],f[4][1:])
    finally: p.kill()
if __name__=="__main__":
    for n in range(int(sys.argv[1]),int(sys.argv[2])):
        c=0
        for r in recs3("01111"*n+"00111101111001"):
            if len(r)==9 and r[3]>5 and r[5]>=60 and (r[4],r[6],r[7],r[8]) in idx:
                print(n, r, "harvest index", idx[(r[4],r[6],r[7],r[8])], H[idx[(r[4],r[6],r[7],r[8])]][:4]); c+=1
                if c>=3: break
