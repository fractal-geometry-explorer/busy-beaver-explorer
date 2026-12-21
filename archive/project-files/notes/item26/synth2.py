import random,subprocess,sys
random.seed(int(sys.argv[1]))
END='1001010110101'+'001'*3
res=[]
for it in range(int(sys.argv[2])):
    L=[]; S=0
    while S<random.randint(2,12):
        j=random.choice([1,1,1,2,2,3]); L.append((j,random.randint(0,1))); S+=j
    W=''.join('1'+str(x)+'1'*(2*j-1)+'0' for j,x in L)+END
    r=subprocess.run(['./sigc','3000000000',W,'1'],capture_output=True,text=True,timeout=120)
    res.append(('HALT' in r.stdout, ' '.join(f"{j}{'+' if x else '-'}" for j,x in L)))
for h,s in sorted(res,key=lambda z:(len(z[1]),z[1])): print('H' if h else '.', s)
