import random,subprocess,sys
random.seed(int(sys.argv[1])); out=open(sys.argv[2],'w')
END='1001010110101'+'001'*3
for it in range(int(sys.argv[3])):
    L=[]; S=0
    while S<random.randint(4,24):
        j=random.choice([1,1,1,2,2,3,4,5]); L.append((j,random.randint(0,1))); S+=j
    W=''.join('1'+str(x)+'1'*(2*j-1)+'0' for j,x in L)+END
    r=subprocess.run(['./sigc','3000000000',W,'1'],capture_output=True,text=True,timeout=120)
    out.write(r.stdout)
