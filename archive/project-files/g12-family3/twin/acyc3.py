import random,re,subprocess,sys
Cre=re.compile(r'^(0110|0010|1100)*(0|01|011|0110|001|0010|1|11|110|1100)?$')
M=int(sys.argv[4]);random.seed(int(sys.argv[1]));N=int(sys.argv[2]);Lmax=int(sys.argv[3])
ok=bad=0
for t in range(N):
  Y=''.join(random.choice(['0110','0010','1100']) for _ in range(random.randint(0,Lmax)))
  X='0110'*M+'0011'+Y
  r=subprocess.run(['./g4','4'],input=X+'\n',capture_output=True,text=True).stdout.strip()
  if not r.startswith('00110'): bad+=1;print('noP',Y,r[:60]);continue
  x=r[5:];mA=re.match(r'^((0110)*)0011(.*)$',x)
  if mA and len(mA.group(1))==4*M and Cre.match(mA.group(3)): ok+=1
  else: bad+=1;print('BAD',Y,x[:100])
print('ok',ok,'bad',bad)
