ev=[]
for line in open('vis.txt'):
    if line[0] in 'SF': continue
    p=line.split(); ev.append((int(p[0]),p[1]))
F=0; ph=[]
for i,(m,kd) in enumerate(ev):
    F+=m+1
    if kd in 'ov': ph.append((kd,F,i)); F=0
# alternation
bad=sum(1 for a,b in zip(ph,ph[1:]) if a[0]==b[0]); print('nonalternating',bad, ph[:3])
# label: phase ending in 'o' = A (O-M, over); ending in 'v' = B (wall, visitor)
GA=None; mins=[]
seqA=[];seqB=[]
for k in range(1,len(ph)-1):
    pass
# credit recursion GA_{k+1} = GA_k + 2(F_B - F_A_next), starting at first A phase
cred=0; mn=0; arg=None; traj=[]
i=0
while i<len(ph) and ph[i][0]!='o': i+=1
# ph[i] is an A phase; then ph[i+1] B, ph[i+2] A ...
while i+2<len(ph):
    FA,FB,FA2=ph[i][1],ph[i+1][1],ph[i+2][1]
    assert ph[i+1][0]=='v' and ph[i+2][0]=='o'
    cred+=2*(FB-FA2)
    if cred<mn: mn=cred; arg=(i,ph[i][2])
    i+=2
    if i%200000<2: traj.append((ph[i][2],cred))
print('min credit',mn,arg); print(traj[:30])
print(ph[1:12]); print(ph[3000:3012]); print(ph[200000:200012])
