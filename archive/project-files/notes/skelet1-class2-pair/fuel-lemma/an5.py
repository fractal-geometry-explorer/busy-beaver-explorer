import collections
ev=[]
for line in open('vis.txt'):
    if line[0] in 'SF': continue
    p=line.split(); ev.append((int(p[0]),p[1],*map(int,p[2:7]),p[7]))
dm=0; hist=collections.Counter(); traj=[]
merges=0
for i,(m,kd,vl,dl,val,nvl,cvl,last) in enumerate(ev):
    d = (1 if kd=='o' else 0) + (nvl-cvl)
    # merge into hidden: last visible item d1(.,0)
    mg = 1 if (last.startswith('1:') and last.endswith(':0')) else 0
    merges+=mg
    hist[(kd,nvl-cvl,mg, val-nvl)]+=1
    dm+=d
    if i%500000==0: traj.append((i,dm))
print(hist.most_common(30)); print(traj, dm, merges)
