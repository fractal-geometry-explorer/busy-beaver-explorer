import sys,pickle
sys.path.insert(0,'/home/user/bbe/holdouts/1RB0LF_1RC1RB_0RD0RC_1LE1LF_1LD---_0LB1LA/py')
import phasemap as P
m=int(sys.argv[1]); NPH=int(sys.argv[2])
G={1:set(),2:set()}; words={1:[],2:[]}
n,t,K,Z,w=0,2,2,1,b""; ph=0; cnt=0
while True:
    k=K%4
    if K>=16 and k in (1,2):
        s=[2]+list(w)+[3]
        for i in range(len(s)-m+1): G[k].add(tuple(s[i:i+m]))
        cnt+=1
        if cnt%97==0: words[k].append(bytes(w))
    w2,K2,Z2,dt=P.full_sweep(w,K,Z)
    if Z2==1 and K2>K:
        ph+=1
        if ph>=NPH: break
    w,K,Z=w2,K2,Z2
print("m",m,"grams",len(G[1]),len(G[2]))
pickle.dump((G,words),open(f'/tmp/inv/cl/grams2_m{m}.pkl','wb'))
