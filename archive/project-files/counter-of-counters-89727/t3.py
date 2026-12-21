from drive import *
import subprocess, sys
from gm import cells_of
N0=int(sys.argv[1]); NMAX=sys.argv[2]; K=int(sys.argv[3])
p=subprocess.Popen(['/tmp/tmrun','1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA',NMAX,'at','B','R','1000000000'],stdout=subprocess.PIPE,text=True)
real=[]
for line in p.stdout:
    if line[:1].isdigit():
        n=int(line.split()[0])
        if n>=N0: real.append((n,frame_from_tmrun_line(cells_of(line))))
e,gs=real[0][1]
gs,Y=cs_from_bright(e,gs)
gs2,Y2,hist=run_macro(gs,Y,K,verbose=True)
mac=[]
for g,y in hist:
    if y=='_': mac.append((1,tuple(g)))
    elif y.endswith('_') and set(y[:-1])<=set('01') and y[:-1]=='01'*(len(y[:-1])//2): mac.append((len(y[:-1])//2+1,tuple(g)))
rl=[(fe,tuple(fg)) for n,(fe,fg) in real[1:]]
k=0
while k<min(len(mac),len(rl)) and mac[k]==rl[k]: k+=1
print('macro normal frames',len(mac),'real',len(rl),'agree on first',k)
if k<min(len(mac),len(rl)): print('first diff at real step',real[k+1][0])
if len(sys.argv)>4:
    from gm import fmt
    a=list(reversed(mac[0][1])); b=list(reversed(rl[0][1]))
    print('mac e',mac[0][0],'real e',rl[0][0], len(a), len(b))
    i=0
    while i<min(len(a),len(b)) and a[i]==b[i]: i+=1
    print('first diff group idx',i); print(fmt(a[max(0,i-5):i+10])); print(fmt(b[max(0,i-5):i+10]))
    # also list where macro normal frames start
    print([fmt(list(reversed(x[1])))[-60:] for x in mac[:3]])
    for off in range(0,4):
        k=0
        while k+off<len(mac) and k<len(rl) and mac[k+off]==rl[k]: k+=1
        print('offset',off,'agree',k,'of',min(len(rl),len(mac)-off))
