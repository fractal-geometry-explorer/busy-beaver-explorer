from drive import *
import subprocess
# get bright frames from real run up to 2e5
p=subprocess.run(['/tmp/tmrun','1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA','200000','at','B','R','1000000'],capture_output=True,text=True).stdout
from gm import cells_of
real=[]
for line in p.splitlines():
    if line[:1].isdigit(): real.append((int(line.split()[0]),frame_from_tmrun_line(cells_of(line))))
idx=[i for i,(n,_) in enumerate(real) if n==87826][0]
e,gs=real[idx][1]
gs,Y=cs_from_bright(e,gs)
gs2,Y2,hist=run_macro(gs,Y,3000,verbose=True)
# collect normal frames from hist: CS with normal Y -> B-right frame
realset={ (fe,tuple(fg)) for n,(fe,fg) in real[idx+1:]}
cnt=0;match=0
for g,y in hist:
    if y=='_': key=(1,tuple(g))
    elif y.endswith('_') and set(y[:-1])<=set('01'): key=(len(y[:-1])//2+1,tuple(g))
    else: continue
    cnt+=1; match+= key in realset
print('normal CS frames in macro:',cnt,'found in real B-right list:',match)
print('next real frames:',[ (n,fe) for n,(fe,fg) in real[idx+1:idx+4]])
