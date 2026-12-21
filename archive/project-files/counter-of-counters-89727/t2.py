from drive import *
from macro import *
import subprocess
p=subprocess.run(['/tmp/tmrun','1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA','100000','at','B','R','1000000'],capture_output=True,text=True).stdout
from gm import cells_of
real=[]
for line in p.splitlines():
    if line[:1].isdigit(): real.append((int(line.split()[0]),frame_from_tmrun_line(cells_of(line))))
e,gs=[f for n,f in real if n==87826][0]
gs,Y=cs_from_bright(e,gs)
r=core(gs); _,pre,g=r
R=list(Y)
for x in pre: R=cvtok(x)+R
c=Config([Blank()]+gcells([g]),1,[0,0,1]+R)
n=0
for k in range(400):
    if cs_stop(c,None) :
        cells=''.join(map(str,c.left[1:])).lstrip('0')
        print(k, c.steps, len(c.left), 'cells',cells[-40:], 'right',ystr(canon(list(c.right)))[:40])
    x=S.try_cross(m,c)
    if x is None: S.step(m,c)
