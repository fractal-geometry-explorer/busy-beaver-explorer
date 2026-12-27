import os,sys,subprocess,re
HERE=os.path.dirname(os.path.abspath(__file__))
TRIO=os.path.join(HERE,'../../../../tools/trio/trio')
sys.path.insert(0,os.path.join(HERE,'../../../../tools/trio'))
import fill
from concurrent.futures import ThreadPoolExecutor
line=open(sys.argv[1]).read().split('\n')
l=[x for x in line if x.startswith('w 152 A done')][0]
rp=l.split('right part ')[1].strip()
m=re.match(r'(\S+) \(0110\)\^99 (\S+) (\(0110\)\^\d+ 011)',rp)
head,ctr,rest=m[1],m[2],m[3]
def one(c):
    t=f"{head} (0110)^99 {c} {rest}"
    o=subprocess.run([TRIO,'from','152E','9',t],capture_output=True,text=True,timeout=100).stdout
    out=[]
    for line in o.split('\n'):
        if line.startswith(('HALT','STOP')): out.append(line[:300]); continue
        mm=re.match(r'w (\d+) (\w) done.*?right part (.*)',line)
        if mm: out.append(mm[1]+mm[2]+': '+re.sub(r'\(0110\)\^\d{6,}','ROW',mm[3])[-150:])
    return c,out
with ThreadPoolExecutor(4) as p:
    for c,out in p.map(one,fill.counters(2)):
        print('== counter',c); print('\n'.join(out))
