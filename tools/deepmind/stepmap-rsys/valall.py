import sys,re,json,subprocess
sys.path.insert(0, __import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)), '..', '..', 'rsys'))
from rsys import load
LB='/opt/lean/lean-4.35.0-rc4-linux/bin'
b=sys.argv[1]; N=int(sys.argv[2])
subprocess.run(['python3','mktrace.py',b],check=True)
t='t'+b[1:]
subprocess.run([LB+'/lean','-c',t+'.c',t+'.lean'],check=True,capture_output=True)
subprocess.run([LB+'/leanc','-O2',t+'.c','-o',t+'.exe'],check=True,capture_output=True)
out=subprocess.run(['./'+t+'.exe',str(N)],capture_output=True,text=True).stdout.split('\n')
S=load(b+'.rsys.json'); J=json.load(open(b+'.rsys.json'))
src=open(b+'.lean').read()
import dm2rsys
C=dm2rsys.Conv(src)
def norm(line):
    line=re.sub(r'\b\w+\.(\w+)', lambda m: str(C.tok[m.group(1)]) if m.group(1) in C.tok else m.group(1), line)
    return line.replace(' ','')
c=S.init_cfg(); n=0
for i,line in enumerate(out):
    if not line: continue
    if line=='HALT':
        print(b,'lean halts?'); break
    mine='(%s,[%s],[%s])'%(c.mode,','.join(map(str,c.stacks[0])),','.join(map(str,c.stacks[1])))
    if norm(line)!=mine:
        print(b,'MISMATCH at',i,norm(line)[:200],mine[:200]); sys.exit(1)
    while True:
        r,c,_,_=S.step(c)
        if c is None or not c.mode.startswith('f_'): break
    if c is None: print(b,'rsys halts at',i); break
    n+=1
print(b,'agree',n)
