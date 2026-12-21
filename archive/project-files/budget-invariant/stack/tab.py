import subprocess, sys, itertools
def run(cfgs):
    inp=''.join(' '.join(f'{n} {m}' for n,m in s)+' | '+' '.join(map(str,r))+'\n' for s,r in cfgs)
    out=subprocess.run(['/tmp/ev'],input=inp,capture_output=True,text=True).stdout.splitlines()
    res=[]
    for o in out:
        if '|' not in o: res.append(o); continue
        a,b=o.split('|'); a=list(map(int,a.split())); s=[(a[i],a[i+1]) for i in range(0,len(a),2)]
        while len(s)>1 and s[-1]==(0,0): s.pop()
        res.append((s,list(map(int,b.split()))))
    return res
FAR=[(7,13),(5,17)]
if __name__=='__main__':
    n1=int(sys.argv[1])
    cf=[]
    for m1 in range(3,9):
      for r1 in range(0,8):
        for r2 in (0,1,2,3,9):
          cf.append(([(n1,m1),(9,11)]+FAR,[r1,r2,23]))
    for c,o in zip(cf,run(cf)): print(c[0][0],c[1][:2],'->',o if isinstance(o,str) else (o[0][:3],o[1]))
