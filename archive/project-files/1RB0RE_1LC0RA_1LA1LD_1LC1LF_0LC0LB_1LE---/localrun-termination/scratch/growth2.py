import subprocess
p=subprocess.Popen(['./lr2'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
def run(tl):
    p.stdin.write(f"{len(tl)} "+" ".join(map(str,tl))+"\n"); p.stdin.flush()
    return p.stdout.readline().split()
for n in (10,100,1000):
  for name,tl in [('1s+6',[1]*n+[6]),('2s',[2]*n),('12',[1,2]*n),('21+3',[2,1]*n+[3]),('1s 0',[1]*n+[0,5]),('2s+7',[2]*n+[7]),('1 2s 3',[1]+[2]*n+[3])]:
    print(n,name,run(tl))
