import sys, subprocess
S=sys.argv[1]; N=float(sys.argv[2])
sys.argv=['x']
exec(open('/tmp/odo/run/h3.py').read().split("if __name__")[0])
h,r=run(N, start=ord(S)-65)
ev=h.top
print('start',S,'result',r,'steps',h.sim.steps,'events',len(ev))
inp="\n".join(str(t) for t,p,l in ev)+"\n"
out=subprocess.run(['/tmp/odo/m2/chk',M3A,'1',S],input=inp,capture_output=True,text=True).stdout.split('\n')
ok=0
for (t,p,l),line in zip(ev,out):
    f=line.split(); s=(f[4] if len(f)>4 else '')
    exp=("0"+"".join("10"*b+"1" for b in l)).rstrip('0')
    good= f[1]=='A' and int(f[2])==p and f[3]=='1' and s==exp
    ok+=good
    if not good: print('MISMATCH',t,p,l[:6],line[:150])
print(ok,'of',len(ev),'events match direct simulation of',M3A,'started in',S)
