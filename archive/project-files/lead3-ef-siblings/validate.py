import subprocess,sys
M=sys.argv[1]; targets=sys.argv[2]
out=subprocess.run(['./rsimc',M,'at',targets],capture_output=True,text=True).stdout.strip().split('\n')
for line in out:
    f=line.split(); steps=int(f[0]); st=f[1]; hp=int(f[2]); s=f[4] if f[3]=='run' else ''
    # normalise like rsim_validate: strip zeros left (not past the head), right
    l=len(s)-len(s.lstrip('0')); l=min(l,hp) if hp>=0 else 0
    body=s[l:].rstrip('0'); hp-=l
    l2=len(body)-len(body.lstrip('0'))
    d=subprocess.run(['./at',M,str(steps)],capture_output=True,text=True).stdout.split()
    good = d[0]==st and body.strip('0')==(d[2] if len(d)>2 else '').strip('0') and hp-l2==int(d[1])
    print(steps,'OK' if good else 'MISMATCH', ' '.join(f[5:]), flush=True)
