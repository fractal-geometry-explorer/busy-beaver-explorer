# compare the left-end events of h3.py (run to 1e11, saved as h3_top_1e11.json) with a direct C run of the machine
import json,subprocess
top=json.load(open('h3_top_1e11.json'))
ev=[e for e in top if e[0]<8e10]
inp="\n".join(str(t) for t,p,l in ev)+"\n"
out=subprocess.run(['./chk3','1RB1LF_1LC0RD_0LD0LC_1RE0LA_0RA0RC_0RE---'],input=inp,capture_output=True,text=True).stdout.split('\n')
ok=0
for (t,p,l),line in zip(ev,out):
    f=line.split(); s=f[4][2:].rstrip('0')
    exp=("0"+"".join("10"*b+"1" for b in l)).rstrip('0')
    good= f[1]=='B' and int(f[2])==-p and f[3].endswith('=0') and s==exp
    ok+=good
    if not good: print('MISMATCH',t,p,l,line[:200])
print(ok,'of',len(ev),'events match the direct simulation of machine 3')
