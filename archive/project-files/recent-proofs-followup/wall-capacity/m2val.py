import sys,subprocess,random; sys.path.insert(0,'/tmp/wc'); from m2rle import *
p=subprocess.Popen(['/tmp/wc/phase'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
def tostr(L): return ''.join(str(a)*n for a,n in L).lstrip('0')
random.seed(7); bad=0; n=0; halts=0
Ps=['1'*14]
for t in range(400):
    P=random.choice(Ps); z=random.randint(len(P)*4+40, len(P)*4+400)|1
    L=from_str(P,z); r=run(L,[],'B',0,maxmacro=3)
    if r[0]=='HALT': res=('HALT',r[5])
    else:
        r2=run(r[1],r[3],r[4],r[2],stop=phase_stop,maxmacro=10**7)
        res=('HALT',r[5]+r2[5]) if r2[0]=='HALT' else (tostr(r2[1][:-1]),r2[1][-1][1],r[5]+r2[5])
    p.stdin.write(f"{P} {z}\n"); p.stdin.flush(); o=p.stdout.readline().split()
    ref=('HALT',int(o[1])) if o[0]=='HALT' else (o[0],int(o[1]),int(o[3]))
    n+=1; bad+= res!=ref; halts+= o[0]=='HALT'
    if o[0]!='HALT' and len(o[0])<120: Ps.append(o[0])
print(n,'cases',bad,'mismatches',halts,'halts')
