import sys,subprocess; sys.path.insert(0,'/tmp/w/ctl')
F=int(sys.argv[1]); K=int(sys.argv[2])
src=open('/tmp/w/ctl/try4.py').read().split("print('states'")[0]
src=src.replace("F=int(sys.argv[1]); k=int(sys.argv[2])","F=%d; k=%d"%(F,K)).replace("q0='ABCDEF'.index(sys.argv[3]) if len(sys.argv)>3 else 0","q0=0").replace("M=sys.argv[4] if len(sys.argv)>4 else ","M=")
exec(src)
r,c,par=run(M,AL,AR,k)
print(r,len(par))
P=path(par,c)
lo,hi=0,len(P)-1
def real(x):
    s,Lw,Rw,lt,rt=x
    out=subprocess.run(['/tmp/w/ctl/find',M,'30000000','ABCDEF'[s],''.join(map(str,Lw[::-1])),''.join(map(str,Rw)),'0'],capture_output=True,text=True).stdout
    return 'found' in out
# last real config along the path
for i in range(len(P)-1,-1,-1):
    if real(P[i]): print('last real index',i,'of',len(P)-1); break
for x in P[max(0,i-2):i+4]: print(show(x), real(x))
