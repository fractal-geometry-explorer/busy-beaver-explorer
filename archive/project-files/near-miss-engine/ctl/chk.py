import sys,subprocess; sys.path.insert(0,'/tmp/w/ctl')
src=open('/tmp/w/ctl/try4.py').read().split("print('states'")[0]
src=src.replace("F=int(sys.argv[1]); k=int(sys.argv[2])","F=20; k=16").replace("q0='ABCDEF'.index(sys.argv[3]) if len(sys.argv)>3 else 0","q0=0").replace("M=sys.argv[4] if len(sys.argv)>4 else ","M=")
exec(src)
p=subprocess.Popen(['/tmp/w/ctl/sim',M,'20000','1'],stdout=subprocess.PIPE,text=True)
worst={'L':0,'R':0}
for n,line in enumerate(p.stdout):
    q,t=line.split(); l,r=t.split('|')
    for side,A,string in (('L',AL,l),('R',AR,r[1:])):
        st=0
        for i,ch in enumerate(string[::-1]):
            st=A.d[st][int(ch)]
            if st==DEAD:
                dist=len(string)-i
                if dist>worst[side]: worst[side]=dist; print(n+1,q,side,'reject at distance',dist,'from head',string[:40])
                break
print(worst)
