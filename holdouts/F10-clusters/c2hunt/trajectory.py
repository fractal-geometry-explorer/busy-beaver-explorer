from lists import *
def mk(spec):
    g=[]
    for t in spec:
        if t.isdigit(): g+=[1]*int(t)
        else: g.append({'|':0,'y':2,'x':3}[t])
    return tuple(g)
z=int(sys.argv[1]); st=(z,mk(sys.argv[2].split()))
for i in range(80):
    print(st[0],rl(st[1]))
    st=step(*st,maxm=300000)
    if isinstance(st,str): print(st); break
    if st[0]==2 and set(st[1])<={1}: print(st[0],rl(st[1])); break
