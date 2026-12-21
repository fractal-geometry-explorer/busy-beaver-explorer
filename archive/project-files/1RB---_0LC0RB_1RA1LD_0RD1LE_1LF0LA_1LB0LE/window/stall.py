import sys; ARG=sys.argv[1]; sys.argv=['x','1','1','1','16']; sys.path.insert(0,'.')
exec(open('/tmp/w/hill3.py').read().split('def score')[0])
R={'0110':'o','0010':'i','1100':'D'}
def jp(t):
    s=''.join(map(str,t)).rstrip('0'); s+='0'*((-len(s))%4)
    i=0
    while i+4<=len(s) and s[i:i+4] in TOK: i+=4
    return i//4, len(s)//4, s[i:i+12]
def run(Y,cap=400000):
    y=VX(M1); y.t=[int(c) for c in P+''.join(T[c] for c in Y)]; y.V(0,2047); y.t=y.t[1:]
    # weights of old word X (token index j) : e(j) = digits - D among first j tokens of X
    X=P+''.join(T[c] for c in Y); ts=[R[X[i:i+4]] for i in range(0,len(X),4)]
    e=[0]
    for t in ts: e.append(e[-1]+(-1 if t=='D' else 1))
    last=None; v=0
    while v<cap:
        y.V(0,1); v+=1
        j=jp(y.t)
        if j[:1]!=last:
            print('visit %6d junction token %3d/%3d e_old=%3s ctx %s'%(v,j[0],j[1], e[j[0]] if j[0]<len(e) else '-', j[2]))
            last=j[:1]
        if j[0]==j[1]: return v
print(run(ARG))
