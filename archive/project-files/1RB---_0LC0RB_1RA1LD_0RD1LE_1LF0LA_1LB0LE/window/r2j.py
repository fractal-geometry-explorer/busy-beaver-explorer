import sys, random; sys.path.insert(0,'.')
from vx import VX,M1,Halt
T={'a':'0110','b':'0010','D':'1100'}
J=sys.argv[4].split(',')
random.seed(int(sys.argv[1])); N=int(sys.argv[2]); L=int(sys.argv[3])
st={}; ex={}
for _ in range(N):
    parts=[''.join(T[random.choice('abD')] for _ in range(random.randint(0,L))) for _ in range(3)]
    j1,j2=random.choice(J),random.choice(J)
    X=(j1+parts[1]+j2+parts[2]) if sys.argv[5:]==['head'] else parts[0]+j1+parts[1]+j2+parts[2]
    y=VX(M1); y.t=[int(c) for c in X]; r='ok'
    try:
        for v in range(3000): y.V(0,1)
    except Halt as h: r='HALT'
    except RecursionError: r='rec'
    st[r]=st.get(r,0)+1; ex.setdefault(r,(parts,j1,j2))
print(st, ex.get('HALT'))
