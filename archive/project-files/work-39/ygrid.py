import sys
sys.path.insert(0,'.')
from sweeps import Sim
def parse(w):
    out=[]
    for tok in w.split():
        g,c=(tok.split('^')+['1'])[:2]
        if int(c)>0: out.append([(int(g),),int(c)])
    return out
NEV=int(sys.argv[3])
def first(word, maxmoves=400000):
    s=Sim(); s.side={'L':[[(0,),1]],'R':parse(word)}; s.d='R'; s.q='E'; s.w=(1,0); e=0
    for _ in range(maxmoves):
        r=s.move()
        if r=='halt': return 'H'
        if r=='turn' and s.d=='L' and s.side['R']!=[[(0,),1]]: return str(e)
        if r=='turn' and s.d=='R' and s.side['L']==[[(0,),1]]:
            e+=1
            if e>=NEV: return '.'
    return '?'
A=int(sys.argv[1]); Bm=int(sys.argv[2])
print('rows a=1..%d, cols b=1..%d'%(A,Bm))
for a in range(2,A+1,2):
    print('%3d '%a + ''.join(first(f"1 2^{a} 1^{b} 2") for b in range(1,Bm+1)), flush=True)
