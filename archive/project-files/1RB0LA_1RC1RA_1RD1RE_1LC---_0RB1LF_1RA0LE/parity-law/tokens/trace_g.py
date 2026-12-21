import sys
sys.argv=['x','4','4','1000000','3000000','2']
src=open('ngw.py').read().split("if __name__=='__main__':")[0]
exec(src)
cur=[None]; par={}
def isbad(g):
    for a,b in zip(g,g[1:]):
        if a!=END and b!=END and isinstance(a[0],int) and a[0]%2==0 and a[1]==2 and b[0]==1 and b[1] is not None: return True
    return False
origR=W.addR
def addR(s,g):
    if g not in s.RG and isbad(g):
        print('gram',g,'from',cur[0]); 
        x=cur[0]; chain=[]
        while x is not None and x!=('seed',) and len(chain)<10: chain.append(x); x=par.get(x)
        for c in chain[::-1]: print('  ',c)
        raise SystemExit
    origR(s,g)
W.addR=addR
origadd=W.addloc
def addloc(s,l):
    if l not in s.loc: par[l]=cur[0]
    origadd(s,l)
W.addloc=addloc
origp=W.process
def process(s,loc):
    cur[0]=loc; origp(s,loc)
W.process=process
B=W()
cells=[0]*200; h=100; tot=0
cells,h,kind,k=run_to_next(cells,h,0); tot+=k
while tot<3000000:
    if tot>=1000000: cur[0]=('seed',); B.seed(from_tape(cells,h,kind))
    cells,h,kind,k=run_to_next(cells,h,3 if kind=='D' else 2); tot+=k
print('seed ok')
B.run()
