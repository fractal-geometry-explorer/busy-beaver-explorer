import sys
sys.argv=['x','4','4','1000000','3000000','2']
src=open('ngw.py').read().split("if __name__=='__main__':")[0]
exec(src)
cur=[None]; par={}
origadd=W.addloc
def addloc(s,l):
    if l not in s.loc: par[l]=cur[0]
    origadd(s,l)
    h=l[0]
    bad = (h[0]=='D' and isinstance(h[2],int) and h[2]%2==0) or (h[0]=='D' and isinstance(h[2],tuple) and h[2][1]%2==0) or (h[0]=='S' and ((isinstance(h[1],int) and h[1]%2==0) or (isinstance(h[1],tuple) and h[1][1]%2==0)))
    if bad:
        x=l; chain=[]
        while x is not None and len(chain)<12: chain.append(x); x=par.get(x)
        for c in chain[::-1]: print(c)
        raise SystemExit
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
B.run()
