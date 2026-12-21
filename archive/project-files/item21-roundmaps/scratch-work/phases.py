import sys,re
from sim3 import *
from trace import rle
def shapes(m,word,maxn=10**7):
    T=parse(m); tape=dict((i,int(c)) for i,c in enumerate(word) if c=='1'); h=0;q='E';n=0;lastd=None
    out=[]
    while n<maxn:
        s=tape.get(h,0); t=T[(q,s)]
        if t is None: out.append((n,'HALT','')); break
        w,d,q2=t
        if d!=lastd:
            lo=min(min(tape),h); hi=max(max(tape),h)
            st=''.join(('[%s>'%q if i==h else '')+str(tape.get(i,0)) for i in range(lo-1,hi+2))
            r=rle(st)
            out.append((n,re.sub(r'\^\d+','^#',r),r))
        lastd=d
        if w: tape[h]=1
        else: tape.pop(h,None)
        h+=d;q=q2;n+=1
        if q=='E' and h<min(tape): out.append((n,'END',decode(''.join(str(tape.get(i,0)) for i in range(h,max(tape)+1))))); break
    # collapse runs of periodic shape sequences
    res=[];i=0
    while i<len(out):
        # find period P<=6 repeating from i
        best=None
        for P in range(1,7):
            j=i
            while j+P<len(out) and out[j+P][1]==out[j][1]: j+=1
            reps=(j-i)//P
            if reps>=2 and (best is None or reps*P>best[0]*best[1]): best=(reps,P)
        if best:
            reps,P=best
            res.append(('LOOP x%d period %d'%(reps+1,P),out[i:i+P], out[i+reps*P]))
            i+=reps*P+P
        else:
            res.append(out[i]); i+=1
    for r in res:
        if isinstance(r[0],str):
            print(r[0]); 
            for o in r[1]: print('    ',o[0],o[2][:150])
        else: print(r[0], r[2][:150] if len(r)>2 else r[1])
if __name__=='__main__':
    shapes(M3 if sys.argv[1]=='3' else M2, eval(sys.argv[2]))
