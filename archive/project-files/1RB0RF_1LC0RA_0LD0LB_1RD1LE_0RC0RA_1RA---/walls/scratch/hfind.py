# concrete search for wall-zone H forms at R2 start (state A, left ends 0100101)
import re,sys
T={('A',0):(1,1,'B'),('A',1):(0,1,'F'),('B',0):(1,-1,'C'),('B',1):(0,1,'A'),('C',0):(0,-1,'D'),('C',1):(0,-1,'B'),
   ('D',0):(1,1,'D'),('D',1):(1,-1,'E'),('E',0):(0,1,'C'),('E',1):(0,1,'A'),('F',0):(1,1,'A')}
HRE=re.compile(r'((?:10)*)1100101010((?:10)*)(?:01){12}((?:01)*)0100101$')
def run(left,right,state,maxsteps,maxhits=8):
    # tape as list, head index
    tape=[0]*2000+left+right+[0]*4000; h=2000+len(left); hits=[]
    for s in range(maxsteps):
        if state=='A' and tape[h-7:h]==[0,1,0,0,1,0,1]:
            L=''.join(map(str,tape[:h])).lstrip('0')
            mm=HRE.search(L)
            if mm and mm.group(1):
                hits.append((s,len(mm.group(1))//2,len(mm.group(2))//2,len(mm.group(3))//2,''.join(map(str,tape[h:h+60]))))
                if len(hits)>=maxhits: break
        k=(state,tape[h])
        if k not in T: return hits,'HALT'
        w,d,state=T[k]; tape[h]=w; h+=d
        if h<5 or h>len(tape)-5: return hits,'EDGE'
    return hits,'ok'
def bits(s): return [int(c) for c in s.replace(' ','')]
def mk(a,b,x,y,P,q,z,w,c):
    left=bits('1 0 0'+' 0 1'*a+' 0 1'*7+' 0'+' 0 1'*b+' 0 1'*5+' 1')  # G a b then U_R1 "1"? check
    right=bits(' 1 0'*x+' 0'+' 1 0'*y+' 0'+' 1 0'*P+' 0'+' 1 0'*q+' 0'+' 1 0'*z+' 0'+' 1 0'*w+' 0'+' 1 0'*c+' 1')
    return left,right
if __name__=='__main__':
    a,b,x,y,P,q,z,w,c=map(int,sys.argv[1:10])
    l,r=mk(a,b,x,y,P,q,z,w,c)
    hits,st=run(l,r,'B',3*10**6)
    print(st)
    for h in hits: print(h)
