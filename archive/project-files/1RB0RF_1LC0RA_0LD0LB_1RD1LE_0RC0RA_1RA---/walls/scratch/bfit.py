import re,sys
import hfind as H
from hfind import bits
def mk(a,b,x,y,P,q,z,w,c):
    left=bits('1 0 0'+' 0 1'*a+' 0 1'*7+' 0'+' 0 1'*b+' 0 1'*5+' 0 1 1')
    right=bits(' 1 0'*x+' 0'+' 1 0'*y+' 0'+' 1 0'*P+' 0'+' 1 0'*q+' 0'+' 1 0'*z+' 0'+' 1 0'*w+' 0'+' 1 0'*c+' 1')
    return left,right
PR=re.compile(r'((?:10)*)1001((?:01)*)001010')
def pairs(r):
    out=[];i=0
    while True:
        m=PR.match(r,i)
        if not m: break
        out.append((len(m.group(1))//2,len(m.group(2))//2)); i=m.end()
    return out,r[i:i+30]
def run2(left,right,state,maxsteps):
    tape=[0]*3000+left+right+[0]*6000; h=3000+len(left)
    for s in range(maxsteps):
        if state=='A' and tape[h-7:h]==[0,1,0,0,1,0,1]:
            L=''.join(map(str,tape[:h])).lstrip('0')
            mm=H.HRE.search(L)
            if mm and mm.group(1):
                return s,len(mm.group(1))//2,len(mm.group(2))//2,len(mm.group(3))//2,pairs(''.join(map(str,tape[h:])).rstrip('0')), L[:len(L)-len(mm.group(0))]
        k=(state,tape[h])
        if k not in H.T: return 'HALT',s
        w,dd,state=H.T[k]; tape[h]=w; h+=dd
    return None
