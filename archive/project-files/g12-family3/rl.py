from ov import *
import re
def rlz(s):
    out=[]
    for m in re.finditer(r'1+|0+',s):
        g=m.group(); out.append(('1' if g[0]=='1' else '0')+('^%d'%len(g) if len(g)>1 else ''))
    return ' '.join(out)
def words(s):
    # compress repeated 4-cell words
    return re.sub(r'((1100|0111|1011|1110|1101|1010){1})(\2){2,}', lambda m: '(%s)^%d'%(m.group(2),len(m.group(0))//4), s)
if __name__=='__main__':
  import sys
  for i in map(int,sys.argv[1:]):
    j,B,e,t0,tp,log,end=find_overflow(i)
    a=B-40; b=max(max(t0),max(tp))+2
    print(i,'n',j['n'],'B',B,'start',a)
    print('  before:',words(pr(t0,a,B)),'|',words(pr(t0,B,b)))
    print('  after: ',words(pr(tp,a,B)),'|',words(pr(tp,B,b)))
