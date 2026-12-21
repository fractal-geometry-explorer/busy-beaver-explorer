from stop import *
def macros(log,B,start=0):
    out=[]; k=start
    while k<len(log):
        h,s,c=log[k]; sc=s+c
        if sc in ('F1','D1'):
            k2=k
            while k2<len(log) and log[k2][1]+log[k2][2]==sc: k2+=1
            out.append('%s%d@%d'%('F<' if sc=='F1' else 'D>',k2-k,h-B)); k=k2; continue
        seq=[]
        k2=k
        while k2<len(log) and log[k2][1]+log[k2][2] not in ('F1','D1'): seq.append(log[k2][1]+log[k2][2]); k2+=1
        s=' '.join(seq)
        s=s.replace('D0 A1 E1 B1','W').replace('D0 A0 B0 C1','S').replace('D0 A0 B0 C0','T').replace('F0','f')
        import re
        s=re.sub(r'W( W)+',lambda m:'W%d'%(m.group(0).count('W')),s)
        out.append('[%s]@%d'%(s,h-B)); k=k2
    return out
if __name__=='__main__':
  import sys
  for i in map(int,sys.argv[1:]):
    j,B,t0,t,tp,log,w=at_stop(i)
    print(i,'n',j['n']); print('  ',' '.join(macros(log,B,0)))
