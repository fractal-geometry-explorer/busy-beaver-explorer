from mutlib import *
import itertools
def rt(s,maxs=10**6):
    tape=list(map(int,s))+[0]*10; p=1; st=1; k=0
    while k<maxs:
        if p<1: return ''.join(map(str,tape)).rstrip('0'),st
        key=(st,tape[p])
        if key not in tr: return 'HALT',p
        a,d,ns=tr[key]; tape[p]=a; p+=d; st=ns; k+=1
    return 'TO',None
E={'x':'111','y':'110'}
def comp(T): return ' '.join({'111':'x','110':'y'}.get(w,w) for w in T) if T else 'UNPARSE'
for pred in 'xy':
  for W in ['','x','y','xx','xy','yx','yy','xxx','yyy','xyx','yxy']:
    s='0'+'111'*3+E[pred]+'10'+''.join(E[c] for c in W)+'0'+'111'*4+'00'+'1'
    r,st=rt(s)
    print(pred,'10',W or '-','0', '->', r if r in('HALT','TO') else comp(tok(r[1:]+'1' if not r.endswith('1') else r[1:])), st)
