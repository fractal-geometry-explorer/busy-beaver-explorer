import sys,itertools
import os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'py')); import stack
def parse(M):
    s=''.join(map(str,M)); i=0; toks=[]
    while i<len(s):
        if s[i:i+2]=='13': toks.append('X'); i+=2
        elif s[i:i+2]=='14': toks.append('Y'); i+=2
        else: toks.append(s[i]); i+=1
    out=[]; j=0; gap=0
    while j<len(toks):
        if toks[j]=='X': gap+=1; j+=1; continue
        if toks[j]=='Y': j+=1; continue
        k=j
        while k<len(toks) and toks[k] not in 'XY': k+=1
        out.append((gap,''.join(toks[j:k]))); gap=0; j=k
    return out,gap
PH=['31','11','3','1']
rows=[]
for f1,f2 in itertools.product(PH,PH):
  for g in range(0,5):
    A,B=7,40
    c=1 if f1[0]=='3' else 4
    w='13'*A+f1+'13'*g+f2+'13'*B
    cc,M=c,[int(ch) for ch in w]; hist=[]
    for p in range(400):
        fr,tail=parse(M)
        hist.append(' '.join('[%d]%s'%x for x in fr)+' [%d]'%tail)
        if p>0 and len(fr)<=1: break
        r=stack.pass_map(cc,M)
        if isinstance(r,str): hist.append('HALT'); break
        cc,M=r
    rows.append((f1,g,f2,c,len(hist)-1,hist[0],hist[-1]))
with open('meeting_table.txt','w') as f:
    f.write('# two fronts f1 [g] f2 between runs (13)^7 and (13)^40, start c=1 if f1 blocks else 4; run pass_map until one front is left\n# f1 g f2 c trips  start -> end   ([n]w = n copies of 13 then front word w)\n')
    for r in rows: f.write('%s %d %s %d %3d  %s  ->  %s\n'%r)
print(open('meeting_table.txt').read()[:3500])
