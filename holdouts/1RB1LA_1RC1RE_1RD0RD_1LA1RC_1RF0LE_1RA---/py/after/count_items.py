"""How much of the old row is which pattern?  Reads the output of items.lean."""
import sys
n={'A':[0,0],'B':[0,0]}; run=best=total=0
for l in open(sys.argv[1]):
    p=l.split()
    if p and p[0]=='stop': total=int(p[2][2:])
    if len(p)<4 or l[0]!='i': continue
    k=p[2]
    if k in ('stockA','stockB'):
        a,keep,d=(11,20,2) if k=='stockA' else (27,40,4); r=(int(p[3])-keep)//a
        if r>0: n[k[-1]][0]+=1; n[k[-1]][1]+=d*r
    run=run+1 if k=='lev' and p[3]=='n=4' else 0; best=max(best,run)
print(total,'digits'); print('first pattern (rounds A):',n['A'][1],'digits in',n['A'][0],'stretches'); print('second pattern (rounds B):',n['B'][1],'digits in',n['B'][0],'stretches')
print('longest run of digits with the same block and no string between them:',best); print('the rest:',total-n['A'][1]-n['B'][1]-best)
