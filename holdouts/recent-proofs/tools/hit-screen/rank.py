import re,sys
R=re.compile(r'(\w{6}_[\w-]{6}_[\w-]{6}_[\w-]{6}_[\w-]{6}_[\w-]{6}) (\d) (cut (-?\d+) in (\w) out (\w) trips (\d+) hits (\d+) lasthit (\S+) ctxhit (\d+) ctxnorm (\d+) haltH (\d+)/(\d+) haltN (\d+)/(\d+))')
W=re.compile(r'([\w-]{6}(?:_[\w-]{6}){5}) \d wide');t=open(sys.argv[1]).read();wide=set(W.findall(t));rows=[]
R=re.compile(R.pattern.replace(r'(\w{6}_',r'([\w-]{6}_'))
for x in R.findall(t):
    a=int(x[11])/int(x[12]);c=int(x[13])/int(x[14]);rows.append((a,c,x[0],x[1]+' '+x[2],int(x[7]),int(x[6]),float(x[8])))
print(len(wide),'wide;',len({r[2] for r in rows}),'with hits;',len(rows),'rows;',len({r[2] for r in rows if r[0]>0}),'with some halting hit word')
b={}
for r in rows:
    if r[0]>=.05 and r[1]<=.002 and r[4]>=4: b.setdefault(r[2],[]).append(r)
for m,l in sorted(b.items(),key=lambda z:-max(r[0] for r in z[1])):
    r=max(l);print(m,len(l),'cuts | %.2f'%r[0],r[3])
