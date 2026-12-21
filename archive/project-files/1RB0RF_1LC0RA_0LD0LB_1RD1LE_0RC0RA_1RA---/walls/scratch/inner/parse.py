import re,sys
meta=[eval(l) for l in open('trip_meta.txt')]
NP=re.compile(r'((?:10)*)1001((?:01)*)001010')
BP=re.compile(r'((?:10)*)1001((?:01)*)001001((?:01)*)001010')
OP=re.compile(r'((?:10)*)1001((?:01)*)00101001((?:01)*)001010')
import collections; cnt=collections.Counter()
for line,mt in zip(open(sys.argv[1]),meta):
    step,st,tape=line.split()
    r=tape.split('|')[1]; i=0; pairs=[]
    while True:
        mo=OP.match(r,i)
        if mo: pairs.append(('ODD',len(mo.group(1))//2,len(mo.group(2))//2,len(mo.group(3))//2)); i=mo.end(); continue
        mb=BP.match(r,i); mn=NP.match(r,i)
        if mn and (not mb or mn.end()<=mb.end()):
            pairs.append((len(mn.group(1))//2,len(mn.group(2))//2)); i=mn.end(); continue
        if mb:
            pairs.append(('BAD',len(mb.group(1))//2,len(mb.group(2))//2,len(mb.group(3))//2)); i=mb.end(); continue
        break
    odd=[j for j,p in enumerate(pairs) if p[0]=='ODD']
    bad=[j for j,p in enumerate(pairs) if p[0]=='BAD']
    nxt=pairs[bad[0]+1] if bad and bad[0]+1<len(pairs) else None
    ok = bool(bad) and nxt is not None and nxt[0]>=10 and nxt[1]>=1 and pairs[bad[0]][2]>=1 and pairs[bad[0]][3]>=3
    key=('bad' if bad else 'odd' if odd else 'none', ok, len(bad)+len(odd))
    cnt[key]+=1
    if not ok and cnt[key]<=4: print(key,mt[3:8],st,pairs[:6],'rest:',r[i:i+60])
print(cnt)
