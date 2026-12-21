import re,sys
def conv(tape):
    tape=tape.replace(' (01)^3 10110 ','|').replace('(011)^','')
    tape=re.sub(r' \(101\)\^(\d+) 010110110 ',r' T\1 ',tape)
    toks=tape.split()
    # run-length repeated '|n' tokens
    out=[];i=0
    while i<len(toks):
        j=i
        while j+1<len(toks) and toks[j+1]==toks[i]: j+=1
        out.append(toks[i]+('x%d'%(j-i+1) if j>i else '')); i=j+1
    return out
if __name__!="__main__": raise SystemExit
prevk=None;prev=None
for l in open(sys.argv[1]):
    if '|' not in l: continue
    t,tape=l.split('|',1)
    toks=conv(tape)
    key=tuple(re.sub(r'\d+','#',x) for x in toks[:4])+tuple(toks[4:])
    if key!=prevk:
        if prev: print('  ',prev[0],' '.join(prev[1])[:200])
        print('->',t.split()[0],' '.join(toks)[:200])
    prevk=key;prev=(t.split()[0],toks)
