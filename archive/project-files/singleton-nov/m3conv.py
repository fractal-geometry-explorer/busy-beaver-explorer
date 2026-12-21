import sys,re
def conv(tape):
    tape=tape.replace(' (01)^3 10110 ','|').replace('(011)^','')
    tape=re.sub(r' \(101\)\^(\d+) 010110110 ',r' T\1 ',tape)
    toks=tape.split()
    out=[];i=0
    while i<len(toks):
        j=i
        while j+1<len(toks) and toks[j+1]==toks[i]: j+=1
        out.append(toks[i]+('x%d'%(j-i+1) if j>i else '')); i=j+1
    return out
if __name__=='__main__':
    for l in sys.stdin:
        t,tape=l.split('|',1)
        if not tape.startswith('C0'): continue
        print(t.split()[0],' '.join(conv(' '+tape[2:])),flush=True)
