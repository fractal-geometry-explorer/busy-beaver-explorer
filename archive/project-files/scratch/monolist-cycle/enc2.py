import sys,re
from enc import enc
def parse(tape):
    s=enc(tape)
    m=re.fullmatch(r'10((?:dc*)+)0(c+)11',s)
    if not m: return None
    ents=[len(x) for x in m.group(1).split('d')[1:]]
    return ents,len(m.group(2))
if __name__=='__main__':
    prev=None
    for line in open(sys.argv[1]):
        p=line.split(); r=parse(p[3])
        if r is None: print(p[0],'NOPARSE',enc(p[3])[:60]); continue
        e,N=r
        print(p[0],'len',len(e),'N',N,'sum',sum(e),'odd',sum(x%2 for x in e), e[:25])
