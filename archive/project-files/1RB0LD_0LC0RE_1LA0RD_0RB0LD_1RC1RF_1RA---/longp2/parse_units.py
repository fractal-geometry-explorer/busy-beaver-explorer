import re,sys,sim
L3='(?:0001|0101)'; L2='(?:0010|1010)'; L1='(?:0100|0101)'; L0='(?:1000|1010)'
UF=re.compile(r'(%s*)(?:1010(%s*(?:0011|1011))|1011())(%s*)0110(%s*)1101$'%(L3,L2,L1,L0))
UH=re.compile(r'(%s*)0110(%s*)1101$'%(L1,L0))
def val(s,zero):
    b=''.join('0' if s[j:j+4]==zero else '1' for j in range(0,len(s),4)); return b
def parse(left):
    w=left; units=[]
    while w:
        m=UF.search(w)
        if m and m.start()<len(w):
            l2=m.group(2) if m.group(2) is not None else ''
            l2=l2[:-1]+'0' if l2 else ''
            units.append(('F',val(m.group(1),'0001'),val(l2,'0010'),val(m.group(4),'0100'),val(m.group(5),'1000')))
            w=w[:m.start()]; continue
        m=UH.search(w)
        if m and m.start()<len(w):
            units.append(('H','','',val(m.group(1),'0100'),val(m.group(2),'1000'))); w=w[:m.start()]; continue
        break
    return units,w
if __name__=='__main__':
    L=[l for l in open(sys.argv[1]).read().split('\n') if l.startswith('P2 ')]
    for l in L:
        m=re.match(r'P2 t=(\d+) a=(\d+) lo=(-?\d+).*ctx=(\d*)\|(\d+)',l)
        t,a,lo,left,right=m.groups()
        if left.endswith('001'): continue
        units,rest=parse(left)
        s,st,mn,_=sim.excursion(left,right)
        def fmt(b): 
            if not b: return '-'
            v=int(b,2); return '%d/%d'%(v,len(b)) 
        print('%.1e st=%5d rest=%-6s '%(int(t),st,rest[-6:]),' | '.join('%s:%s,%s,%s,%s'%(u[0],fmt(u[1]),fmt(u[2]),fmt(u[3]),fmt(u[4])) for u in reversed(units)))
