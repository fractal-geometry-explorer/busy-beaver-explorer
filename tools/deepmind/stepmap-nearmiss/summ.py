import sys,re,json
def parse(line):
    kind,i,rest=line.split(' ',2)
    arrs=re.findall(r'#\[([^\]]*)\]',rest)
    h=[int(x) for x in arrs[0].split(',')]; f=[int(x) for x in arrs[1].split(',')]
    hist={}
    for k,c in enumerate(h):
        if c: hist.setdefault(k//64,{})[k%64]=c
    return kind,int(i),hist,f
if __name__=='__main__':
    for l in open(sys.argv[1]):
        if l.startswith(('END','HALT')):
            kind,i,hist,f=parse(l.strip())
            print(kind,i)
            tot={}
            for o,d in hist.items():
                for k,c in d.items(): tot[k]=tot.get(k,0)+c
            print(' total by d:',sorted(tot.items())[:12])
            print(' first step reaching d:',[(d,s) for d,s in enumerate(f) if s][:10])
