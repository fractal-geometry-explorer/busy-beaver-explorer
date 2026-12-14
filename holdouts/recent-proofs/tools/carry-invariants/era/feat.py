import re,json,sys
def parse_show(s):
    toks=s.split()
    n,nw=re.match(r'N=(\d+)\((\d+)\)',toks[0]).groups()
    ws=[tuple(map(int,re.match(r'[ZWU](\d+)\((\d+)\)',t).groups())) for t in toks[1:]]
    return int(n),int(nw),ws
def carries(ws):
    """carry arriving at each word when Z gets 1 (unit-by-unit nesting collapsed into totals)"""
    c=1; out=[]
    for v,k in ws:
        out.append(c)
        tot=v+c; c=3*(tot>>k) if k else 3*c
    return out,c
def feats(s):
    n,nw,ws=parse_show(s)
    cin,cout=carries(ws)
    v,k=ws[-1]
    return dict(npairs=(len(ws)-1)//2,lastw=k,lastv=v,lastfull=(v==(1<<k)-1) if k else None,cin_last=cin[-1],
                empties=[i for i,(v,k) in enumerate(ws) if k==0],zw=ws[0][1],n3=n%9,nw=nw)
if __name__=='__main__':
    d=json.load(open('real0LB.json'))
    for r in d['eras'][5:]:
        f=feats(r['last']); print(f['npairs'],f['lastw'],f['lastv'],(1<<f['lastw'])-f['lastv'],f['cin_last'],f['empties'][:6],f['zw'])
