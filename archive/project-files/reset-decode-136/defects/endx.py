import subprocess,re,sys
TM='1RB0RD_1LC1RE_0LD1LC_1RA0LA_1RF0RC_---1RA'
l=open('s1.txt').read().split(); s=l[3]; h=s.index('|')
head=int(l[2])
left=s[:h+1]   # up to and including '|'
def run(N,end,steps=3000):
    t=left+'1'*N+end+'0'*60
    open('mod.txt','w').write(' '.join(l[:3])+' '+t+'\n')
    o=subprocess.run(['./tr',TM,'mod.txt',str(steps)],capture_output=True,text=True).stdout
    if 'HALT' in o: return None
    e=o.split('END')[1].split(); tt=e[3]; i=tt.index('|'); cells=tt.replace('|','')
    # cells start at abs pos head-h
    lo=head-h
    return lo,cells
def endword(lo,cells,start=-60):
    r=cells[start-lo:].rstrip('0')
    # strip maximal prefix of period-4 1110 pattern (any phase)
    best=None
    m=re.match(r'^(1*0)?((?:1110)+)',r)
    if not m: return r
    return r[m.end():]
if __name__=='__main__':
    from collections import deque
    start='0'+'1'*6+'0'+'1'*6
    seen={}; Q=deque([start])
    while Q and len(seen)<60:
        e=Q.popleft()
        if e in seen: continue
        seen[e]={}
        for par in (0,1):
            res=run(60+par,e)
            if res is None: seen[e][par]='HALT'; continue
            e2=endword(*res); seen[e][par]=e2
            if e2 not in seen: Q.append(e2)
    for e,v in seen.items(): print(repr(e),'->',v)
