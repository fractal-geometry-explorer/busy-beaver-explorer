from tr import *
import re
CODE={'1011':0,'1101':1,'1010':2,'1100':3}
BR=['00110','001111011','001111010','1011']
def parse(tp,B):
    hi=max(c for c,v in tp.items() if v=='1')
    s=pr(tp,B,hi+1)
    for br in BR:
        if s.startswith(br): break
    else: return None,'bridge '+s[:12]
    i=len(br); toks=[br]
    if br=='00110': toks.append('b'+s[i]); i+=1
    while i<len(s):
        rest=s[i:]
        if rest[:4] in CODE and len(rest)>=4: toks.append('w%d'%CODE[rest[:4]]); i+=4; continue
        if rest.startswith('111101') and len(rest)>=7: toks.append('g'+rest[6]); i+=7; continue
        # end shapes
        if rest in ('1','01011','11','011','0101','01'): toks.append('end'+rest); i=len(s); break
        return None,'stuck at %d: %s'%(i,rest[:16])
    return toks,None
if __name__=='__main__':
    import sys
    bad=0; tot=0
    for i,j in enumerate(J):
        if j['n']<175: continue
        jj,tp=load(i); B=j['B']
        for e in range(int(sys.argv[1])):
            if e%2==0:
                toks,err=parse(tp,B); tot+=1
                if err: bad+=1; print(i,j['n'],'ev',e,err) if bad<15 else None
            r=run(tp,B,'D',B,1)
            if r[0]!='EV': print('halt?',r); break
    print('states',tot,'bad',bad)
