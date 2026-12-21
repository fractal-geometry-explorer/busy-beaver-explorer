from h import *
import sys
Ytests=['0101','1','1101','01010100101','1010110100101','100101','0101001010100101','1010101101','11010100101','1101001010100101','010100101','11001010101','01001010101']
W={'t':'1010','d0':'01010','d1':'11010','a0':'01001010','a1':'11001010','e0':'0100010','e1':'1100010','e2':'0100110','e3':'1100110','bp':'10','bq':'010','E0':'010001010','E1':'110001010','E2':'010011010','E3':'110011010'}
def w(u): return ''.join(W[x] for x in u.split('+')) if u else ''
def findlaw(T,u,k,maxj=20):
    for mk in ['','10','010']:
        for j in range(0,maxj+1):
            v=None; ok=True
            for Y in Ytests:
                r=run(T,u+Y,k)
                if not isinstance(r,list): ok=False;break
                r=St(r); Yj=run(T,mk+Y,j)
                if not isinstance(Yj,list): ok=False;break
                Yj=St(Yj)
                if not r.endswith(Yj): ok=False;break
                vv=r[:len(r)-len(Yj)]
                if v is None: v=vv
                elif v!=vv: ok=False;break
            if ok: return ({'':'run','10':'insP','010':'insQ'}[mk],j,v)
    return None
L49=parse('1RB0RC_1LC1RE_0LE0LD_1LC0LB_0RA0RF_1RA---')
if __name__=='__main__':
    for u in sys.argv[1:]:
        print(u, [(k,findlaw(S,w(u),k)) for k in range(1,9)])
