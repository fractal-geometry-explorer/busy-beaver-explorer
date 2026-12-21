"""Merger table for the base-4 wall counter 1RB1LA_0LC0RE_1LD1LB_1RE1LF_1RC0RA_0RC---.
Every exact digit-model case: [BIG]w [B]y [0]S1 [r]S3 (nxt) [BIG] E, or the left-end variant 0^inf [B]y ... ;
the carry from z makes x = [0]S1 merge into y. Sweeps (symbolic machine runs, digits.py) until every wall is
standard again (STD) or the run halts / leaves the vocabulary. 'BIG' runs are concrete 10^6 (abstracted by the
window cache as variables, so one case covers every large value)."""
import sys, itertools, multiprocessing as mp
sys.path.insert(0,'/mnt/project-files/wc4-merger')
from ubirth import fate, compress, BIG
PH=('S0','S1','S2','S3')
def cases():
    for left in ['end']+list(PH):
        for y in ('S',)+PH:
            for B in (0,1,2,BIG):
                if left=='end' and B==BIG: continue
                for r in (0,1,2,3,4,5,6,BIG):
                    for nxt in [None]+[(q,s) for q in PH for s in (0,1,2,3,BIG)]:
                        yield left,y,B,r,nxt
def one(c):
    left,y,B,r,nxt=c
    dig=([] if left=='end' else [(left,BIG)])+[(y,B),('S1',0),('S3',r)]+([nxt] if nxt else [])
    res,i,p=fate((False,dig,BIG,'E'),maxsw=600)
    return c,res,i,compress(p)[:160]
if __name__=='__main__':
    cs=list(cases()); print(len(cs),'cases',flush=True)
    with mp.Pool(4) as pool:
        for c,res,i,p in pool.imap(one,cs,chunksize=20):
            left,y,B,r,nxt=c
            f=lambda v: 'N' if v==BIG else str(v)
            nx='-' if nxt is None else f'{nxt[0]}:{f(nxt[1])}'
            print(res,i,left,y,f(B),f(r),nx,'|',p,flush=True)
