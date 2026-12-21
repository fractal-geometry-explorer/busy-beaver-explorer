from comp import analyse
import sys, itertools
TOK={'a':'10','t0':'1000','t1':'1100','t2':'0100','z0':'0','z1':'1'}
TOP='0000100'   # blank then top word 100
res={}; 
def explore(toks,depth,out):
    w=''.join(TOK[t] for t in toks)
    r=analyse(w)
    if r!='need': out.append((toks,r)); return
    rt=analyse(TOP+w)   # close with the top
    out.append((['T']+toks,rt))
    if depth==0: return
    for t in TOK: explore([t]+toks,depth-1,out)
