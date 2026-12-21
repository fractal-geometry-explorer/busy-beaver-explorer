import sys, pickle, re
sys.path.insert(0,'/home/user/busy-beaver-explorer/tools/py')
from bbtools.symtm import prove
M='1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---'
S,T=pickle.load(open('/root/w/tailtable8.pkl','rb'))
def bits(s): return ' '.join(s)
def lev(a,b):
    a=str(a); b=str(b)
    return f"(110)^{a} 1 1 (100)^{b}" if b!='0' else f"(110)^{a} 1 1"
def target(sig,n,Fs,tl):
    parts=[]
    if sig=='C': parts.append('C>')
    elif sig=='Bv': parts.append(f'B> 1 0 (100)^{n}')
    else: parts.append(f'B> 0 0 (100)^{n}')
    for a,b in Fs:
        if a=='Q': parts.append(f"1 1 1 1 1 1 1 1 (100)^{b}")
        else: parts.append(lev(a,b))
    parts.append(bits(tl)); return 'X '+' '.join(parts)+' 0^inf'
def start(name,cspec,tl):
    if cspec[0]=='sym': a=f"(110)^c+{cspec[1]+6}"
    else: a=f"(110)^{cspec[1]+6}"
    return f"X A> {a} 1 1 {'1 0 0 ' if name=='Z1' else ''}{bits(tl)} 0^inf"
out=[]
for (t,name,cspec),(sig,n,Fs,nt) in T.items():
    i=S.index(t); j=S.index(nt)
    nm=f"tl{i}_{name[1]}" + ('' if cspec==('sym',2) else f"_{cspec[0]}{cspec[1]}")
    st=start(name,cspec,t); en=target(sig,n,Fs,nt)
    try:
        txt,fin=prove(M,nm,st,en,rotate=True,count_first=True,max_seg=40,max_moves=2000000)
        out.append(txt); print(nm,'ok',fin.steps,file=sys.stderr)
    except Exception as e: print(nm,'FAIL',e,file=sys.stderr)
    if len(sys.argv)>1 and len(out)>=int(sys.argv[1]): break
open('out.lean','w').write('\n'.join(out))
