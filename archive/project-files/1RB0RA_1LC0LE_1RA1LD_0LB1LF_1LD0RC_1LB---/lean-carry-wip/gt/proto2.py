import sys, pickle
sys.path.insert(0,'/home/user/busy-beaver-explorer/tools/py')
from bbtools.symtm import prove, ProofError
M='1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---'
S,T=pickle.load(open('/root/w/tailtable8.pkl','rb'))
def bits(s): return ' '.join(s)
def lev(a,b):
    return f"(110)^{a} 1 1 (100)^{b}" if str(b)!='0' else f"(110)^{a} 1 1"
def sigs(sig,n):
    return 'C>' if sig=='C' else f'B> 1 0 (100)^{n}' if sig=='Bv' else f'B> 0 0 (100)^{n}'
def fss(Fs): return ' '.join("1 1 1 1 1 1 1 1 (100)^%s"%b if a=='Q' else lev(a,b) for a,b in Fs)
def start(name,cspec,pre,ctx):
    a=f"(110)^c+{cspec[1]+6}" if cspec[0]=='sym' else f"(110)^{cspec[1]+6}"
    return f"X A> {a} 1 1 {'1 0 0 ' if name=='Z1' else ''}{bits(pre)} {ctx}"
res=[]
for (t,name,cspec),(sig,n,Fs,nt) in T.items():
    i=S.index(t); j=S.index(nt)
    nm=f"tl{i}_{name[1]}" + ('' if cspec==('sym',2) else f"_{cspec[1]}")
    done=None
    for k in range(0,len(t)+1):
        suf=t[k:]
        if suf and not nt.endswith(suf): continue
        ctx='R' if suf else '0^inf'
        pre=t[:k]; npre=nt[:len(nt)-len(suf)]
        try:
            txt,fin=prove(M,nm,start(name,cspec,pre,ctx),f"X {sigs(sig,n)} {fss(Fs)} {bits(npre)} {ctx}",rotate=True,count_first=True,max_seg=40,max_moves=2000000)
            done=(k,len(txt)); break
        except ProofError as e: pass
    print(nm,i,j,done,file=sys.stderr)
    res.append((nm,i,name,cspec,sig,n,Fs,j,done))
pickle.dump(res,open('pref.pkl','wb'))
