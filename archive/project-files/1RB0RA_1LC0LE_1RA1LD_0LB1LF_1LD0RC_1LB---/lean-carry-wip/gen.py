import sys, pickle
sys.path.insert(0,'/home/user/busy-beaver-explorer/tools/py')
from bbtools.symtm import prove, rules_file
from proto2h import *
res=pickle.load(open('pref.pkl','rb'))
S,T=pickle.load(open('/root/w/tailtable8.pkl','rb'))
thms=[]
for (nm,i,name,cspec,sig,n,Fs,j,(k,_)) in res:
    t=S[i]; nt=S[j]; suf=t[k:]; pre=t[:k]; npre=nt[:len(nt)-len(suf)]
    ctx='R' if suf else '0^inf'
    txt,fin=prove(M,nm,start(name,cspec,pre,ctx),f"X {sigs(sig,n)} {fss(Fs)} {bits(npre)} {ctx}",rotate=True,count_first=True,max_seg=40,max_moves=2000000)
    thms.append(txt)
open('TailRules.lean','w').write(rules_file("Machine","H112769",thms,"tail runs"))
