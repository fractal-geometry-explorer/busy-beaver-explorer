from inst import *
seen=pickle.load(open('seen1000000.pkl','rb'))
U=collections.Counter(); bad=0
for i,t in enumerate(seen):
    g,ins=ev(t)
    if g!=M.G(t): bad+=1
    for x in ins: U[x]+=1
    if i%100000==0: print(i,len(U),len(memo),flush=True); 
    if len(memo)>3000000: memo.clear()
print('mismatch',bad)
pickle.dump(U,open('inst_real.pkl','wb'))
print(len(U))
for k,v in sorted(U.items(),key=lambda kv:kv[1])[:40]: print(v,k)
