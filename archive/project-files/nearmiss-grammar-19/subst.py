import sys, time, math
from tgram import Tlog, TL_owner
T=Tlog(); TL_owner[0]=T
T.extend_to(10**int(sys.argv[1]))
names=[e[4] for e in T.ev]
abbrev={'z_round':'r','z_restart':'R','plant':'p','spawn_zp_even':'e','spawn_zp_odd':'o','merge_zpz':'m','merge_zp1':'n'}
word=''.join(abbrev.get(x,'?') for x in names)
print(len(word), 'events; letters', {ch:word.count(ch) for ch in set(word)})
for n in (1,2,4,8,12,16,24,32,48,64):
    print(n, len({word[i:i+n] for i in range(len(word)-n+1)}))
# R sequence ratios
Rs=[ (T.cb[j], e[2]) for j,e in enumerate(T.ev) if e[4]=='z_restart']
cs=[c for c,_ in Rs if c>0]
rat=[cs[i+1]/cs[i] for i in range(len(cs)-1)]
print('z_restart events',len(cs),'log3 growth per event: mean',sum(math.log(x,3) for x in rat)/len(rat))
print('distinct rounded ratios (2 decimals) among last 200:',len({round(x,2) for x in rat[-200:]}))
