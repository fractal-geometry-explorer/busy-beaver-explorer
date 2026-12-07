# Builds TCGenH.v from busycoq's verify/PR_TranslatedCounter.v (BB6 69c20cb). Run inside busycoq's verify/.
L=open('PR_TranslatedCounter.v').read().split('\n')
def rng(a,b): return set(range(a-1,b))
drop=rng(1666,1674)
i=2634
while not L[i].startswith('Qed.'): i+=1
drop|=rng(2613,i+1)
out=[l for k,l in enumerate(L[:3932]) if k not in drop]
s='\n'.join(out)+'\nEnd Gen.\n'
s=s.replace('From BusyCoq Require Import Individual62 ES_v3.','From BusyCoq Require Import Individual62 ES_v3 Compat820.')
old='    l <* [1;1;0] <* [0] <* [1;1] <* [0] <* [1;1;1;0] <* [1;1;1;0;1;1;1;1;0] <* [1;0] {{C}}> [0;0;0;0;0;0;0] *> r -[tm]->*'
assert old in s
s=s.replace(old,old.replace('[0;0;0;0;0;0;0] *> r','[0;0;0;0;0;0;0;0;0] *> r'))
old2='RecT (S2T (k :: ks) l <* [1;1]) TLone [] D3 ([0;0;0;0;0;0;0] *> r) -->*'
assert old2 in s
s=s.replace(old2,'RecT (S2T (k :: ks) l <* [1;1]) TLone [] D3 ([0;0;0;0;0;0;0;0;0] *> r) -->*')
open('TCGenH.v','w').write(s)
