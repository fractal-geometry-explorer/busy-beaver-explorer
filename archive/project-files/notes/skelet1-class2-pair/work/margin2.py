# Margins of the digits below the cut at checkpoint 5000 against the rigorous-form loss bound
#   loss(cut+k) <= 2^(k+1)*L + (2^(k+1)-1)*B,  L = reference loss (symlog), B <= number of sweeps.
import pickle
it,a,b=pickle.load(open('abs_A_5000.pkl','rb')); TH=2**30
L=95101568; B=4468397
c=next(i for i,x in enumerate(it) if i>=6 and isinstance(x,tuple) and len(x)==3 and x[1]>=TH and x[2]>=TH)
worst=None
for k in range(0,40):
    i=c+k
    if i>=len(it): break
    x=it[i]
    if not(isinstance(x,tuple) and len(x)==3): print(k,'non-digit',x); continue
    m=min(x[1],x[2]); loss=2**(k+1)*L+(2**(k+1)-1)*B; r=m-loss
    lg=r.bit_length() if r>0 else -1
    print(k,x[0],'min',m.bit_length(),'loss',loss.bit_length(),'margin', ('2^%d'%(lg-1)) if r>0 else 'NEGATIVE')
    if worst is None or (r>0 and r.bit_length()<worst[1]) or r<=0: worst=(k,lg)
print('cut',c,'worst',worst)
