exec(open('ent.py').read().split('for st in')[0])
def wsx(t,n=20): w=''.join(map(str,t[:4*n])); return ' '.join(w[i:i+4] for i in range(0,len(w),4))
BW=['0011','0001','0111']
# up-counter: 1011 ds 1011 U where U fills all words, then blank
for k in [1,2,3]:
  for nU in [2,3]:
    ds=[2]*k
    v=3**nU-3  # U = 3v-ish: digits 0,2,2,... top
    U=''.join(UB[(v//3**i)%3] for i in range(nU))
    t=[int(c) for c in '1011'+''.join(BW[d] for d in ds)+'1011'+U]
    print('k',k,'U',U)
    for trip in range(12):
        st,t=send('F',t)
        print('  ',trip,st,wsx(t))
        if st!='C': break
