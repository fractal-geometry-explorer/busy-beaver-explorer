PH={'S0':0,'S1':1,'S2':2,'S3':3}
def life(p,a): return 4*(a+(p>=2))+2-p
def K(y,x): return (PH[y[0]]+x[1]+(PH[x[0]]>=2))%4 if y[0] in PH and x[0] in PH else None
def Dl(x,z): return life(PH[z[0]],z[1])-4*life(PH[x[0]],x[1])+PH[z[0]] if x[0] in PH and z[0] in PH else None
def sh(d): return ' '.join(f'[{k}]{s}' for s,k in d)
