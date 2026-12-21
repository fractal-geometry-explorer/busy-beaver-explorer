"""Drift of neighbouring digits in a digit-model state. For digit x (phase p, run a): L = 4(a+[p>=2]) + 2 - p carries
until x merges (an S1 of run 0 taking a carry).  For neighbours x z (z to the right, lower): x's merge comes after
T = 4 L_x - p_z carries into z, so Delta = L_z - T = L_z - 4 L_x + p_z is fixed while both live.  The merge of x
makes a U (the only route to a halt in the merger table) when K(y,x) = phase(y)+run(x)+[x>=S2] = 1 mod 4, and it
can halt only when Delta in {2, 6, 10} (z's run 0..2 at that moment)."""
import sys, json
PH={'S0':0,'S1':1,'S2':2,'S3':3}
def L(p,a): return 4*(a+(p>=2))+2-p
def analyse(digits):
    rows=[]
    for i in range(1,len(digits)-1):
        (y,ry),(x,rx),(z,rz)=digits[i-1],digits[i],digits[i+1]
        if x not in PH or z not in PH: continue
        K=(PH[y]+rx+(PH[x]>=2))%4 if y in PH else None
        d=L(PH[z],rz)-4*L(PH[x],rx)+PH[z]
        rows.append((i,y,x,z,K,d,L(PH[x],rx)))
    return rows
if __name__=='__main__':
    s=json.load(open(sys.argv[1])); dg=[(w,int(r)) for w,r in s['digits']]
    for i,y,x,z,K,d,lx in analyse(dg):
        print(i,y,x,z,'K=',K,'Delta=',d,'L_x=',lx, 'rel=%.3g'%(d/(4*lx)) )
