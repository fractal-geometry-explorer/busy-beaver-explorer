import random
def letters(gs):  # odd groups -> z
    z=[]
    for m in gs: z+= [1]+[0]*((m-1)//2)
    return z
def passg(gs):
    out=[]
    for a,b in zip(gs[::2],gs[1::2]): out+=[1]*((a-1)//2)+[b+2]
    return out
def div1v(z): # prefix xor
    o=[];s=0
    for x in z: s^=x; o.append(s)
    return o
R=random.Random(1); bad=0
for _ in range(20000):
    n=2*R.randrange(1,8); gs=[2*R.randrange(0,5)+1 for _ in range(n)]
    z=letters(gs); z2=letters(passg(gs))
    if z2!=div1v(z): bad+=1
print('pass = prefix xor on letters, mismatches',bad)
# decomposition z = A^2 + (1+v) B^2 : z_{2i}=a_i+b_i, z_{2i+1}=b_i  => b_i=z_{2i+1}, a_i=z_{2i}+z_{2i+1}
def AB(z):
    z=z+[0]*(len(z)%2); return [z[2*i]^z[2*i+1] for i in range(len(z)//2)],[z[2*i+1] for i in range(len(z)//2)]
bad=0
for _ in range(20000):
    n=2*R.randrange(1,10); z=[1]+[R.randrange(2) for _ in range(n-1)]
    A,B=AB(z); A2,B2=AB(div1v(z))
    if not (A2==B and B2==div1v(A)): bad+=1
print('(A,B)->(B,A/(1+v)) mismatches',bad)
