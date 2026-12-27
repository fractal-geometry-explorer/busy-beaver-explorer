# python3 digits.py [VISITS] : the borders (two equal neighbouring cells) of the tape at the right-end visits, by their distance
# from the head mod 4. Border k repeats with period 3^k visits and holds each of its three positions for 3^(k-1) visits.
import sys
from calls import full
def borders(Z): return [i for i in range(len(Z)-1) if Z[i]==Z[i+1]]
N=int(sys.argv[1]) if len(sys.argv)>1 else 8000
Z=[];S=[]
for visit in range(N):
    Z=[0]+full(Z)[1]
    if visit%2==1 and visit>2000: S.append([x%4 for x in borders(Z)[:7]])
n=len(S)
for k in range(1,7):
    for P in [3**j for j in range(9)]:
        if 2*P<n and all(S[i][k]==S[i+P][k] for i in range(n//2,n-P)):
            print('border',k,'period',P,'visits:',''.join(str(S[n-2*P-1+j][k]) for j in range(min(P,81)))); break
    else: print('border',k,'no period found in',n,'visits')
