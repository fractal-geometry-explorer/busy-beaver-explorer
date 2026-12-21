import sys
def Ps(row):
    pos=8; out=[]
    for g,w in row:
        s=pos+4*g; out.append(s+(2 if w==5 else 0)); pos=s+w+1
    return out
for row in [[(4,5),(3,5),(2,1),(1,5),(2,1),(1,1)], [(9,5),(6,1),(4,1),(2,5),(1,1),(4,1)], [(5,1),(2,5),(2,5),(7,1),(2,5),(6,1)]]:
    P=Ps(row); Y=3*P[0]
    D=[Y-p for p in P]
    print(P, 'Y=',Y,'D=',D,'ratios',[round(D[i+1]/D[i],3) for i in range(len(D)-1) if D[i]])
