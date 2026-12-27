"""DFAs reading a right half from its far (blank) end toward the head, for the T14 word language
L1 = (1^a 0)* 1^b with a = 1 or 2 mod 4, b = 2 mod 4 (single 0s), followed by blank.
Returned as (delta[state][bit], accepting set), state 0 = start (blank), loops on 0."""
def l1():
    # reading right-to-left: blanks, then the last run 1^b (b%4==2), then 0, then runs 1^a 0 ...
    # states: 0 blank; ('L',k): inside last run, count k mod 4 (k>=1); ('S',): just read a separating 0 after a good run;
    # ('R',k): inside an interior run; 'X' dead.
    S={}; Q=[]
    def sid(x):
        if x not in S: S[x]=len(Q); Q.append(x)
        return S[x]
    sid('B'); delta=[]
    def step(x,b):
        if x=='X': return 'X'
        if x=='B': return 'B' if b==0 else ('L',1)
        if x[0]=='L':
            if b==1: return ('L',x[1]%4+1)
            return ('S',) if x[1]%4==2 else 'X'
        if x[0]=='S':
            return ('R',1) if b==1 else 'X'
        if x[0]=='R':
            if b==1: return ('R',x[1]%4+1)
            return ('S',) if x[1]%4 in (1,2) else 'X'
    i=0
    while i<len(Q):
        x=Q[i]; delta.append([sid(step(x,0)),sid(step(x,1))]); i+=1
    acc={S[x] for x in Q if x!='X' and x!='B' and ((x[0]=='R' and x[1]%4 in (1,2)) or (x[0]=='L' and x[1]%4==2))}
    return delta,acc,Q
if __name__=='__main__':
    d,a,Q=l1(); print(len(d),a,Q)
