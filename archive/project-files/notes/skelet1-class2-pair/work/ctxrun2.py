import sys,time,collections; sys.path.insert(0,'py')
from counter import *
start=sys.argv[1]; secs=float(sys.argv[2])
st,s0,k0=first_K(start)
def cls(n): return str(n) if n<=3 else 'N'
def tk(t): return t[0] if t[0]!='10' else 'B'+cls(t[1])
def passed_start(L):
    # L canon tokens. returns index where trailing run of passable 1-digits starts (before a-block)
    i=len(L)-1
    if L[i][0]=='10': i-=1           # b
    assert L[i]==('0',1) and L[i-1]==('0',1) and L[i-2]==('0',1)
    i-=3
    if i>=0 and L[i][0]=='10': i-=1   # a
    end=i
    while True:
        # digit ends at i with '1'
        if i<0 or L[i]!=('1',1): break
        j=i-1
        if j>=0 and L[j][0]=='10': j-=1   # v-1 block (may be absent when v=1)
        if j<0 or L[j]!=('0',1): break
        j-=1
        if j<0 or L[j][0]!='10' or L[j][1]<2: break
        # must not be preceded by '0' making it 000 (that would be d0) -- L[j-1] check
        i=j-1
    return i+1
keys=collections.Counter(); ex={}
t0=time.time(); cnt=[0]
def log(steps,sweeps,state,why,pre):
    cnt[0]+=1
    A=build(*pre); B=build(*state)
    p=0
    while p<min(len(A),len(B)) and A[p]==B[p]: p+=1
    typ='O' if state[3]==1 else ('C' if state[3]==pre[3]+2 else '?')
    key=(typ,' '.join(tk(t) for t in A[max(0,p-3):p]),'|',' '.join(tk(t) for t in A[p:p+5]))
    if cnt[0]<int(sys.argv[3]): return time.time()-t0<secs
    keys[key]+=1
    if key not in ex: ex[key]=(cnt[0],)
    return time.time()-t0<secs
drive(st,s0,k0,log)
print('specials',cnt[0],'distinct',len(keys))
for k,v in keys.most_common(): print(v,k, ex[k][0])
