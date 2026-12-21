from rnd import T as TT
def first_estop(m):
    t=TT[m]; tape={}; pos=0; s=0; lo=0; hi=0
    for n in range(10**6):
        r=tape.get(pos,0)
        if s==4 and r==0 and tape.get(pos+1,0)==1 and n>1000:
            Ls=[tape.get(j,0) for j in range(lo,pos)]
            i=0
            while Ls[i]==0: i+=1
            Rs=''.join(str(tape.get(j,0)) for j in range(pos+1,hi+2)).rstrip('0')
            if '00' not in Rs: return n,Ls[i:],[len(x) for x in Rs.split('0')]
        w,d,s2=t[(s,r)]; tape[pos]=w; pos+=d; s=s2; lo=min(lo,pos); hi=max(hi,pos)
