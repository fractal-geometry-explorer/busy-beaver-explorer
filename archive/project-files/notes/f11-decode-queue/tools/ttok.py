import sys,re
W='11010011'; ROT={W[i:]+W[:i] for i in range(8)}
def tok(t):
    out=[]; i=0; n=len(t); lit=''
    while i<n:
        if t[i:i+8] in ROT:
            j=i
            while j+8<n and t[j]==t[j+8]: j+=1
            L=j-i+8
            if L>=24:
                if lit: out.append(('L',lit)); lit=''
                k=L//8; out.append(('D',k,t[i:i+8])); i+=8*k; continue
        if t[i]=='1':
            j=i
            while j<n and t[j]=='1': j+=1
            if j-i>=9:
                if lit: out.append(('L',lit)); lit=''
                out.append(('O',j-i)); i=j; continue
        m=re.match('(?:10){6,}',t[i:])
        if m:
            if lit: out.append(('L',lit)); lit=''
            out.append(('T',len(m.group())//2)); i+=len(m.group()); continue
        lit+=t[i]; i+=1
    if lit: out.append(('L',lit))
    return out
def shape(ts): return tuple((x[0],x[2]) if x[0]=='D' else (x[0],) if x[0] in 'OT' else x for x in ts)
if __name__=='__main__':
    prev=None; nsteady=0; trans=[]
    for line in open(sys.argv[1]):
        p=line.split()
        if len(p)<4: continue
        step=int(p[0]); ts=tok(p[3])
        sh=shape(ts)
        if prev is not None:
            if sh==prev[1]: nsteady+=1
            else: trans.append((prev[0],step,prev[2],ts))
        prev=(step,sh,ts)
    print('steady rounds',nsteady,'transitions',len(trans))
    import pickle; pickle.dump(trans,open(sys.argv[2],'wb'))
