# G = 1RB1RA_1LC0RD_1LD1LB_1RA0LE_0LB1LE : 1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1LF with E/F renamed and the
# D0 detour (1LE,0RA,1RA) replaced by 1RA. Halt <=> G has D reading 0 with a 1 on its left.
T = {('A',0):(1,1,'B'),('A',1):(1,1,'A'),('B',0):(1,-1,'C'),('B',1):(0,1,'D'),('C',0):(1,-1,'D'),('C',1):(1,-1,'B'),
     ('D',0):(1,1,'A'),('D',1):(0,-1,'E'),('E',0):(0,-1,'B'),('E',1):(1,-1,'E')}
def Dw(n): return '1'+'11'*n+'00'
def Sw(n): return '1'+'01'*(n+1)
def call(r, maxsteps=10**7, l='', state='A', pre='0100'):
    """CfgR l r = l A> 0100 r. run until head goes left of r's region; return (state, tape-from-0, steps, halted)"""
    tape = {i:int(c) for i,c in enumerate(pre+r)}
    pos=0; q=state; n=0
    while n<maxsteps:
        if pos<0: break
        c = tape.get(pos,0)
        if q=='D' and c==0 and tape.get(pos-1,0)==1: return ('HALT',None,n,True)
        w,d,q2 = T[(q,c)]
        tape[pos]=w; pos+=d; q=q2; n+=1
    else: return ('TIMEOUT',None,n,False)
    hi = max(k for k in tape) if tape else 0
    s=''.join(str(tape.get(i,0)) for i in range(0,hi+1)).rstrip('0')
    return (q,s,n,False)
def parse(s):
    """tokenise into D n words and other chars"""
    s=s+'0000'; out=[];i=0
    while i<len(s)-4 or (i<len(s) and '1' in s[i:]):
        if s[i]=='1':
            j=i+1
            while j<len(s) and s[j]=='1': j+=1
            k=j-i
            if k%2==1 and s[j:j+2] in ('00','0') and (s[j:j+2]=='00' or j+1>=len(s)):
                out.append('D%d'%((k-1)//2)); i=j+2; continue
            out.append('1'*k); i=j
        else:
            out.append('0'); i+=1
    while out and out[-1]=='0': out.pop()
    return ' '.join(out)
