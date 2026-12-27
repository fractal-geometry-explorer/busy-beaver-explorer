"""The three counter steps of the machine, each a short list of transitions inside single tokens (eleventh pass).
python3 lemmas.py   prints each table and checks it against the machine.

Each step is proved for numbers of any length by induction on the number of carries, from its table alone:
  run law (base 3, tokens 1001/1000/1011 = 0/1/2, low digit at the left): entering from the left in A adds 1 and the
      head comes back in D; entering in D it comes back in E with nothing changed.
  plain base 3 (other alignment, tokens 0110/0010/1110 = 0/1/2, low digit at the left): entering from the left in B
      adds 1; the head comes back in E if the lowest digit was 1, otherwise in C.
  binary counter (tokens 100110/110110 = 0/1, low digit at the right): entering from the right in C adds 1 and the
      head comes back to the right in D.
Each holds while the number has room (a digit other than the largest).
A table entry ((word, state, side) -> (exit side, state, new word)) means: the head enters the word at that side in
that state, runs inside it, and leaves at the exit side; it never reads a cell outside the word."""
M='1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD'.split('_')
T={}
for i,tr in enumerate(M):
    for b in (0,1):
        u=tr[3*b:3*b+3]; T['ABCDEF'[i],b]=None if u[0]=='-' else (u[0],1 if u[1]=='R' else -1,u[2])
def through(w,q,side):
    t=list(w); pos=0 if side=='L' else len(w)-1; n=0
    while 0<=pos<len(w):
        tr=T[q,int(t[pos])]
        if tr is None: return ('HALT',)
        t[pos]=tr[0]; pos+=tr[1]; q=tr[2]; n+=1
        if n>200: return ('LOOP',)
    return ('R' if pos>=len(w) else 'L',q,''.join(t))
RUN=[  # induction: 0,1 -> +1 back in D; 2 -> 0110, carry on in D; the next digit sends the probe back in E (any digit);
       # 0110 sends it on in A (one more hit for the rest); the rest comes back in D; 0111 becomes digit 0, back in D
    (('1001','A','L'),('L','D','1000')),(('1000','A','L'),('L','D','1011')),(('1011','A','L'),('R','D','0110')),
    (('1001','D','L'),('L','E','1001')),(('1000','D','L'),('L','E','1000')),(('1011','D','L'),('L','E','1011')),
    (('0110','E','R'),('R','A','0111')),(('0111','D','R'),('L','D','1001'))]
PLAIN=[  # 0 -> 1 back in C; 1 -> 2 back in E; 2 -> 1101 carry on in B; the rest comes back in C or E; 1101 becomes 0, back in C
    (('0110','B','L'),('L','C','0010')),(('0010','B','L'),('L','E','1110')),(('1110','B','L'),('R','B','1101')),
    (('1101','C','R'),('L','C','0110')),(('1101','E','R'),('L','C','0110'))]
BIN=[  # 0 -> 1 back in D; 1 -> 011011 carry on to the left in C; the rest comes back in D; 011011 becomes 0, back in D
    (('100110','C','R'),('R','D','110110')),(('110110','C','R'),('L','C','011011')),(('011011','D','L'),('R','D','100110'))]
if __name__=='__main__':
    ok=True
    for name,tab in (('run law',RUN),('plain base 3',PLAIN),('binary counter',BIN)):
        for a,b in tab:
            r=through(*a); ok&=(r==b)
            print('%-15s %s in %s from the %s -> leaves %s in %s as %s  %s'%(name,a[0],a[1],'left' if a[2]=='L' else 'right',
                  'left' if b[0]=='L' else 'right',b[1],b[2],'ok' if r==b else 'WRONG %s'%(r,)))
    # the halting cell: F reads a 0. A plain digit entered from the left in F halts at once.
    print('plain digit 0110 entered from the left in F:',through('0110','F','L'))
    print('ALL OK' if ok else 'FAILED')
