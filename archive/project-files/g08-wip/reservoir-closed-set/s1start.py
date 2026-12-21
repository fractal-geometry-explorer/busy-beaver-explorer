import h2,sys,re
M='1RB0LA_1RC0RE_0LD0RF_1LA1LD_0RA1RE_---0LC'
S1="00111101111001"
def start(n,tail=S1):
    cells=tuple(int(x) for x in "1111"+"01111"*(n-1)+tail)
    return h2.make(M,30,((0,-1,None,('L',cells)),),())
if __name__=="__main__":
    for n in range(int(sys.argv[1]),int(sys.argv[2])):
        h=start(n)
        for i in range(60):
            r=h.next_state(maxsamples=400)
            if r is None:
                s=h2.Snap(h.run); print(n,'stuck',h2.show(s.key,s.big)[:200]); break
            if isinstance(r[0],str): print(n,r); break
            sh=h2.show(r[0][0],r[1],r[0][1])
            if '1011110011 (001111)' in sh: print(n,r[2],sh[:200],flush=True); break
            if len(sys.argv)>3: print('   ',n,r[2],sh[:200],r[0][2],r[0][3],flush=True)
