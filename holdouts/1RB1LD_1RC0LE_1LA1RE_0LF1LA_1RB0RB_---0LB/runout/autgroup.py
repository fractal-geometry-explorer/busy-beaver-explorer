# The counter as an automaton group: F = s(A,F), A = (1,D), D = (F,A) (1 = identity, s = swap).
# minimize(word): states of the reachable and of the minimised automaton of a positive word (letters 1=A, 2=D, 3=F,
# applied first letter first). same(w1, w2): equality of two words in the group, by bisimulation.
# python3 autgroup.py prints the automaton sizes of F^n.
# automaton group: states 0=1(id),1=A,2=D,3=F ; perm, sections (s0,s1)
GEN={0:(0,0,0),1:(0,0,2),2:(0,3,1),3:(1,1,3)}
# element = tuple of generator states (word), applied right-to-left? use: word w=(x1..xk) means x1 applied first
def act_sections(word, x):
    # apply word (first letter first) to input bit x; return output bit and section word
    out=[];
    for g in word:
        p,s0,s1=GEN[g]
        sec = s0 if x==0 else s1
        if sec: out.append(sec)
        x ^= p
    return x, tuple(out)
def minimize(word):
    # build automaton reachable from word (states = words), then minimize by partition refinement
    seen={word:0}; q=[word]; trans=[]
    i=0
    while i<len(q):
        w=q[i]; i+=1
        y0,w0=act_sections(w,0); y1,w1=act_sections(w,1)
        row=[y0]
        for ww in (w0,w1):
            if ww not in seen:
                seen[ww]=len(q); q.append(ww)
            row.append(seen[ww])
        trans.append(row)
        if len(q)>200000: return None
    n=len(q)
    cls=[t[0] for t in trans]
    while True:
        sig={}
        new=[sig.setdefault((cls[s],cls[trans[s][1]],cls[trans[s][2]]),len(sig)) for s in range(n)]
        if len(sig)==len(set(cls)) : return len(sig), n
        cls=new
if __name__=="__main__":
    import sys
    for n in [1,2,3,4,8,16,32,64,100,128,256,512,1000,1024]:
        print(n, minimize(tuple([3]*n)))

def same(w1,w2):
    # equality of two elements: joint bisimulation over the pair automaton
    seen=set(); st=[(w1,w2)]
    while st:
        a,b=st.pop()
        if (a,b) in seen: continue
        seen.add((a,b))
        for x in (0,1):
            ya,sa=act_sections(a,x); yb,sb=act_sections(b,x)
            if ya!=yb: return False
            st.append((sa,sb))
        if len(seen)>10**6: return None
    return True
