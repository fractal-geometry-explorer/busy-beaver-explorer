"""Per-round level map from the rule log of engine/rules (15 December 2026, observed).

usage: ./rules 25000 full > log.txt; python3 rounds.py log.txt

A round is one sweep from the top end to the reservoir (pairsR on each level, defect rules on leftovers) and the
return to the top (returnsP_L or returnsP_J on each level). For each level j the script reads the blocks x paired in
the sweep, the mode of the return (L: one block becomes the header D(3j+2); J: none) and the count the next level
has in the next round, and prints (arrival mode, x mod 2, floor(x/2) - new count).
"""
import re,sys,collections
def parse_R(line):
    after=line.split(' -> ',1)[1]
    L,R=after.split(' || ',1)
    raw,df,db,tail=[x.strip() for x in R.split('##')]
    def toks(s):
        out=[]
        for t in s.split():
            m=re.fullmatch(r'([DSP]|)([01]*)(\d*)(?:\^(\d+))?',t)
            mm=re.fullmatch(r'D(\d+)(?:\^(\d+))?',t)
            if mm: out.append(('D',int(mm.group(1)),int(mm.group(2) or 1)))
            else:
                m2=re.fullmatch(r'([01]+|[SP]\d+)(?:\^(\d+))?',t)
                out.append(('x',m2.group(1) if m2 else t,int(m2.group(2) or 1) if m2 else 1))
        return out
    dbt=toks(db); dbt.reverse()
    return toks(raw)+toks(df)+dbt+toks(tail)
def load(fn):
    ev=[]
    for l in open(fn):
        if l.startswith('EDGE') or ' -> ' not in l: continue
        a=l.split(' -> ')[0].split(' ',1)
        ev.append((int(a[0]),a[1],l))
    return ev
def rounds(ev):
    out=[];cur=None;pend=[]
    for k,(i,tag,l) in enumerate(ev):
        if tag.startswith(('MR_pairs','MR_def')):
            if tag.startswith('MR_pairs') and (cur is None or cur['ret']):
                cur={'sw':pend,'ret':[],'i':i}; out.append(cur); pend=[]
            (cur['sw'] if cur is not None and not cur['ret'] else pend).append(k)
        elif tag.startswith(('ML_PL','MJ_PL')):
            if cur: cur['ret'].append(k)
            pend=[]
    return out
def analyse(ev,r):
    lv={}
    for k in r['sw']:
        i,tag,l=ev[k]
        m=re.match(r'MR_pairs D(\d+)\^(\d+)',tag)
        if m and int(m.group(1))%3==0:
            j=int(m.group(1))//3
            if j in lv: continue
            lv[j]={'x':int(m.group(2)),'d':0}
            # previous event: a def that ate from this run?
            pk=k-1
            pi,ptag,pl=ev[pk]
            if ptag.startswith('MR_def'):
                mm=re.match(r'MR_def\d D(\d+) D(\d+)',ptag)
                if mm and int(mm.group(2))==3*j:
                    Rb=parse_R(ev[pk-1][2])
                    # find [10] D(a) D(m)^c
                    for q in range(len(Rb)-2):
                        if Rb[q][0]=='x' and Rb[q][1]=='10' and Rb[q+1][0]=='D' and Rb[q+2][0]=='D':
                            lv[j]['d']=1 if Rb[q+2][2]>=2 else 0; lv[j]['dc']=Rb[q+2][2]; break
    for k in r['ret']:
        tag=ev[k][1]
        m=re.match(r'(M[LJ])_PL P(\d+)\^(\d+)',tag); n=int(m.group(2))
        if (n+2)%3==0:
            j=(n+2)//3
            if j in lv and 'mode' not in lv[j]: lv[j]['mode']=m.group(1)
    return lv
def arrival(ev,r,j):
    for k in r['ret']:
        i,tag,l=ev[k]
        m=re.match(r'(M[LJ])_PL P(\d+)\^(\d+)',tag)
        if int(m.group(2))==3*j-2:
            res=l.split(' -> ')[1].split()[0]
            return m.group(1)+('ok' if res=='MJ' else 'fb')
    return None

if __name__ == '__main__':
    ev = load(sys.argv[1]); R = rounds(ev); A = [analyse(ev, r) for r in R]
    st = collections.Counter()
    for n, (a, b) in enumerate(zip(A, A[1:])):
        for j, v in a.items():
            if j + 1 in b and j >= 1:
                act = b[j + 1]['x'] + b[j + 1]['d']
                st[(arrival(ev, R[n], j), v['x'] % 2, v['x'] // 2 - act)] += 1
    print(len(R), 'rounds')
    for k, v in sorted(st.items(), key=str):
        print(k, v)
