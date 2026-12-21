exec(open('/tmp/w/invc.py').read().split('random.seed(11)')[0])
import random
random.seed(5)
tops=['aaaDaaaDaDabbbbbb','aaaaaaaaaaabbbbbb','aaabbbbbbbbbbabbb','DaDabbbbbabbbbbDa','abbbbbbbbbbabbbbb']
rows={}
for n in range(40):
    for TP in tops:
        need=17-exc(list(TP)); h=[];w=-8;L=random.randint(10,40)
        random.seed(1000+n)
        while len(h)<L or w!=need:
            t='D' if (w>=need+1 or (len(h)>=L and w>need) or random.random()<.5) else random.choice('ab')
            h.append(t); w+= -1 if t=='D' else 1
            if len(h)>6*L: break
        if w!=need: continue
        mw=-8; ww=-8
        for t in h: ww+= -1 if t=='D' else 1; mw=max(mw,ww)
        f=flush(''.join(h)+TP,400000)
        rows.setdefault(TP,[]).append((f,round(Sof(Pt+h),1)))
for TP,r in rows.items(): print(TP, sorted(set(x[0] for x in r))[:12], 'n',len(r))
