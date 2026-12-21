import sys,subprocess,random,re
from collections import Counter
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA/py')
from pass_rules import tokens, predict
M='1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA'
BODY=set('a b c d 2.3 3.5'.split())
def leftpart(t):
    # tokens up to last token outside BODY/W/end; runs kept as 0 / + 
    j=0
    for i,x in enumerate(t[:-1]):
        if x[0]!='W' and x not in BODY: j=i+1
    return tuple(('W+' if x[0]=='W' and x!='W0' else x) for x in t[:j])
# run the passes with passrun from given cells; collect left parts and their transitions
NAME={'a':(2,5),'b':(2,1),'c':(3,4),'d':(4,3),'2.3':(2,3),'3.5':(3,5)}
def cells_of_tokens(t):
    s=''
    for x in t:
        if x[0]=='W': s+='01011111'*int(x[1:])
        else:
            p,q=NAME[x] if x in NAME else map(int,x.split('.')); s+='01'*p+'11'*q
    return s.lstrip('0')
def tape_line(cells): # fake tmrun line
    return '0 '+' '.join(cells)+' B>0'
def explore(tok_tape, steps):
    c=cells_of_tokens(tok_tape)
    out=subprocess.run(['./passloop',M,str(steps),'1'],input=c+'\n',capture_output=True,text=True).stdout.split('\n')
    lps=[]; trans=Counter(); prev=None; halted=None
    for l in out:
        if l.startswith('HALT'): halted=l
        if not l[:1].isdigit(): continue
        p=l.split(); line=p[0]+' '+' '.join(p[1])+' B>0'
        t=tokens(line)
        lp=leftpart(t)
        if prev is not None and lp!=prev: trans[(prev,lp)]+=1
        prev=lp; lps.append(lp)
    return Counter(lps),trans,halted
if __name__=='__main__':
    real=[l for l in open('m1_tok.txt')]
    random.seed(int(sys.argv[1]))
    allL=Counter(); allT=Counter(); H=0
    for trial in range(int(sys.argv[2])):
        t=random.choice(real).split()[1:]
        lp=leftpart(['W0' if False else x for x in __import__('pass_rules').tokens('0 '+' '.join(cells_of_tokens([x for x in t]))+' B>0')]) if False else None
        # keep real left part (from W-normalized tokens), replace body by short random body
        tt=tokens('0 '+' '.join(cells_of_tokens(t))+' B>0')
        j=0
        for i,x in enumerate(tt[:-1]):
            if x[0]!='W' and x not in BODY: j=i+1
        body=[]
        for _ in range(random.randint(1,4)):
            body+=['W%d'%random.randint(0,2), random.choice('abcd')]
        tape=[x for x in tt[:j] if x!='W0']+[x for x in body if x!='W0']+[random.choice(['1.0','3.0'])]
        L,T,h=explore(tape,int(float(sys.argv[3])))
        if h: H+=1; print('HALT',tape)
        allL.update(L.keys()); allT.update(T.keys())
    print('halts',H,'distinct left parts',len(allL),'transitions',len(allT))
    import pickle; pickle.dump((allL,allT),open('left_%s.pkl'%sys.argv[1],'wb'))
    for k in list(allL)[:15]: print(' '.join(k))
