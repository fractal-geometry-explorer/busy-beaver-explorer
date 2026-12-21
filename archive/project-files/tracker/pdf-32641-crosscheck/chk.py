import sys,json
sys.path.insert(0,'.')
import rules as R
res=json.load(open('rules.json'))
RL=[]
for r in R.RULES:
    l,rr=r.split('>'); lb,a,c,b,rb=R.parse(l); _,a2,c2,b2,_=R.parse(rr)
    RL.append((lb,a,c,b,rb,a2,c2,b2,res[r][1]))
def run(left,cur,right,lbr,rbr,stop,maxn=10**7):
    """left: list (end nearest cursor); right: list reversed (end nearest cursor). lbr/rbr: is the end a real tape end.
    stop(left,cur,right)->bool. Returns (n,steps) or raises if a rule needs context beyond a non-bracket end."""
    n=steps=0
    while not stop(left,cur,right):
        for lb,a,c,b,rb,a2,c2,b2,st in RL:
            if c!=cur: continue
            if lb and not(lbr and left==a): continue
            if rb and not(rbr and right[::-1]==b): continue
            if left[len(left)-len(a):]!=a or len(left)<len(a): continue
            if len(right)<len(b) or right[len(right)-len(b):][::-1]!=b: continue
            del left[len(left)-len(a):]; del right[len(right)-len(b):]
            left+=a2; right+=b2[::-1]; cur=c2; n+=1; steps+=st; break
        else: raise SystemExit(f'NO RULE at n={n}: ...{left[-6:]} {cur} {right[-6:][::-1]}...')
        if n>maxn: raise SystemExit('too long')
    return n,steps,left,cur,right
def load(fn):
    s=open(fn).read(); c='V' if 'V' in s else '@'; a,b=s.split(c); return [int(x) for x in a],c,[int(x) for x in b]
if __name__=='__main__':
    L=[2,2,3]; P=[2,4,4,3]; Pp=[4,2,2,2,3]
    a,c,b=load('hit_1188.txt'); assert a==[2,2,3,3] and c=='V' and b[0]==3; R1=b[1:]
    a,c,b=load('hit_1189.txt'); assert a==[2,2,3,3] and b[0]==3; R2=b[1:]
    a,c,b=load('hit_1190.txt'); R3=b[1:]
    k=0
    while R1[4*k:4*k+4]==P: k+=1
    R0=R1[4*k:]; R0p=R2[4*k:]
    print('P count',k,'|R0| symbols',len(R0),'cells',sum(R0),'|R0\'| symbols',len(R0p),'cells',sum(R0p))
    print("R2 == P^k R0' :",R2[:4*k]==P*k, "| R3 == P^(k+1) R0 :",R3==P*(k+1)+R0)
    # relation 1,2: <L@4> -> <L 3V3> with real left end, no right context
    n,s,l,c,r=run(L[:],'@',[4],True,False,lambda l,c,r:c=='V' and r==[3]); print('<L@4 -> <L3V3:',l==L+[3],n,'rules',s,'steps')
    # relation 5: P'@4 -> @4P (local, no context)
    n,s,l,c,r=run(Pp[:],'@',[4],False,False,lambda l,c,r:c=='@' and l==[]); print("P'@4 -> @4P:",r[::-1]==[4]+P,n,'rules',s,'steps')
    # relation 6: 3V3P -> P'3V3
    n,s,l,c,r=run([3],'V',([3]+P)[::-1],False,False,lambda l,c,r:c=="V" and r==[3] and len(l)>1); 
    print("3V3P -> P'3V3:",l==Pp+[3],n,'rules',s,'steps')
    # relation 3: 3V3R0 -> @4R0' with no left context, real right end
    n,s,l,c,r=run([3],'V',([3]+R0)[::-1],False,True,lambda l,c,r:c=='@' and l==[]); print("3V3R -> @4R':",r[::-1]==[4]+R0p,n,'rules',s,'steps')
    n,s,l,c,r=run([3],'V',([3]+R0p)[::-1],False,True,lambda l,c,r:c=='@' and l==[]); print("3V3R' -> @4PR:",r[::-1]==[4]+P+R0,n,'rules',s,'steps')
    json.dump({'R0':R0,'R0p':R0p},open('R.json','w'))
