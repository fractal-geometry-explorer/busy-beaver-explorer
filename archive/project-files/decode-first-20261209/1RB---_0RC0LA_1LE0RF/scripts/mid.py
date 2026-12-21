from sweep import T, cells
import sys
def runrule(w, n):
    tape={i+1:c for i,c in enumerate(cells(w))}
    h=0;st=5;lo=0;k=0;hist=[]
    B=6*n
    while True:
        if k>0 and st==5 and h==lo: break
        hist.append((k,h,st,tape.get(h,0)))
        wv,d,ns=T[(st,tape.get(h,0))]; tape[h]=wv;h+=d;st=ns;k+=1;lo=min(lo,h)
    return hist,tape,k
def show(name,w,n):
    hist,tape,K=runrule(w,n)
    B=6*n
    t1=[x for x in hist if x[1]==B and x[2]==2][0][0]
    t2=[x for x in hist if x[1]==B and x[2]==5][-1][0]
    inside=[x for x in hist if t1<=x[0]<=t2]
    mn=min(x[1] for x in inside); mx=max(x[1] for x in inside)
    print(name,'n',n,'total',K,'t1',t1,'t2',t2,'mid',t2-t1,'minpos',mn-B,'maxpos',mx-B)
    return t1,t2
if __name__=='__main__':
    R='10'*6
    for n in (2,3):
        show('S0','0'+'10'*n+'00'+R,n)
        show('S1','0'+'10'*n+'110'+R,n)
        show('S2','0'+'10'*n+'01'+R,n)
        for k in (0,1,2,3):
            show('S3k%d'%k,'0'+'10'*n+'111'+'01'*k+'10'+R,n)
