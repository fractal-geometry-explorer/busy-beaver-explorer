from spec import *
L={}
tw=lambda X,T='T': twin(X,T)
# Y ends: cfg 0 (lv x r (twin X T))
for r,(b,c,d) in enumerate([(2,10,'X+34'),(4,16,'X+28'),(6,22,'X+22')]):
    L[f'ye{r}']=(cfg0(lv('x+4',r,tw('X+40'))), S2('x+4',b,c,d))
L['ye1z']=(cfg0(lv(0,1,tw('X+40'))), S2(0,4,16,'X+28'))
L['b21']=(S2('a+4','b+2','c+2','d+8'), S1('a+2','b+4','c+10','d'))
L['b12']=(S1('a+4','b+2','c+2','d+10'), S2('a+2','b+6','c+12','d'))
L['b12z']=(S1(2,'b+2','c+2','d+10'), S2(0,'b+6','c+12','d'))
L['bend']=(S2(0,'b+2','c+2','d+20'), Cp(0,'b+4',enc('c+6','d+16','T')))
L['cpx']=(Cp('n','w+2','R'), Lx+' A> R')
L['cpC']=(Lx+' C> 1 F', Cp('n+2','w+2','1 F'))
L['cpBv']=(Lx+' B> 1 0 (100)^m+1 F', Cq('n+2','w+1',enc(2,'m','F')))
L['cpBz']=(Lx+' B> 0 0 (100)^m+6 F', Cq('n+2','w+1',enc(6,'m+1','F')))
for v0 in (2,6):
    L[f'cqG{v0}']=(Cq('n+2','w+15',enc(v0,'m+12','F')), cfg0(lv(0,'n+2',B(10,'w+6',B(v0+4,'m+9','F')))))
    L[f'cq5_{v0}']=(Cq('n+2',5,enc(v0,'m+12','F')), cfg0(lv(0,'n+2',B(v0+18,'m+3','F'))))
    L[f'cq9_{v0}']=(Cq('n+2',9,enc(v0,'m+12','F')), cfg0(lv(0,'n+2',B(10,0,B(v0+4,'m+9','F')))))
    L[f'cq13_{v0}']=(Cq('n+2',13,enc(v0,'m+12','F')), cfg0(lv(0,'n+2',B(10,4,B(v0+4,'m+9','F')))))
for r in range(3):
    rv=' '.join(['1 0 0']*r)
    L[f'ab{r}']=(cfg0(f"{W('x+2')} 1 1 1 0 0 {rv} "+B('v+2','m+8','R')), cfg0(lv('x+v+16',f'm+{r}','R')))
    L[f'pz{r}']=(cfg0(f"{W('x+2')} 1 1 1 0 0 {rv} "+B(10,0,B('v+2','m+12','R'))), cfg0(lv('x+v+30',f'm+{2+r}','R')))
    L[f'pf{r}']=(cfg0(f"{W('x+2')} 1 1 1 0 0 {rv} "+B(10,4,B('v+2','m+12','R'))), cfg0(lv('x+v+34',f'm+{3+r}','R')))
