import pickle,sys,random
from tree import table
from tree2 import build
from lang import *
from build4 import mk,union
CW=['0110','0010','1100'];J3=['011','001','000','010','110']
def Nf(nf):
  C=lambda: star(nf,words(nf,CW))
  return cat(nf,[C(),opt(nf,cat(nf,[words(nf,J3),C()]))])
def topf(m=12):
  def f(nf):
    C=lambda: star(nf,words(nf,CW))
    forms=[cat(nf,[lit(nf,'0110'*m+'0011'+'1100'),C()]),
         cat(nf,[lit(nf,'00010'+'0110'*(m-1)+'0011'+'1100'),C()]),
         cat(nf,[lit(nf,'001110'+'0110'*(m-1)+'0011'+'1100'),C()]),
         cat(nf,[lit(nf,'110'+'1100'*(m-1)+'0110'),Nf(nf)])]
    return cat(nf,[star(nf,lit(nf,'00110')),alt(nf,forms)])
  return f
def NCf(nf):
  C=lambda: star(nf,words(nf,CW))
  return alt(nf,[C(),cat(nf,[words(nf,CW),C(),words(nf,J3),C()])])
def Lf(nf): return alt(nf,[NCf(nf),cat(nf,[lit(nf,'0'),Nf(nf)])])
def Cf(nf): return star(nf,words(nf,CW))
extra=[('C',mk(Cf))]+[(f'{j}C',mk(lambda nf,j=j: cat(nf,[lit(nf,j),Cf(nf)]))) for j in J3]+[(f'C{j}C',mk(lambda nf,j=j: cat(nf,[Cf(nf),lit(nf,j),Cf(nf)]))) for j in J3]
extra+=[('C+(JC)?',mk(lambda nf: cat(nf,[words(nf,CW),Cf(nf),opt(nf,cat(nf,[words(nf,J3),Cf(nf)]))]))),
        ('000C|C+(JC)?',mk(lambda nf: alt(nf,[cat(nf,[lit(nf,'000'),Cf(nf)]),cat(nf,[words(nf,CW),Cf(nf),opt(nf,cat(nf,[words(nf,J3),Cf(nf)]))])])))]
extra+=[('(110|010)C',mk(lambda nf: cat(nf,[words(nf,['110','010']),Cf(nf)])))]
extra+=[(f'110(1100)^{j} N',mk(lambda nf,j=j: cat(nf,[lit(nf,'110'+'1100'*j),Nf(nf)]))) for j in range(0,12)]
extra+=[(f'0110(1100)^{j} N',mk(lambda nf,j=j: cat(nf,[lit(nf,'0110'+'1100'*j),Nf(nf)]))) for j in range(0,12)]
extra+=[('0110C',mk(lambda nf: cat(nf,[lit(nf,'0110'),Cf(nf)]))),('0010C',mk(lambda nf: cat(nf,[lit(nf,'0010'),Cf(nf)])))]
for pre in ['','110','0110']:
  for j in range(0,12):
    for d in ['0110','0010','011N','001N','011L','001L']:
      extra+=[(f'{pre}(1100)^{j}.{d}'+('' if d[-1] in 'NL' else 'C'),mk(lambda nf,j=j,pre=pre,d=d: cat(nf,[lit(nf,pre+'1100'*j+d.rstrip('NL')),(Nf(nf) if d.endswith('N') else Lf(nf) if d.endswith('L') else Cf(nf))])))]
extra+=[(f'(1100)^{j}.011N',mk(lambda nf,j=j: cat(nf,[lit(nf,'1100'*j+'011'),Nf(nf)]))) for j in range(0,13)]
extra+=[(f'{p}C',mk(lambda nf,p=p: cat(nf,[lit(nf,p),Cf(nf)]))) for p in ['0000','0011','00110','0001','00010']]
extra+=[(f'{pre}(0110)^{j}.0011N',mk(lambda nf,j=j,pre=pre: cat(nf,[lit(nf,pre+'0110'*j+'0011'+'1100'),Cf(nf)]))) for j in range(0,13) for pre in ['','110','0']]
extra+=[('NC',mk(NCf)),('L',mk(Lf)),('0N',mk(lambda nf: cat(nf,[lit(nf,'0'),Nf(nf)])))]
extra+=[(f'{p}C',mk(lambda nf,p=p: cat(nf,[lit(nf,p),Cf(nf)]))) for p in ['1100','0111100','0011100','110','1101100']]
names=[('top',mk(topf())),('N',mk(Nf))]+extra+[(f'(1100)^{j} N',mk(lambda nf,j=j: cat(nf,[lit(nf,'1100'*j),Nf(nf)]))) for j in range(1,12)]
D,A=union(*[c for _,c in names])
# merge equal-language states across components (partition refinement), keep component starts
n0=len(D);part=[int(i in A) for i in range(n0)]
while True:
  sig={};newp=[]
  for i in range(n0):
    k=(part[i],part[D[i][0]],part[D[i][1]]);newp.append(sig.setdefault(k,len(sig)))
  if len(set(newp))==len(set(part)): part=newp;break
  part=newp
m=len(set(part));D2=[None]*m;A2=set()
for i in range(n0):
  D2[part[i]]=[part[D[i][0]],part[D[i][1]]]
  if i in A: A2.add(part[i])
starts=[];off=0
for nm,(d,a) in names: starts.append((part[off],nm));off+=len(d)
D,A=D2,A2
names_out=starts
with open('chk_names.txt','w') as g:
  for st,nm in names_out: g.write(f"{st} 0 {nm}\n")
T="1RB1RF_1RC0RF_0RD0LC_1LE1RA_1LC---_1RB0RE"
nodes,roots=build(table(T))
pairs=pickle.load(open('pairs.pkl','rb'))
with open('chk_in.txt','w') as f:
  f.write(f"{len(D)}\n")
  for r in D: f.write(f"{r[0]} {r[1]}\n")
  f.write(' '.join(str(int(i in A)) for i in range(len(D)))+'\n')
  f.write(f"{len(nodes)} {roots[1]} {roots[0]}\n")
  for nd in nodes:
    if nd[0]=='read': f.write(f"R {nd[1]} {nd[2]}\n")
    elif nd[0]=='call': f.write(f"C {nd[2]} {nd[1]}\n")
    elif nd[0]=='bad': f.write("B\n")
    else: f.write("E "+(''.join(map(str,nd[1])) or '-')+"\n")
  pl=list(pairs);random.seed(0);random.shuffle(pl);pl=pl[:int(sys.argv[1])]
  f.write(f"{len(pl)}\n")
  for a,b in pl: f.write((''.join(map(str,a)) or '-')+' '+(''.join(map(str,b)) or '-')+'\n')
print(len(D),len(nodes))
