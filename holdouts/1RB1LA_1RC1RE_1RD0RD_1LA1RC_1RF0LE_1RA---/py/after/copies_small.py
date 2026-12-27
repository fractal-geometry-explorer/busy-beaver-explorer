"""Check second_gap of lean/GapCopies.lean cell by cell on small tapes: k copies, a block of N words with digit d behind them, digits 0 further left.
The head starts at the first checkpoint after the way over K, on blank tape, and is stopped after 2,653 packets.

usage: python3 copies_small.py     (10 seconds, needs cc)
"""
import os,re,subprocess,tempfile
C=r'''
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static char t[4000000];
int main(int c,char**v){
  long a=1000000,p=a+fread(t+a,1,2000000,stdin),end=p+atol(v[1]),s=0; int q=3; const char*T="1RB1LA1RC1RE1RD0RD1LA1RC1RF0LE1RA---";
  for(long i=0;i<4000000;i++) if(t[i]!='1') t[i]='0';
  while(p<end){ const char*e=T+6*q+3*(t[p]=='1'); if(e[0]=='-') return 1; t[p]=e[0]; q=e[2]-'A'; p+=e[1]=='R'?1:-1; if(++s>1000000000L) return 2; }
  fwrite(t+a,1,p-a,stdout); return 0; }
'''
W={'a':'10','u':'101011','1':'1','0':'0'}
def cells(t): return ''.join(W[x.split('^')[0]]*int((x.split('^')+[1])[1]) for x in t.split())
START='a u a^4 u a^2 u 1^4 u 1^5 0 a u 1^11 0 a u 1^5 0 1^19 0 a u 1^4 u 1^4 u 1^5 0 a u a 1^8'      # way over K, 6 cells
STR='a^4 u a 1^8 u^2 a 1^6 a 1^8 u a^2 u 1^6 a 1^6 a u a 1^8 a^4 u a 1^8 u^2 a^4 u a 1^8 u^2'
if __name__=='__main__':
    d0=tempfile.mkdtemp(); x=os.path.join(d0,'cells'); open(x+'.c','w').write(C); subprocess.run(['cc','-O3','-o',x,x+'.c'],check=True); bad=0
    for k in (40,41,60):
        for N in (300,301,302):
            for d in (0,1):
                t='u^60 '+'a^7 u^60 '*9+('a^4 u 1^4 ' if d else 'a^7 ')+f'u^{N} '+'a 1^6 a u a 1^8 u^2 '*k+STR+' '+START
                o=subprocess.run([x,str(4*2654+2)],input=cells(t),capture_output=True,text=True); assert o.returncode==0
                w=[len(m)//8 for m in re.findall('(?:10101011){20,}',o.stdout)]; m=(2*N+d+k+4-22)//3; n=o.stdout.count(cells('1 u 1^5 0 a^4 u a^3 1'))
                ok=len(w)==1 and w[0]-m in (0,1) and n==k-4; bad+=not ok
                print(f'{k} copies, {N} words, digit {d}: stock of {w} words, rule {m} (or one more with the string left of it), {n} copies of the new word',''if ok else 'NOT THE RULE')
    print('all as the rule says' if not bad else f'{bad} differ')
