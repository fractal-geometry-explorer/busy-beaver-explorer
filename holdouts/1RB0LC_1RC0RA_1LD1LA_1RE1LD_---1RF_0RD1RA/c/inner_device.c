// inner_device LQ QMAX STEPS: the word Q (every block word of up to LQ cells) followed by a crossed block
// 1010 g_1..g_q 1^r 0 (10)^j (q up to QMAX, r < 4, j < 3); the head enters the last cell of Q in state A.
// Checks that it leaves on the right in B or C over a block word, or in D/E over an even (solid) word, and never halts.
// concrete test: tape Q | 1010 g1..gq 1^r 0 (10)^j ; enter Q's last cell in A; run to the right end; check exit
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static const char*M="1RB0LC1RC0RA1LD1LA1RE1LD---1RF0RD1RA";int W[12],D[12],S[12];
int main(int c,char**v){for(int i=0;i<12;i++){const char*e=M+3*i;W[i]=e[0]=='1';D[i]=e[1]=='R'?1:-1;S[i]=e[2]=='-'?-1:e[2]-'A';}
 int LQ=atoi(v[1]),QM=atoi(v[2]);long lim=atol(v[3]);long cnt[8]={0},tout=0,bad=0,halt=0; static unsigned char t[4000];
 for(int L=0;L<=LQ;L++)for(long w=0;w<(1L<<L);w++){ if(L&&(!(w&1)||!(w>>(L-1)&1)))continue; if(L){int ok=1;for(int i=0;i+1<L;i++)if(!((w>>i)&3))ok=0;if(!ok)continue;}
 for(int q=0;q<=QM;q++)for(int st=0;st<(1<<q);st++)for(int r=0;r<4;r++)for(int j=0;j<3;j++){ memset(t,0,4000);int p=2000;int a=p; for(int i=L-1;i>=0;i--)t[p++]=w>>i&1; int b=p; t[p++]=1;p++;t[p++]=1;p++; for(int g=0;g<q;g++){t[p++]=1;t[p++]=1;t[p++]=1;t[p++]=!(st>>g&1);} for(int i=0;i<r;i++)t[p++]=1; p++; for(int i=0;i<j;i++){t[p++]=1;p++;} int e=p; p=b-1;int s=0;long n=0; int h=0; int lo=a;
  while(p<e&&n<lim){int i=2*s+t[p];if(S[i]<0){h=1;break;}t[p]=W[i];p+=D[i];s=S[i];n++;if(p<lo)lo=p;if(p<4)break;}
  const char*why=0; if(h){halt++;why="HALT";} else if(p<e){tout++;} else { cnt[s]++; int i=0;while(!t[i])i++; int ok=1; for(int k=i;k+1<e;k++)if(!t[k]&&!t[k+1])ok=0; if(s==1||s==2){ if(!t[e-1])ok=0; } else if(s==3||s==4){ int z=e-1; if(s==4){ if(!t[z]||t[z-1])ok=0; z--; } if(t[z])ok=0; int run=0; for(int k=i;k<=z;k++){ if(t[k])run++; else { if(run<2||run%2)ok=0; run=0; } } } else ok=0; if(!ok){bad++;why="BAD";} }
  if(why&&bad+halt<15){printf("%s exit %c n %ld Q ",why,'A'+s,n);for(int i=L-1;i>=0;i--)putchar('0'+(w>>i&1));printf(" q%d v%d r%d j%d\n",q,st,r,j);} } }
 printf("exits B %ld C %ld D %ld E %ld A %ld F %ld; timeout %ld bad %ld halt %ld\n",cnt[1],cnt[2],cnt[3],cnt[4],cnt[0],cnt[5],tout,bad,halt);}
