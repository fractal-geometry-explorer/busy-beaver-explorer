// Do random tapes fall into the cycle?  Each sample is a bulk tape (first block 1^3, 1^6, 1^9 or 1^12, then n random list
// elements, geometric with ratio 1/2) on a blank tape, run until the first 235 cells at the left end are those of the cycle's end
// word (that much fixes the next 435 visits), until a halt, or until STEPS.  Stops after 50 s.
// usage: lockin SEED SAMPLES STEPS n
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <stdint.h>
#define N (1<<18)
static unsigned char t[N];static char F[600];
static const int W[72]={3,0,0,3,0,1,0,1,1,3,5,2,0,1,0,0,0,1,4,2,4,3,0,0,0,0,0,0,0,0,0,1,1,1,1,0,1,0,2,0,0,0,4,0,2,3,0,2,2,0,3,0,0,0,1,0,1,5,1,0,1,5,5,2,0,0,0,1,0,1,1,0}; // endWord of lean/Cycle.lean: frames 1^(3j+4) 0^(3r+2)

static uint64_t x;static inline uint64_t rn(){x^=x<<13;x^=x>>7;x^=x<<17;return x*2685821657736338717ULL;}
int main(int c,char**v){x=88172645463325252ULL*(2*atoi(v[1])+1);int ns=atoi(v[2]);long S=atof(v[3]);int n0=atoi(v[4]);const char*m="1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC";
 int tab[12];for(int s=0;s<6;s++)for(int b=0;b<2;b++){const char*q=m+s*7+b*3;tab[s*2+b]=q[0]=='-'?-1:(q[0]-'0')|((q[1]=='R'?1:0)<<1)|((q[2]-'A')<<2);}
 {int p=0;
#define RUN(b,n) for(int i=0;i<(n);i++)F[p++]=48+(b);
 RUN(1,7)RUN(0,3)RUN(1,7)RUN(0,17)for(int k=0;k<36;k++){RUN(1,3*W[2*k]+4)RUN(0,3*W[2*k+1]+2)}RUN(1,4)RUN(0,2)
}int halts=0,done=0,lock=0;double vis=0;clock_t T=clock();double tot=0;
 for(int i=0;i<ns&&clock()-T<50L*CLOCKS_PER_SEC;i++){memset(t,0,N);int p=N/2;int e=1+rn()%4;int st=p;char d[4000];int nd=0;
  for(int k=0;k<3*e;k++)t[p++]=1;p++;for(int j=0;j<n0;j++){int a=__builtin_ctzll(rn()|(1ULL<<40));if(nd<3900)nd+=sprintf(d+nd,"%d ",a);for(int k=0;k<3*a+2;k++)t[p++]=1;p++;}t[p++]=1;
  int h=p,s=3,lo=st,seen=0;long k=0;for(;k<S;k++){int r=tab[s*2+t[h]];if(r<0){halts++;if(halts<6)printf("HALT sample %d e=%d step %ld pos-from-start %d list %s\n",i,e,k,h-st,d);break;}t[h]=r&1;h+=(r&2)-1;s=r>>2;if(h<9||h>N-9){break;}if(h<lo)lo=h;if(h-lo<6){if(seen){vis++;if(s==0&&h-lo==5){int e=0;while(e<235&&t[lo+e]==F[e]-48)e++;if(e==235){lock++;break;}}}seen=0;}else if(h-lo>14)seen=1;}
  done++;tot+=k;}
 printf("seed %s n0 %d: samples %d locked %d halts %d steps %.3g offcycle visits %.4g\n",v[1],n0,done,lock,halts,tot,vis);}
