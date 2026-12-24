// visitclass: usage  visitclass NB ML STEPS            every start with at most NB blocks of length at most ML
//                     visitclass NB ML STEPS COUNT      COUNT random starts
//                     visitclass 0 0 STEPS -1           the real run from blank tape
// closure test for the class V: tapes at a right-end visit = blocks of 1s separated by single 0s, ending [x, 1, 2] with x not 2 or 3.
// Start from every small member (and random larger ones), run T steps, and test every later visit for membership.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N (1<<24)
static unsigned char t[N];
static const int wr[6][2]={{1,0},{1,0},{1,1},{1,1},{0,1},{0,1}}, mv[6][2]={{1,-1},{1,1},{-1,-1},{1,-1},{0,1},{1,1}}, nx[6][2]={{1,2},{2,0},{3,0},{4,3},{-1,5},{3,0}};
static int ST0=2; static long starts=0, halts=0, visits=0, bad=0, badx[8]; static int shown=0;
static void check(int lo,int hi){ visits++; int why=0; for(int i=lo;i<hi;i++) if(!t[i]&&!t[i+1]){why=1;break;}
  if(!why){ if(!(t[hi]&&t[hi-1]&&!t[hi-2]&&t[hi-3]&&!t[hi-4])) why=2; else { int x=0; for(int i=hi-5;i>=lo&&t[i];i--)x++; if(x==0) why=(hi-5<lo)?5:6; else if(x==2||x==3) why=3; } }
  if(why){ bad++; badx[why]++; if(shown++<10){ printf("visit outside V (reason %d): ",why); int run=0; for(int i=lo;i<=hi+1;i++){ if(i<=hi&&t[i])run++; else { if(run)printf("%d ",run); run=0; if(i<hi&&!t[i+1])printf("| "); } } printf("\n"); } } }
static void go(int p,long T){ starts++; int lo=N/2,hi=p-1,s=ST0; for(long n=0;n<T;n++){ int b=t[p]; if(s==4&&b==0){halts++; if(shown++<10)printf("HALT\n"); return;} if(n>0&&s==2&&b==0&&p>hi) check(lo,hi); t[p]=wr[s][b]; int d=mv[s][b]; s=nx[s][b]; if(t[p]&&p>hi)hi=p; if(t[p]&&p<lo)lo=p; p+=d; if(p<8||p>N-8)return; } }
int main(int c,char**v){ int NB=atoi(v[1]), ML=atoi(v[2]); long T=atol(v[3]); int rnd=c>4?atoi(v[4]):0; srand(3);
 if(rnd<0){ ST0=0; memset(t,0,N); go(N/2,T); } else
 if(!rnd) for(int nb=1;nb<=NB;nb++){ long cnt=1; for(int i=0;i<nb;i++)cnt*=ML;
  for(long code=0;code<cnt;code++){ long cc=code; int len[16]; for(int i=0;i<nb;i++){ len[i]=1+cc%ML; cc/=ML; } if(len[nb-1]==2||len[nb-1]==3) continue;
   memset(t,0,N); int p=N/2; for(int i=0;i<nb;i++){ for(int j=0;j<len[i];j++)t[p++]=1; t[p++]=0; } t[p++]=1;t[p++]=0;t[p++]=1;t[p++]=1; go(p,T); } }
 else for(int k=0;k<rnd;k++){ int nb=1+rand()%NB; memset(t,0,N); int p=N/2; for(int i=0;i<nb;i++){ int len=1+rand()%ML; if(i==nb-1&&(len==2||len==3))len+=2; for(int j=0;j<len;j++)t[p++]=1; t[p++]=0; } t[p++]=1;t[p++]=0;t[p++]=1;t[p++]=1; go(p,T); }
 printf("starts %ld, halts %ld, later visits %ld, outside V %ld (double 0: %ld, tail not 0 1 0 1 1: %ld, block before the tail 2 or 3: %ld, other %ld)\n",starts,halts,visits,bad,badx[1],badx[2],badx[3],badx[5]+badx[6]); }
