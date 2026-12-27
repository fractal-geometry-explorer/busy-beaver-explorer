// hopscan: usage hopscan STEPS [WIDTH]
// log hop episodes (F reads 0) of 1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA from blank tape
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N (1<<26)
static unsigned char t[N];
int main(int c,char**v){ long long T=atoll(v[1]); int W=c>2?atoi(v[2]):24;
 int p=N/2,s=0,lo=p,hi=p; long long n=0; int inhop=0; long long hopstart=0; int hp=0; int n001=0,n01=0; long long episodes=0;
 // transitions
 static const int wr[6][2]={{1,0},{1,0},{1,1},{1,1},{0,1},{0,1}}, mv[6][2]={{1,-1},{1,1},{-1,-1},{1,-1},{0,1},{1,1}}, nx[6][2]={{1,2},{2,0},{3,0},{4,3},{-1,5},{3,0}};
 for(;n<T;n++){ int b=t[p];
  if(s==5){ if(b==0){ if(!inhop){inhop=1;hopstart=n;hp=p;n001=n01=0; episodes++;
        printf("hop step %lld pos-from-left %d width %d  before: ",n,p-lo,hi-lo+1); for(int i=p-6;i<p+W;i++){ if(i==p)printf("F>"); putchar('0'+t[i]);} }
       if(t[p+1]==0){ n001++; if(t[p+2]==0){printf(" HALTCTX\n");} } else n01++; }
     else if(inhop){ inhop=0; printf("  end +%d cells, %d tok01 %d tok001, after: ",p-hp,n01,n001); for(int i=p-4;i<p+12;i++){ if(i==p)printf("F>"); putchar('0'+t[i]);} printf(" rightdist %d\n",hi-p);} }
  if(s==4&&b==0){printf("HALT at %lld\n",n);return 0;}
  t[p]=wr[s][b]; int d=mv[s][b]; s=nx[s][b]; p+=d; if(p<lo)lo=p; if(p>hi)hi=p; if(p<8||p>N-64){printf("tape end\n");break;} }
 printf("episodes %lld steps %lld width %d\n",episodes,n,hi-lo+1); }
