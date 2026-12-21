#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int RRMIN=3;
// machine 1RB0LC_1RC1RE_1RD0RA_0LE0RF_1RA0LD_1LD---  states A..F = 0..5
int W[6][2]={{1,0},{1,1},{1,0},{0,0},{1,0},{1,-1}};
int Mv[6][2]={{1,-1},{1,1},{1,1},{-1,1},{1,-1},{-1,0}};
int Nx[6][2]={{1,2},{2,4},{3,0},{4,5},{0,3},{3,-1}};
int main(int argc,char**argv){
  long N=1<<24; unsigned char*t=calloc(N,1);
  long p=N/2; int r=atoi(argv[1]); char*ds=argv[2]; long long maxn=atoll(argv[3]);
  long i=p; for(int k=0;k<r;k++)t[i++]=1;
  for(char*c=ds;*c;){int d=strtol(c,&c,10); if(*c==',')c++; t[i++]=0; for(int k=0;k<3*d+2;k++)t[i++]=1;}
  t[i++]=0;t[i++]=1; p=i; int st=1; long hi=i+2;
  long long n=0; long long lastR=-100; static char sk[100000];
  while(n<maxn){
    int b=t[p];
    if(Nx[st][b]<0){printf("HALT %lld\n",n);return 0;}
    if(st==3&&b==0&&t[p-1]==1&&n-lastR<14){
      // skeleton of T=t[p..hi]
      long e=hi; while(e>p&&!t[e])e--;
      int k=0; long q=p; int inrun=0;
      while(q<=e && k<99000){
        if(t[q]==0){q++; if(!inrun){sk[k++]='_';inrun=1;} continue;}
        if(q+1<=e+1 && t[q]==1 && t[q+1]==0 && q+1<=e){q+=2; if(!inrun){sk[k++]='_';inrun=1;} continue;}
        sk[k++]='1'; q++; inrun=0;
      }
      sk[k]=0; if(strcmp(sk,"_1")&&strcmp(sk,"_")){ long q2; for(q2=p;q2<e;q2++) if(t[q2]&&t[q2+1]) break; printf("S %s pos=%ld ctx=",sk,q2-p); for(long z=q2-8;z<q2+10;z++) putchar(z<p?'.':'0'+t[z]); printf(" endlen=%ld\n", e-q2);}
    }
    t[p]=W[st][b]; int mv=Mv[st][b]; st=Nx[st][b]; p+=mv; n++;
    if(p>hi)hi=p; if(mv==1)lastR=n;
    if(p<5||p>N-5){printf("OOB\n");return 1;}
  }
  return 0;
}
