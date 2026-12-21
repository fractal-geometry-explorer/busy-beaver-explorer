#include <stdio.h>
#include <stdlib.h>
#include <string.h>
// machine 1RB0LC_1RC1RE_1RD0RA_0LE0RF_1RA0LD_1LD---; prints T at true left-pass starts as run-length tokens
int W[6][2]={{1,0},{1,1},{1,0},{0,0},{1,0},{1,-1}};
int Mv[6][2]={{1,-1},{1,1},{1,1},{-1,1},{1,-1},{-1,0}};
int Nx[6][2]={{1,2},{2,4},{3,0},{4,5},{0,3},{3,-1}};
int main(int argc,char**argv){
  long N=1<<25; unsigned char*t=calloc(N,1);
  long p=N/2; int r=atoi(argv[1]); char*ds=argv[2]; long long maxn=atoll(argv[3]); int full=argc>4?atoi(argv[4]):0;
  long i=p; for(int k=0;k<r;k++)t[i++]=1;
  for(char*c=ds;*c;){int d=strtol(c,&c,10); if(*c==',')c++; t[i++]=0; for(int k=0;k<3*d+2;k++)t[i++]=1;}
  t[i++]=0;t[i++]=1; p=i; int st=1; long hi=i+2; long cmax=p, pmin=p-100;
  long long n=0; long long lastR=-100; long long lastev=0;
  while(n<maxn){
    int b=t[p];
    if(Nx[st][b]<0){printf("HALT %lld\n",n);return 0;}
    if(st==3&&b==0&&t[p-1]==1&&n-lastR<14&&p-pmin>=3){
      long e=hi; while(e>p&&!t[e])e--;
      printf("%lld %lld |",n,n-lastev); lastev=n;
      long q=p;
      while(q<=e){ long z=0; while(q<=e&&t[q]==0){z++;q++;} long a=0; while(q+1<=e+1&&q<=e&&t[q]==1&&t[q+1]==0&&q+1<=e){a++;q+=2;} long o=0; while(q<=e&&t[q]==1&&!(t[q+1]==0&&q+1<=e)){o++;q++;}
        if(z)printf(" z%ld",z); if(a)printf(" a%ld",a); if(o)printf(" 1x%ld",o); if(!z&&!a&&!o){printf(" ??");break;} }
      printf("\n"); pmin=p;
    }
    t[p]=W[st][b]; int mv=Mv[st][b]; st=Nx[st][b]; p+=mv; n++;
    if(p>hi)hi=p; if(p<pmin)pmin=p; if(mv==1)lastR=n;
    if(p<5||p>N-5){printf("OOB\n");return 1;}
  }
  return 0;
}
