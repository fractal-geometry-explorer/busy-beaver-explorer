#include <stdio.h>
#include <stdlib.h>
#include <string.h>
// start: 1^r digits, head on T[0] in state D. print events: n | r ds | T raw
int W[6][2]={{1,0},{1,1},{1,0},{0,0},{1,0},{1,-1}};
int Mv[6][2]={{1,-1},{1,1},{1,1},{-1,1},{1,-1},{-1,0}};
int Nx[6][2]={{1,2},{2,4},{3,0},{4,5},{0,3},{3,-1}};
int main(int argc,char**argv){
  long N=1<<22; unsigned char*t=calloc(N,1);
  long p=N/4; int r=atoi(argv[1]); char*ds=argv[2]; char*T=argv[3]; long long maxn=atoll(argv[4]); int every=atoi(argv[5]);
  long i=p; for(int k=0;k<r;k++)t[i++]=1;
  if(strcmp(ds,"-")) for(char*c=ds;*c;){int d=strtol(c,&c,10); if(*c==',')c++; t[i++]=0; for(int k=0;k<3*d+2;k++)t[i++]=1;}
  p=i; for(char*c=T;*c;c++) t[i++]=*c-'0';
  int st=3; long hi=i+2; long pmin=p-100; long long n=0,lastR=-100; int armed=1; long cnt=0;
  while(n<maxn){
    int b=t[p];
    if(Nx[st][b]<0){printf("HALT %lld\n",n);return 0;}
    int armed_now=(p-pmin>=3); if(armed_now)armed=1;
    if(armed&&st==3&&b==0&&t[p-1]==1&&n-lastR<14&&({long q=p-1,L=0; while(t[q]){L++;q--;} L>=2&&(L-2)%3==0;})){ armed=0;
      cnt++;
      if(cnt%every==0){
      // left side parse
      long q=0; while(!t[q])q++; long rr=0; while(t[q]){rr++;q++;}
      printf("E %lld %ld ",n,rr); int first=1;
      while(q<p){ if(t[q]!=0){printf("BAD");break;} q++; long L=0; while(t[q]){L++;q++;} if((L-2)%3||L<2){printf("?%ld",L);} else printf("%s%ld",first?"":",",(L-2)/3); first=0;}
      if(first)printf("-");
      long e=hi; while(e>p&&!t[e])e--;
      printf(" "); for(long z=p;z<=e;z++)putchar('0'+t[z]); printf("\n");}
      pmin=p;
    }
    t[p]=W[st][b]; int mv=Mv[st][b]; st=Nx[st][b]; p+=mv; n++;
    if(p>hi)hi=p; if(p<pmin)pmin=p; if(mv==1)lastR=n;
    if(p<5||p>N-5){printf("OOB\n");return 1;}
  }
  return 0;
}
