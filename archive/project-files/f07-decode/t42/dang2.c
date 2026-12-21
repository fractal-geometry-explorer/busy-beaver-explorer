#include <stdio.h>
#include <stdlib.h>
#define N (1<<24)
static unsigned char tp[N];
int main(int argc,char**argv){
 const char*m="1RB1LD_1RC0LA_0RD1RB_1RE0RF_0LA1LE_---0RA";
 long long T=atof(argv[1]); long long every=atoll(argv[2]); int W[6][2],D[6][2],NS[6][2];
 for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*c=m+s*7+r*3; if(c[0]=='-'){NS[s][r]=-1;continue;} W[s][r]=c[0]-'0';D[s][r]=c[1]=='R'?1:-1;NS[s][r]=c[2]-'A';}
 long p=N/2,lo=p,hi=p; int s=0; long long n=0;
 for(long long t=0;t<T;t++){int r=tp[p];
  if(s==2&&r==0&&tp[p+1]==1){ n++; if(n%every==0){ printf("%lld pos=%ld/%ld ",t,p-lo,hi-lo);
     for(long q=p-40;q<=p+40;q++){ if(q==p)putchar('[');putchar('0'+tp[q]); if(q==p)putchar(']');} putchar('\n');}}
  int ns=NS[s][r]; if(ns<0){printf("HALT %lld\n",t);return 0;}
  tp[p]=W[s][r];p+=D[s][r];s=ns; if(p<lo)lo=p; if(p>hi)hi=p;}
 printf("n=%lld\n",n);
}
