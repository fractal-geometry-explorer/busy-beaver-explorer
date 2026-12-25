// Random left tapes of K words: how many halt, end in the regular mode, or neither within the step limit, and when
// (counts by the power of ten of the step number).   gcc -O2 -o fate fate.c && ./fate SEED TAPES WORDS MAXSTEPS
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static const char*T[]={"1RB1LA","1RC1RE","1RD0RD","1LA1RC","1RF0LE","1RA---"};
#define N 400000
static unsigned char t[N];
int main(int c,char**v){srand48(atoi(v[1]));int nt=atoi(v[2]),k=atoi(v[3]);long ms=atol(v[4]);
 int w[6][2],d[6][2],s[6][2];for(int i=0;i<6;i++)for(int j=0;j<2;j++){const char*p=T[i]+3*j;if(p[0]=='-')w[i][j]=-1;else{w[i][j]=p[0]-'0';d[i][j]=p[1]=='R'?1:-1;s[i][j]=p[2]-'A';}}
 int H=0,B=0,R=0;long hh[12]={0},rr[12]={0};for(int q=0;q<nt;q++){memset(t,0,N);int p=100000,lo=p;
  for(int i=0;i<k;i++){int r=lrand48()%10;const char*x=r<5?"101011":r<8?"10":"11";for(;*x;x++)t[p++]=*x-'0';}
  const char*e="1010111111111";for(;*e;e++)t[p++]=*e-'0';p-=2;int st=0,ln=0,run=0,nv=0,out=0;long at=0;char b[64][61];
  for(long n=0;n<ms;n++){int y=t[p];if(w[st][y]<0){out=1;at=n;break;}t[p]=w[st][y];p+=d[st][y];st=s[st][y];if(p>lo+60)ln=1;
   if(p<lo){lo=p;if(ln){char*z=b[nv&63];z[0]=st;memcpy(z+1,t+p,60);if(nv>1&&!memcmp(z,b[(nv-2)&63],61)){if(++run>=8){out=2;at=n;break;}}else run=0;nv++;}ln=0;}
   if(p>N-9)break;}
  {int b=0;for(long z=at;z>=10;z/=10)b++;if(out==1)hh[b]++;if(out==2)rr[b]++;}if(out==1)H++;else if(out==2)B++;else R++;}
 printf("words %2d steps %s: tapes %d halt %d regular %d other %d\n",k,v[4],nt,H,B,R);printf("  halts by power of ten:");for(int i=0;i<11;i++)printf(" %ld",hh[i]);printf("\n  regular by power of ten:");for(int i=0;i<11;i++)printf(" %ld",rr[i]);puts("");}
