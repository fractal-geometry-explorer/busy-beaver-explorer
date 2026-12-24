// random left tapes whose every window (from blank) is in the observed set. args: M file ntapes len steps seed
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned long long u;
static const char*TM[]={"1RB1LA","1RC1RE","1RD0RD","1LA1RC","1RF0LE","1RA---"};
#define HN (1<<20)
static u h[HN];static int has(u x){x++;u k=(x*0x9E3779B97F4A7C15ull)>>44;while(h[k]){if(h[k]==x)return 1;k=(k+1)&(HN-1);}return 0;}
static void add(u x){x++;u k=(x*0x9E3779B97F4A7C15ull)>>44;while(h[k]&&h[k]!=x)k=(k+1)&(HN-1);h[k]=x;}
#define N (1<<17)
static unsigned char t[N];
int main(int c,char**v){int M=atoi(v[1]);FILE*f=fopen(v[2],"r");u x;while(fscanf(f,"%llu",&x)==1)add(x);int nt=atoi(v[3]),len=atoi(v[4]);long ms=atol(v[5]);srand48(atoi(v[6]));
 int w[6][2],d[6][2],s[6][2];for(int i=0;i<6;i++)for(int j=0;j<2;j++){const char*p=TM[i]+3*j;if(p[0]=='-')w[i][j]=-1;else{w[i][j]=p[0]-'0';d[i][j]=p[1]=='R'?1:-1;s[i][j]=p[2]-'A';}}
 u mask=(1ull<<M)-1;long H[12]={0},R[12]={0};int shown=0,made=0;
 for(int q=0;q<nt;q++){char b[2000];int n;for(;;){u L=1;b[0]=1;n=1;while(n<len+(q&1)){int y=lrand48()&1;u a=((L<<1)|y)&mask;if(!has(a)){y^=1;a=((L<<1)|y)&mask;if(!has(a))break;}L=a;b[n++]=y;}
   if(n<len)continue; const char*e="1010111111111";for(;*e;e++)b[n++]=*e-48;break;}
  made++;memset(t,0,N);long p=N/2,lo=p;for(int i=0;i<n;i++)t[p+i]=b[i];p+=n-2;int st=0,vis=0,far=1;
  for(long k=0;k<ms;k++){int y=t[p];if(w[st][y]<0){H[vis>11?11:vis]++;if(shown++<6){printf("halt, visit %d, step %ld: ",vis,k);for(int i=0;i<n;i++)putchar('0'+b[i]);puts("");}break;}t[p]=w[st][y];p+=d[st][y];st=s[st][y];if(p<lo){lo=p;if(far){vis++;far=0;if(vis<12)R[vis]++;}}else if(p>lo+44)far=1;}}
 printf("tapes %d ; visits reached/halted:",made);for(int i=0;i<12;i++)printf(" %d:%ld/%ld",i,i?R[i]:made,H[i]);puts("");}
