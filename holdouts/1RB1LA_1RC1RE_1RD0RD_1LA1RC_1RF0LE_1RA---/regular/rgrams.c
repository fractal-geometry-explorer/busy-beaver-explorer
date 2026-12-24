// distinct left windows (M cells left of head) along runs. args: M steps ntapes seed skipvisits tiles
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned long long u;
static const char*TM[]={"1RB1LA","1RC1RE","1RD0RD","1LA1RC","1RF0LE","1RA---"};
#define HN (1<<22)
static u h[HN];static long cnt;static int M;static unsigned char *t;
static int add(u x){x++;u k=(x*0x9E3779B97F4A7C15ull)>>42;while(h[k]){if(h[k]==x)return 0;k=(k+1)&(HN-1);}h[k]=x;return ++cnt<HN/2;}
int main(int c,char**v){M=atoi(v[1]);long ms=atol(v[2]);int nt=atoi(v[3]);srand48(atoi(v[4]));int sk=atoi(v[5]),k=atoi(v[6]);int dump=c>7;
 int w[6][2],d[6][2],s[6][2];for(int i=0;i<6;i++)for(int j=0;j<2;j++){const char*p=TM[i]+3*j;if(p[0]=='-')w[i][j]=-1;else{w[i][j]=p[0]-'0';d[i][j]=p[1]=='R';s[i][j]=p[2]-'A';}}
 int N=1<<22;t=malloc(N);u mask=M==64?~0ull:(1ull<<M)-1;long halts=0,used=0;
 for(int q=0;q<nt;q++){memset(t,0,N);long p=N/2,st=0,lo=p,far=1;int vis=0;
  if(k>0){long b=p;if(lrand48()&1)t[p++]=1;for(int i=0;i<k;i++){int r=lrand48()%10;const char*x=r<5?"101011":r<8?"10":"11";for(;*x;x++)t[p++]=*x-'0';}for(const char*x="1010111111111";*x;x++)t[p++]=*x-'0';p-=2;lo=b;}
  u L=0;for(int i=M;i>=1;i--)L=L<<1|t[p+i];long n;
  for(n=0;n<ms;n++){int y=t[p];if(w[st][y]<0){halts++;break;}t[p]=w[st][y];
   if(!d[st][y]){L=((L<<1)|t[p])&mask;p--;}else{p++;L=(L>>1)|((u)t[p+M]<<(M-1));}
   st=s[st][y];if(p<lo){lo=p;if(far){vis++;far=0;}}else if(p>lo+44)far=1;
   if(p<M+5||p>N-5)break; if(vis>=sk)add(L);}
  used+=vis>=sk;
  if(!dump&&((q+1)&q)==0)printf("tapes %d windows %ld halts %ld used %ld\n",q+1,cnt,halts,used);}
 if(dump)for(long i=0;i<HN;i++)if(h[i])printf("%llu\n",h[i]-1);}
