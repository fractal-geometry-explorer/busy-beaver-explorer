// evis M STEPS SKIP w Z : distinct w-windows of the tape (incl. blank right end) and distinct Z-prefixes at visits "state E on the never-visited cell left of the tape", after step SKIP
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef uint64_t u64;
#define HS (1<<22)
static u64 H[2][HS];static int add(int t,u64 x){x|=1ULL<<62;u64 h=(x*0x9E3779B97F4A7C15ULL)>>42;while(H[t][h]){if(H[t][h]==x)return 0;h=(h+1)&(HS-1);}H[t][h]=x;return 1;}
int main(int c,char**v){const char*m=v[1];long long ST=atof(v[2]),SK=atof(v[3]);int w=atoi(v[4]),Z=atoi(v[5]);int W[6][2],D[6][2],N[6][2];for(int s=0;s<6;s++)for(int b=0;b<2;b++){const char*t=m+s*7+b*3;if(t[0]=='-'){N[s][b]=-1;continue;}W[s][b]=t[0]-'0';D[s][b]=t[1]=='R'?1:-1;N[s][b]=t[2]-'A';}
 long SZ=1<<27;char*tp=calloc(SZ,1);long p=SZ/2,lo=p,hi=p;int s=0;
 for(long long n=0;n<ST;n++){if(p<lo){lo=p;if(s==4&&n>=SK){u64 x=0;for(long i=lo+1;i<=hi+w+1;i++){x=((x<<1)|tp[i])&((1ULL<<w)-1);if(i>=lo+w&&add(0,x)){printf("W ");for(int j=w-1;j>=0;j--)putchar('0'+(x>>j&1));puts("");}}
    x=14695981039346656037ULL;for(int i=1;i<=Z;i++)x=(x^(tp[lo+i]+1))*1099511628211ULL;x&=(1ULL<<61)-1;if(add(1,x)){printf("P ");for(int j=1;j<=Z;j++)putchar('0'+tp[lo+j]);puts("");}}}
  if(p>hi)hi=p;int b=tp[p];tp[p]=W[s][b];p+=D[s][b];s=N[s][b];}}
