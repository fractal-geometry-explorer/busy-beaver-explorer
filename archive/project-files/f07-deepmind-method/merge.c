// do runs of table T from start states s1 and s2 reach a common configuration? Zobrist hashing.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define SZ (1<<22)
int W[6][2],D[6][2],S[6][2];
uint64_t Z[SZ], ZS[6]; uint64_t PW[SZ], IPW[SZ];
#define MOD 2305843009213693951ULL
static uint64_t mm(uint64_t a,uint64_t b){__uint128_t r=(__uint128_t)a*b; uint64_t lo=(uint64_t)(r&MOD), hi=(uint64_t)(r>>61); uint64_t x=lo+hi; if(x>=MOD)x-=MOD; return x;}
static uint64_t pw(uint64_t a,uint64_t e){uint64_t r=1;while(e){if(e&1)r=mm(r,a);a=mm(a,a);e>>=1;}return r;}
uint64_t rnd(){static uint64_t x=88172645463325252ULL;x^=x<<13;x^=x>>7;x^=x<<17;return x;}
typedef struct{uint64_t h;long long t;} E;
int cmp(const void*a,const void*b){uint64_t x=((E*)a)->h,y=((E*)b)->h;return x<y?-1:x>y;}
E* run(int s0,long long N){unsigned char*tp=calloc(SZ,1);long long p=SZ/2;int q=s0;uint64_t h=0;E*e=malloc(sizeof(E)*N);
for(long long i=0;i<N;i++){ // config hash includes position relative? use absolute position: same position since both start at SZ/2? configs equal up to translation -> include head offset via hashing relative... use absolute and accept translation mismatch
 e[i].h=mm(h,IPW[p])^ZS[q];e[i].t=i;int b=tp[p];if(S[q][b]<0){e[i].t=-1;break;}
 if(tp[p]!=W[q][b]){ if(W[q][b]) h=(h+PW[p])%MOD; else h=(h+MOD-PW[p])%MOD; } tp[p]=W[q][b];p+=D[q][b];q=S[q][b];}
 return e;}
int main(int c,char**v){char*m=v[1];long long N=atoll(v[4]);
uint64_t r0=1234567891011ULL, ir=pw(r0,MOD-2); PW[0]=1;IPW[0]=1; for(int i=1;i<SZ;i++){PW[i]=mm(PW[i-1],r0);IPW[i]=mm(IPW[i-1],ir);}for(int i=0;i<6;i++)ZS[i]=rnd();
for(int q=0;q<6;q++)for(int b=0;b<2;b++){char*t=m+q*7+b*3;if(t[0]=='-'){S[q][b]=-1;continue;}W[q][b]=t[0]-'0';D[q][b]=t[1]=='R'?1:-1;S[q][b]=t[2]-'A';}
E*a=run(v[2][0]-'A',N),*b=run(v[3][0]-'A',N);qsort(a,N,sizeof(E),cmp);
for(long long i=0;i<N;i++){E k=b[i];E*f=bsearch(&k,a,N,sizeof(E),cmp);if(f){printf("merge: run %s step %lld = run %s step %lld\n",v[3],b[i].t,v[2],f->t);return 0;}}
printf("no merge in %lld steps (translation-invariant)\n",N);}
