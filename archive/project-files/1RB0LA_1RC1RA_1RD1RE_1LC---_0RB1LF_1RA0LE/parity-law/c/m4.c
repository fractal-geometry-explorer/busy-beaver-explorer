#include <stdio.h>
#include <stdlib.h>
int N=1<<24; unsigned char*t;
int main(int c,char**v){long long T=atoll(v[1]);
 const char*M="1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE";
 int w[6][2],mv[6][2],nx[6][2];
 for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*p=M+7*s+3*r; if(p[2]=='-'){nx[s][r]=-1;continue;} w[s][r]=p[0]-'0';mv[s][r]=p[1]=='R'?1:-1;nx[s][r]=p[2]-'A';}
 t=calloc(N,1); long h=N/2,lo=h,hi=h; int st=0; long long cl[10]={0}, cr[10]={0}; long long posL[12]={0}, posR[12]={0}; long long samp=0;
 for(long long k=0;k<T;k++){int r=t[h];
  if(k%1009==0){ samp++;
   // left blocks: between lo.. h-3, count 1-runs with len%4==0 that are bounded by zeros on both sides and fully left of h-2
   long l2=lo; while(l2<h&&!t[l2])l2++; int nL=0, idx=0;
   long i=h-3; while(i>=l2 && t[i]) i--; // skip open run
   while(i>=l2){ if(!t[i]){i--;continue;} long j=i; while(j>=l2&&t[j]) j--; long L=i-j; if(j>=l2 || 1){ if(L%4==0){nL++; posL[idx<11?idx:11]++;} } idx++; i=j; }
   long h2=hi; while(h2>h&&!t[h2])h2--; int nR=0; idx=0;
   i=h+3; while(i<=h2 && !t[i]) i++; 
   while(i<=h2){ if(t[i]){i++;continue;} long j=i; while(j<=h2&&!t[j]) j++; long L=j-i; if(L>=2){ if(L%4==0){nR++; posR[idx<11?idx:11]++;} idx++; } i=j; }
   cl[nL<9?nL:9]++; cr[nR<9?nR:9]++;
  }
  int s2=nx[st][r]; if(s2<0){printf("halt %lld\n",k);return 0;}
  t[h]=w[st][r]; h+=mv[st][r]; st=s2; if(h>hi)hi=h; if(h<lo)lo=h;
 }
 printf("samples %lld\nleft #0mod4 blocks:",samp); for(int i=0;i<10;i++) printf(" %lld",cl[i]); printf("\nright #0mod4 gaps:"); for(int i=0;i<10;i++) printf(" %lld",cr[i]);
 printf("\nleft pos(block idx from head):"); for(int i=0;i<12;i++) printf(" %lld",posL[i]); printf("\nright pos(gap idx from head):"); for(int i=0;i<12;i++) printf(" %lld",posR[i]); printf("\n");
}
