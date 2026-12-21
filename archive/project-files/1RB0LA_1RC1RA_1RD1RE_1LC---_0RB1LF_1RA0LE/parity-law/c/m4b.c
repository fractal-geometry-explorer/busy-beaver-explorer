#include <stdio.h>
#include <stdlib.h>
int N=1<<24; unsigned char*t;
int main(int c,char**v){long long T=atoll(v[1]);
 const char*M="1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE";
 int w[6][2],mv[6][2],nx[6][2];
 for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*p=M+7*s+3*r; if(p[2]=='-'){nx[s][r]=-1;continue;} w[s][r]=p[0]-'0';mv[s][r]=p[1]=='R'?1:-1;nx[s][r]=p[2]-'A';}
 t=calloc(N,1); long h=N/2,lo=h,hi=h; int st=0; long long posL[12]={0}, posR[12]={0}; long long nbL=0,nbR=0;
 for(long long k=0;k<T;k++){int r=t[h];
  if(k%1009==0){
   long l2=lo; while(l2<h&&!t[l2])l2++; int idx=0;
   long i=l2; // from far left inward
   while(i<h-2){ if(!t[i]){i++;continue;} long j=i; while(j<h-2&&t[j]) j++; if(j>=h-2) break; long L=j-i; if(L%4==0) posL[idx<11?idx:11]++; idx++; nbL++; i=j; }
   long h2=hi; while(h2>h&&!t[h2])h2--; idx=0;
   i=h2; while(i>h+2){ if(t[i]){i--;continue;} long j=i; while(j>h+2&&!t[j]) j--; if(j<=h+2) break; long L=i-j; if(L>=2){ if(L%4==0) posR[idx<11?idx:11]++; idx++; nbR++;} i=j; }
  }
  int s2=nx[st][r]; if(s2<0){printf("halt %lld\n",k);return 0;}
  t[h]=w[st][r]; h+=mv[st][r]; st=s2; if(h>hi)hi=h; if(h<lo)lo=h;
 }
 printf("left 0mod4 by block idx from far end:"); for(int i=0;i<12;i++) printf(" %lld",posL[i]); printf("  (blocks seen %lld)\nright 0mod4 by gap idx from far end:",nbL); for(int i=0;i<12;i++) printf(" %lld",posR[i]); printf(" (gaps seen %lld)\n",nbR);
}
