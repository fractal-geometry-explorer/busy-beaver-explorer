// drec MACHINE NSTEPS T0 T1: run from blank, print D-turn records T0..T1 (head leaves the right end to the left in state D): turn step len tape
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int W[6][2],Dm[6][2],S[6][2];
void parse(const char*m){for(int q=0;q<6;q++)for(int y=0;y<2;y++){const char*t=m+7*q+3*y; if(t[2]=='-'){S[q][y]=-1;continue;} W[q][y]=t[0]-'0';Dm[q][y]=t[1]=='R'?1:-1;S[q][y]=t[2]-'A';}}
int main(int c,char**v){parse(v[1]);long long N=atoll(v[2]);long long T0=atoll(v[3]),T1=atoll(v[4]);
 long long SZ=1LL<<24;unsigned char*t=calloc(SZ,1);long long h=SZ/2,lo=h,hi=h;int q=0;long long turns=0;
 for(long long i=0;i<N;i++){int y=t[h];int s=S[q][y];if(s<0){printf("HALT %lld\n",i);return 0;}
  long long ph=h;t[h]=W[q][y];h+=Dm[q][y];q=s;if(h<lo)lo=h;if(h>hi)hi=h;else if(ph==hi&&h<ph&&q==3){turns++;
   if(turns>=T0&&turns<=T1){printf("%lld %lld %lld ",turns,i,hi-lo+1);for(long long k=lo;k<=hi;k++)putchar('0'+t[k]);putchar('\n');}
   if(turns>T1)return 0;}}}
