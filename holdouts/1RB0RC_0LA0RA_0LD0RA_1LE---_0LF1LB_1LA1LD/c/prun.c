// prun MACHINE NTURNS < tape: start at a D-turn record (head on hi-1, state D), print the next NTURNS D-turn records: turn len tape. Env ONLY00: print only records ending 00 (sibling).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int W[6][2],Dm[6][2],S[6][2];
void parse(const char*m){for(int q=0;q<6;q++)for(int y=0;y<2;y++){const char*t=m+7*q+3*y; if(t[2]=='-'){S[q][y]=-1;continue;} W[q][y]=t[0]-'0';Dm[q][y]=t[1]=='R'?1:-1;S[q][y]=t[2]-'A';}}
static char buf[1<<24];
int main(int c,char**v){parse(v[1]);long long NT=atoll(v[2]);if(scanf("%s",buf)!=1)return 1;long long L=strlen(buf);
 long long SZ=1LL<<25;unsigned char*t=calloc(SZ,1);long long base=SZ/2;for(long long i=0;i<L;i++)t[base+i]=buf[i]-'0';
 long long lo=base,hi=base+L-1,h=hi-1;int q=3;long long turns=0;
 for(long long i=0;;i++){int y=t[h];int s=S[q][y];if(s<0){printf("HALT %lld\n",i);return 0;}
  long long ph=h;t[h]=W[q][y];h+=Dm[q][y];q=s;if(h<lo)lo=h;if(h>hi)hi=h;else if(ph==hi&&h<ph&&q==3){turns++;
   if(getenv("ONLY00")&&!(t[hi]==0&&t[hi-1]==0))continue; printf("%lld %lld ",turns,hi-lo+1);for(long long k=lo;k<=hi;k++)putchar('0'+t[k]);putchar('\n');if(turns>=NT)return 0;}
  if(lo<100||hi>SZ-100){printf("OOB\n");return 1;}}}
