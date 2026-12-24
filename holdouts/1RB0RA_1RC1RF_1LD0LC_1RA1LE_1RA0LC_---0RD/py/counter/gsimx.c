// gsimx TAPE STATE X0 : run from TAPE (0/1 string, ^ before head cell) until the head, after the tape has grown to the
// left, steps from cell X0 to X0+1 (X0 counted from the first cell of TAPE). Prints: steps, state, lo offset, raw tape with ^.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N (1<<24)
static unsigned char t[N];
int main(int c,char**v){
  const char*tm="1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD";
  int w[6][2],d[6][2],n[6][2];
  for(int s=0;s<6;s++)for(int b=0;b<2;b++){const char*p=tm+s*7+b*3; if(p[0]=='-'){n[s][b]=-1;continue;} w[s][b]=p[0]-'0';d[s][b]=p[1]=='R'?1:-1;n[s][b]=p[2]-'A';}
  int pos=-1,st=v[2][0]-'A'; int base=N/2,p=base,lo=base,hi;
  for(const char*s=v[1];*s;s++){ if(*s=='^'){pos=p;continue;} t[p++]=*s-'0'; }
  hi=p-1; if(pos>hi)hi=pos; int x0=base+atoi(v[3]);
  for(long long i=0;i<4000000000LL;i++){
    int b=t[pos]; if(n[st][b]<0){printf("HALT\n");return 0;}
    int dd=d[st][b]; t[pos]=w[st][b]; st=n[st][b]; int np=pos+dd;
    if(np<lo)lo=np; if(np>hi)hi=np;
    if(lo<base && pos==x0 && np==x0+1){ printf("%lld %c %d ",i+1,'A'+st,lo-base); for(int q=lo;q<=hi;q++){ if(q==np)putchar('^'); putchar('0'+t[q]); } printf("\n"); return 0; }
    if(np>p+2){ printf("NOOVERFLOW\n"); return 0; }
    pos=np;
  }
  printf("TIMEOUT\n");
}
