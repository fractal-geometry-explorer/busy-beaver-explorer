// cross TAPE STATE X0 NEV MAXSTEPS : print "X step state left|right" at each step of the head from cell X0 to X0+1
// (left = tape up to X0, right = tape after it). Stops after NEV events, at "EXT" (state D on a new right cell) or HALT.
#include <stdio.h>
#include <stdlib.h>
#define N (1<<24)
static unsigned char t[N];
int main(int c,char**v){
  const char*tm="1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD";
  int w[6][2],d[6][2],n[6][2];
  for(int s=0;s<6;s++)for(int b=0;b<2;b++){const char*p=tm+s*7+b*3; if(p[0]=='-'){n[s][b]=-1;continue;} w[s][b]=p[0]-'0';d[s][b]=p[1]=='R'?1:-1;n[s][b]=p[2]-'A';}
  int pos=-1,st=v[2][0]-'A'; int base=N/2,p=base,lo=base,hi;
  for(const char*s=v[1];*s;s++){ if(*s=='^'){pos=p;continue;} t[p++]=*s-'0'; }
  hi=p-1; if(pos>hi)hi=pos; int x0=base+atoi(v[3]); long long nev=atoll(v[4]),max=atoll(v[5]);
  for(long long i=0;i<max;i++){
    int b=t[pos]; if(n[st][b]<0){printf("HALT %lld\n",i);return 0;}
    int dd=d[st][b]; t[pos]=w[st][b]; st=n[st][b]; int np=pos+dd;
    if(np<lo)lo=np;
    if(pos==x0 && np==x0+1){ printf("X %lld %c ",i+1,'A'+st); for(int q=lo;q<=hi;q++){ if(q==x0+1)putchar('|'); putchar('0'+t[q]); } printf("\n"); if(--nev<=0) return 0; }
    if(np>hi){ hi=np; if(st==3){ printf("EXT %lld D ",i+1); for(int q=lo;q<=hi;q++) putchar('0'+t[q]); printf("\n"); return 0; } }
    pos=np;
  }
  printf("TIMEOUT\n");
}
