// gsim.c: run the machine from any tape. ./gsim TAPE STATE MAXSTEPS NEXTR [TRACE]
// TAPE is a string of 0 and 1 with ^ before the cell under the head. Prints the tape each time the head, in state D,
// reaches a new cell on the right, and stops after NEXTR such lines. TRACE=n also prints every turn after a run of n or more steps.
// Environment: RAW=1 prints tapes uncompressed; FA and FB (cell offsets from the tape start) report the deepest left turn between them.
// Build: gcc -O3 -o gsim gsim.c
// gsim TAPE STATE MAXSTEPS NEXTR : tape string with '^' before head cell. prints tape at first NEXTR new-right-extreme events in state D, and max intrusion info
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N (1<<24)
static unsigned char t[N];
int lo,hi;
void dump(long long i,int st,int pos,int showhead){
  printf("%lld %c ",i,'A'+st);
  int p=lo;
  while(p<=hi){
    if(showhead&&p==pos) printf("%s",(st==2||st==4)?"<":">");
    int q=p; while(q+4<=hi && t[q]==t[q+4] && !(showhead&&pos>p && pos<=q+4)) q++;
    int len=q+4-p;
    if(len>=40 && !getenv("RAW")){ printf("[%d%d%d%d^%d.%d]",t[p],t[p+1],t[p+2],t[p+3],len/4,len%4); p+=len; }
    else {putchar('0'+t[p]);p++;}
  }
  printf("\n");
}
int main(int c,char**v){
  const char*tm="1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD";
  int w[6][2],d[6][2],n[6][2];
  for(int s=0;s<6;s++)for(int b=0;b<2;b++){const char*p=tm+s*7+b*3; if(p[0]=='-'){n[s][b]=-1;continue;} w[s][b]=p[0]-'0';d[s][b]=p[1]=='R'?1:-1;n[s][b]=p[2]-'A';}
  int pos=-1,st=v[2][0]-'A'; long long max=atoll(v[3]); int nextr=atoi(v[4]); int trace=c>5?atoi(v[5]):0;
  int p=N/2; lo=p;
  for(const char*s=v[1];*s;s++){ if(*s=='^'){pos=p;continue;} t[p++]=*s-'0'; }
  hi=p-1; if(pos>hi)hi=pos; int ld=-1,run=0; int FA=getenv("FA")?atoi(getenv("FA"))+N/2:-1, FB=getenv("FB")?atoi(getenv("FB"))+N/2:-1, mx=-1; long long nt=0;
  for(long long i=0;i<max;i++){
    int b=t[pos]; if(n[st][b]<0){printf("HALT %lld\n",i);dump(i,st,pos,1);return 0;}
    int dd=d[st][b];
    if(dd!=ld){ if(dd<0&&FA>=0&&pos>FA+8&&pos<FB){nt++; if(pos>mx)mx=pos;} if(trace&&run>=trace) dump(i,st,pos,1); run=0; ld=dd;} else run++;
    t[pos]=w[st][b]; st=n[st][b]; pos+=dd;
    if(pos<lo)lo=pos;
    if(pos>hi){hi=pos; if(st==3){dump(i+1,st,pos,0); if(--nextr<=0){ if(FA>=0)printf("DEPTH %d TURNS %lld\n",mx<0?-1:(mx-FA)/4,nt); return 0;}}}
  }
  printf("TIMEOUT\n"); return 0;
}
