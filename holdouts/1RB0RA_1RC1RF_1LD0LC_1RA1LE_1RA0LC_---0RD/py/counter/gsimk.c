// gsimk TAPE STATE MAXSTEPS K : run; print the raw tape (with ^ before the head) at "marker snapshots":
// head in state C on a 0 with 00011 to its left and 1001 to its right, further right than the last snapshot.
// Also stops (printing "EXT ...") when the head in state D reaches a new cell on the right, and on HALT.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N (1<<24)
static unsigned char t[N];
int lo,hi;
void dump(const char*tag,long long i,int st,int pos){ printf("%s %lld %c ",tag,i,'A'+st); for(int q=lo;q<=hi;q++){ if(q==pos)putchar('^'); putchar('0'+t[q]); } if(pos>hi)putchar('^'); printf("\n"); }
int main(int c,char**v){
  const char*tm="1RB0RA_1RC1RF_1LD0LC_1RA1LE_1RA0LC_---0RD";
  int w[6][2],d[6][2],n[6][2];
  for(int s=0;s<6;s++)for(int b=0;b<2;b++){const char*p=tm+s*7+b*3; if(p[0]=='-'){n[s][b]=-1;continue;} w[s][b]=p[0]-'0';d[s][b]=p[1]=='R'?1:-1;n[s][b]=p[2]-'A';}
  int pos=-1,st=v[2][0]-'A'; long long max=atoll(v[3]); int K=atoi(v[4]);
  long long samp=getenv("SAMP")?atoll(getenv("SAMP")):0;
  int p=N/2; lo=p;
  for(const char*s=v[1];*s;s++){ if(*s=='^'){pos=p;continue;} t[p++]=*s-'0'; }
  hi=p-1; if(pos>hi)hi=pos; int last=-1;
  for(long long i=0;i<max;i++){
    if(st==2 && pos>last && t[pos]==0 && t[pos-1]==1&&t[pos-2]==1&&t[pos-3]==0&&t[pos-4]==0&&t[pos-5]==0 && t[pos+1]==1&&t[pos+2]==0&&t[pos+3]==0&&t[pos+4]==1 && i>0){
      last=pos; dump("SNAP",i,st,pos); if(--K<=0) return 0; }
    if(samp && i%samp==0 && i) dump("SAMP",i,st,pos);
    int b=t[pos]; if(n[st][b]<0){dump("HALT",i,st,pos);return 0;}
    t[pos]=w[st][b]; int dd=d[st][b]; st=n[st][b]; pos+=dd;
    if(pos<lo)lo=pos;
    if(pos>hi){hi=pos; if(st==3){dump("EXT",i+1,st,pos); return 0;}}
  }
  dump("TIMEOUT",max,st,pos); return 0;
}
