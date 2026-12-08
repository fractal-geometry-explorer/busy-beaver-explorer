// Event-to-event simulator for 1RB1LC_1LA1RE_0RD0LA_---1LB_1LD0RF_0RE1RB (or another machine with the same event shape).
// stdin lines: "z W" (W in digits 0/1). Runs from C>0 (1 0)^z W (cells) until NEV further events (C at the leftmost
// cell reading 0); prints each event "steps z W", right-end arrivals "END state steps", and HALT.
// usage: ./evsim NEV MAXSTEPS [MACHINE]
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N (1<<22)
static unsigned char tape[N];
int tw[6][2], td[6][2], tq[6][2];
int main(int argc,char**argv){
  const char*m=argc>3?argv[3]:"1RB1LC_1LA1RE_0RD0LA_---1LB_1LD0RF_0RE1RB";
  for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*p=m+7*s+3*r; if(p[2]=='-'){tq[s][r]=-1;continue;} tw[s][r]=p[0]-'0'; td[s][r]=p[1]=='R'?1:-1; tq[s][r]=p[2]-'A';}
  int nev=atoi(argv[1]); long long maxs=atoll(argv[2]);
  int z; static char W[1<<20];
  while(scanf("%d %s",&z,W)==2){
    memset(tape,0,N); long h=N/2, lo=h; int q=2; long p=h+1;
    for(int i=0;i<z;i++){tape[p++]=1;tape[p++]=0;}
    for(int i=0;W[i];i++){tape[p++]=1;tape[p++]=W[i]-'0';}
    long mx=p-1; while(!tape[mx])mx--;
    long long t=0; int ev=0;
    while(ev<nev && t<maxs){
      int r=tape[h]; int nq=tq[q][r]; if(nq<0){printf("HALT %lld\n",t+1);break;}
      tape[h]=tw[q][r]; long h0=h; h+=td[q][r]; q=nq; t++;
      if(tape[h0] && h0>mx) mx=h0;
      else if(!tape[h0] && h0==mx) while(mx>0 && !tape[mx]) mx--;
      if(h>h0 && h>mx) printf("END %c %lld\n",'A'+q,t);  // the head steps onto the blank right of every 1
      if(h<lo){ lo=h; if(q==2 && !tape[h]){
          long pp=h+1; int zz=0; while(tape[pp]==1&&tape[pp+1]==0){zz++;pp+=2;}
          long e=N-1; while(!tape[e])e--; 
          printf("%lld %d ",t,zz); for(long i=pp;i<=e;i+=2) putchar(tape[i]? (tape[i+1]?'1':'0') : (tape[i+1]?'x':'_')); putchar('\n'); ev++; fflush(stdout);} }
      if(h<=0||h>=N-1){printf("OUT\n");break;}
    }
    puts("--");
  }
}
