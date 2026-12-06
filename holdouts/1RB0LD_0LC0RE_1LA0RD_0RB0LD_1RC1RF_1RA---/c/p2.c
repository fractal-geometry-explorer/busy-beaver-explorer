// usage: ./p2 STEPS  -- every P2 window (C0 writes the left cell of 1 1 1 and moves left): tape at birth, state the head re-enters the cell in
// log P2 births (C0 writes cell a, a+1,a+2 already 1, head moves L) with left context, and the state entering cell a later
#include <stdio.h>
#include <stdlib.h>
#define N (1<<17)
unsigned char tape[N];
int main(int argc,char**argv){
  const char*m="1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA---"; long long mx=atoll(argv[1]);
  int nwv[6][2],mv[6][2],ns[6][2];
  for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*p=m+s*7+r*3; if(p[2]=='-'){ns[s][r]=-1;continue;} nwv[s][r]=p[0]-'0'; mv[s][r]=p[1]=='R'?1:-1; ns[s][r]=p[2]-'A';}
  long pos=N/2,lo=pos; int st=0; long long t=0; long A=-1; long long tb=0; long minp=0; int nb=0;
  const char*S="ABCDEF"; long long vis=0, n2=0;
  while(t<mx){int r=tape[pos]; int s2=ns[st][r]; if(s2<0){printf("HALT %lld\n",t);return 0;}
    if(A>=0){ if(pos==A){ printf("   enter a in %c after %lld steps, leftmost a%+ld, bounces at a-1: %d, tape a..a+2=%d%d%d\n",S[st],t-tb,minp-A,nb,tape[A],tape[A+1],tape[A+2]); A=-1;} else { if(pos<minp)minp=pos; if(pos==A-1 && mv[st][r]<0) nb++; } }
    if(st==2&&r==0&&tape[pos+1]&&tape[pos+2]){ n2++; if(A>=0) printf("NESTED\n"); A=pos; tb=t; minp=pos; nb=0;
      printf("P2 t=%lld visit#%lld a=%ld (lo %+ld): ",t,vis,pos-N/2,lo-pos); for(long x=pos-60;x<=pos+6;x++){ if(x==pos)putchar('|'); putchar('0'+tape[x]);} printf("\n"); }
    tape[pos]=nwv[st][r]; pos+=mv[st][r]; st=s2; t++; if(pos<lo){lo=pos; vis++;}
  }
  printf("END %lld P2 %lld\n",t,n2);
}
