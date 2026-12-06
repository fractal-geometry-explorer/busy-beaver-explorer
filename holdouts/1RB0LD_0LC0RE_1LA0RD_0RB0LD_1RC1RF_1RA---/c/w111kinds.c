// usage: ./w111kinds STEPS  -- every 1 1 1 window by (writing transition, offset of window start from the written cell), first read, destroyer
// classify 111 windows: creation (state,read,offset of window start rel. to written cell), first head entry (side,state), destroyer
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N (1<<17)
unsigned char tape[N];
typedef struct {long a; long long born; int ctype; int entered; char ctx[48];} W;
W w[256]; int nw=0;
long long hist[4096];
int main(int argc,char**argv){
  const char*m="1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA---"; long long mx=atoll(argv[1]);
  int nwv[6][2],mv[6][2],ns[6][2];
  for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*p=m+s*7+r*3; if(p[2]=='-'){ns[s][r]=-1;continue;} nwv[s][r]=p[0]-'0'; mv[s][r]=p[1]=='R'?1:-1; ns[s][r]=p[2]-'A';}
  long pos=N/2,lo=pos,hi=pos; int st=0; long long t=0;
  // key: creation (st*2+r)*8+(a-pos+2) ; entry: side(0 L,1 R, 2 inside-at-birth)*6+state ; destroy: state*2... 
  static long long cnt[64][32][8]; static long long maxd=0;
  while(t<mx){int r=tape[pos]; int s2=ns[st][r]; if(s2<0){printf("HALT %lld\n",t);return 0;}
    int wv=nwv[st][r];
    // entry check: head moving onto a window cell? check windows containing pos that are not yet entered
    for(int i=0;i<nw;i++) if(!w[i].entered && pos>=w[i].a && pos<=w[i].a+2){
        int side = pos==w[i].a?0: (pos==w[i].a+2?1:2);
        w[i].entered = 1+ side*6+st; }
    tape[pos]=wv;
    if(wv!=r){
      int k=0;
      for(int i=0;i<nw;i++){ if(w[i].a<pos-2||w[i].a>pos){w[k++]=w[i];} else {
          cnt[w[i].ctype][w[i].entered][st]++; long long L=t-w[i].born; if(L>maxd)maxd=L; } }
      nw=k;
      if(wv) for(long a=pos-2;a<=pos;a++) if(tape[a]&&tape[a+1]&&tape[a+2]) {
         if(nw<256){ w[nw].a=a; w[nw].born=t; w[nw].ctype=(st*2+r)*3+(int)(a-pos+2); w[nw].entered=0; nw++; } }
    }
    pos+=mv[st][r]; st=s2; t++;
    // after move, mark windows the head is now sitting on? entries are counted when the head reads them (next iteration)
    if(pos<lo) lo=pos; if(pos>hi)hi=pos;
  }
  const char*S="ABCDEF";
  printf("END t=%lld maxlife %lld open %d\n",t,maxd,nw);
  for(int c=0;c<64;c++)for(int e=0;e<32;e++)for(int d=0;d<8;d++) if(cnt[c][e][d]){
    int cs=c/3, off=c%3-2; const char* side[]={"0","2","1"};
    printf("create %c%d off%+d | first read at window cell %s by %c | destroyed by %c : %lld\n", S[cs/2], cs%2, off,
      e==0?"none":side[(e-1)/6], e==0?'-':S[(e-1)%6], S[d], cnt[c][e][d]); }
}
