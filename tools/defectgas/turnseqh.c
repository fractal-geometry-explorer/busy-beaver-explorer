// turnseqh MACHINE MAXSTEPS MAXTURNS OUT.bin TH [T0]
// Like tools/grammar/turnseq.c (same token format), but a reversal only counts once the head has gone back TH cells
// from the extreme of the current pass, so wiggles shorter than TH are not turns.  With T0, tokens start at step T0.
#include <stdio.h>
#include <stdlib.h>
#define N (1L<<28)
static unsigned char tape[N];
int main(int argc,char**argv){ char*m=argv[1]; long long maxs=atoll(argv[2]), maxt=atoll(argv[3]); FILE*f=fopen(argv[4],"wb"); int TH=atoi(argv[5]); long long T0=argc>6?atoll(argv[6]):0;
  int wr[6][2],mv[6][2],nx[6][2];
  for(int s=0;s<6;s++)for(int r=0;r<2;r++){char*c=m+s*7+r*3; if(c[0]=='-'){nx[s][r]=-1;wr[s][r]=1;mv[s][r]=1;}else{wr[s][r]=c[0]-'0';mv[s][r]=c[1]=='R'?1:-1;nx[s][r]=c[2]-'A';}}
  long pos=N/2,lo=pos,hi=pos; int st=0,halt=0; long long step=0,turns=0; long lastT[2]={pos,pos}, lastE[2]={pos,pos};
  int dir=1; long ext=pos; int es=0; int enew=0; static long long buf[1<<16]; int nb=0;
  while(step<maxs && turns<maxt){ int r=tape[pos]; int n=nx[st][r]; if(n<0){halt=1;break;} int d=mv[st][r]; tape[pos]=wr[st][r]; st=n; pos+=d; step++;
    int nw=0; if(pos<lo){lo=pos;nw=1;} if(pos>hi){hi=pos;nw=1;}
    int rev=0;
    if(dir>0){ if(pos>ext){ext=pos;es=st;enew=nw;} else if(pos<=ext-TH) rev=1; }
    else { if(pos<ext){ext=pos;es=st;enew=nw;} else if(pos>=ext+TH) rev=1; }
    if(rev){ int nd=dir>0?0:1; // token dir: 1 = now moving right (turn at a left turning point)
      long delta = enew? ext-lastE[nd] : ext-lastT[nd]; if(enew) lastE[nd]=ext; lastT[nd]=ext;
      if(step>=T0){ buf[nb++]=((long long)(delta+(1LL<<40))<<5)|(enew<<4)|(nd<<3)|es; if(nb==1<<16){fwrite(buf,8,nb,f);nb=0;} turns++; }
      dir=-dir; ext=pos; es=st; enew=nw; } }
  fwrite(buf,8,nb,f); fclose(f); printf("%lld %lld %d %ld %ld\n",step,turns,halt,lo-N/2,hi-N/2); }
