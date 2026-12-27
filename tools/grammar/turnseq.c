// turnseq MACHINE MAXSTEPS MAXTURNS OUT.bin
// Writes one int64 token per head turn (a step whose move direction differs from the previous step's).
// Token fields: dir of the new run (1 = now moving right, i.e. a turn at a left turning point), state entered,
// kind (1 = the turning cell is a new extreme of the visited tape, 0 = interior), and delta:
//   kind 1: how far the extreme moved since the last turn at that extreme side;
//   kind 0: turning cell minus the turning cell of the previous turn of the same direction.
// key = ((delta + 2^40) << 5) | kind << 4 | dir << 3 | state
// Prints: steps turns halted lo hi
#include <stdio.h>
#include <stdlib.h>
#define N (1L<<27)
static unsigned char tape[N];
int main(int argc,char**argv){
  char*m=argv[1]; long long maxs=atoll(argv[2]), maxt=atoll(argv[3]); FILE*f=fopen(argv[4],"wb");
  int wr[6][2],mv[6][2],nx[6][2];
  for(int s=0;s<6;s++)for(int r=0;r<2;r++){char*c=m+s*7+r*3;
    if(c[0]=='-'){nx[s][r]=-1;wr[s][r]=1;mv[s][r]=1;}else{wr[s][r]=c[0]-'0';mv[s][r]=c[1]=='R'?1:-1;nx[s][r]=c[2]-'A';}}
  long pos=N/2,lo=pos,hi=pos; int st=0,pd=1,halt=0; long long step=0,turns=0;
  long lastT[2]={pos,pos}, lastE[2]={pos,pos};
  static long long buf[1<<16]; int nb=0;
  while(step<maxs && turns<maxt){
    int r=tape[pos]; int n=nx[st][r]; if(n<0){halt=1;break;}
    int d=mv[st][r]; tape[pos]=wr[st][r];
    if(d!=pd){ // turn at cell pos
      int dir=d>0; // dir=1: turning point on the left
      int ext = dir ? (pos<=lo) : (pos>=hi);
      long delta; if(ext){delta=pos-lastE[dir]; lastE[dir]=pos;} else delta=pos-lastT[dir];
      lastT[dir]=pos;
      buf[nb++]=((delta+(1LL<<40))<<5)|(ext<<4)|(dir<<3)|n; if(nb==(1<<16)){fwrite(buf,8,nb,f);nb=0;}
      turns++; pd=d;
    }
    pos+=d; st=n; step++;
    if(pos<lo)lo=pos; if(pos>hi)hi=pos;
    if(pos<8||pos>N-8){fprintf(stderr,"tape overflow\n");break;}
  }
  fwrite(buf,8,nb,f); fclose(f);
  printf("%lld %lld %d %ld %ld\n",step,turns,halt,lo-N/2,hi-N/2);
}
