// max distance between the head and any 111 window on the tape, over a run; prints records
#include <stdio.h>
#include <stdlib.h>
#define N (1<<16)
unsigned char tape[N];
int main(int argc,char**argv){
  const char*m="1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA---"; long long mx=atoll(argv[1]);
  int nw[6][2],mv[6][2],ns[6][2];
  for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*p=m+s*7+r*3; if(p[2]=='-'){ns[s][r]=-1;continue;} nw[s][r]=p[0]-'0'; mv[s][r]=p[1]=='R'?1:-1; ns[s][r]=p[2]-'A';}
  long pos=N/2; int st=0; long long t=0; long w[64]; int nwin=0; long best=0;
  while(t<mx){int r=tape[pos]; int s2=ns[st][r]; if(s2<0){printf("HALT %lld\n",t);return 0;}
    int wv=nw[st][r]; tape[pos]=wv;
    if(wv!=r){ // rebuild windows touching pos: windows starting at pos-2..pos
      int k=0; for(int i=0;i<nwin;i++) if(w[i]<pos-2||w[i]>pos) w[k++]=w[i]; nwin=k;
      for(long a=pos-2;a<=pos;a++) if(tape[a]&&tape[a+1]&&tape[a+2]) { if(nwin<64) w[nwin++]=a; }
    }
    pos+=mv[st][r]; st=s2; t++;
    for(int i=0;i<nwin;i++){ long d=labs(w[i]+1-pos); if(d>best){best=d; printf("t=%lld dist=%ld win=%ld head=%ld st=%c ",t,d,w[i]-N/2,pos-N/2,'A'+st); for(long q=w[i]-10;q<=w[i]+12;q++)putchar('0'+tape[q]); putchar('\n'); fflush(stdout);} }
  }
  printf("END %lld best %ld nwin %d\n",t,best,nwin);
}
