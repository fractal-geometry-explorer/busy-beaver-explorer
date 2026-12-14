// turns MACHINE STEPS SIDE(R|L|B): each time the head extends the tape on SIDE (alternating with the other side),
// print: side step state head-offset left-end-cell tape(lo..hi)
#include <stdio.h>
#include <stdlib.h>
#define N (1<<25)
static unsigned char tape[N];
int main(int argc,char**argv){
  char*m=argv[1]; long long maxs=atoll(argv[2]); char side=argv[3][0];
  int wr[6][2],mv[6][2],nx[6][2];
  for(int s=0;s<6;s++)for(int r=0;r<2;r++){char*c=m+s*7+r*3;
    if(c[0]=='-'){nx[s][r]=-1;wr[s][r]=1;mv[s][r]=1;}else{wr[s][r]=c[0]-'0';mv[s][r]=c[1]=='R'?1:-1;nx[s][r]=c[2]-'A';}}
  long pos=N/2,lo=pos,hi=pos; int st=0; long long step=0; int last=0; // last extreme side: 1=R,-1=L
  while(step<maxs){int r=tape[pos];int n=nx[st][r];if(n<0){printf("HALT %lld\n",step);return 0;}
    tape[pos]=wr[st][r];pos+=mv[st][r];st=n;step++;
    int ev=0;
    if(pos<lo){lo=pos; if(last!=-1){last=-1; ev=-1;}}
    if(pos>hi){hi=pos; if(last!=1){last=1; ev=1;}}
    if(ev && (side=='B' || (side=='R'&&ev==1) || (side=='L'&&ev==-1))){
      printf("%c %lld %c %ld %ld ",ev>0?82:76,step,65+st,pos-lo,lo-N/2);
      for(long i=lo;i<=hi;i++)putchar('0'+tape[i]);putchar('\n');}
  }
}
