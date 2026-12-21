#include <stdio.h>
#include <stdlib.h>
#include <string.h>
// table: A0 1RB A1 0RE B0 1LC B1 0RA C0 1LA C1 1LD D0 1LC D1 1LF E0 0LC E1 0LB F0 1LE F1 halt
int W[6][2]={{1,0},{1,0},{1,1},{1,1},{0,0},{1,-1}};
int Dm[6][2]={{1,1},{-1,1},{-1,-1},{-1,-1},{-1,-1},{-1,0}};
int S[6][2]={{1,4},{2,0},{0,3},{2,5},{2,1},{4,-1}};
#define WALL 64
#define N 4096
unsigned char tape[N];
int main(int argc,char**argv){
  int K=atoi(argv[1]), L=atoi(argv[2]);
  long long cnt=0, worst=0; int worstLeft=0, worstRight=0; long long outc[8]={0};
  int tl[64]; for(int i=0;i<L;i++) tl[i]=0;
  long long total=1; for(int i=0;i<L;i++) total*=K;
  for(long long code=0; code<total; code++){
    long long c=code; for(int i=0;i<L;i++){tl[i]=c%K; c/=K;}
    if(L>0 && tl[L-1]==0) continue;
    memset(tape,0,N);
    int p=0; for(int i=0;i<WALL;i++){tape[p++]= (i%2);} // (01)^32 far->near
    int start=p; tape[p++]=1; tape[p++]=1;
    for(int i=0;i<L;i++){tape[p++]=0; for(int j=0;j<tl[i];j++) tape[p++]=1;}
    int end=p;
    int pos=start, st=1; long long n=0; int minp=pos,maxp=pos; int out=0;
    while(1){
      int a=tape[pos];
      if(st==5&&a==1){out=1;break;}
      tape[pos]=W[st][a]; int np=pos+Dm[st][a]; st=S[st][a]; pos=np; n++;
      if(pos<minp)minp=pos; if(pos>maxp)maxp=pos;
      if(pos<start-2*4-2 ){ out=2; break;} // more than 4 pairs + 1 cell
      if(pos<start && st==2 && 0){}
      if(pos>=N-2){out=3;break;}
      if(n>100000000){out=4;break;}
      // detect exit: head left of start-8 not; detect standard exit: state C at cell start-8-1 i.e. leaving window
      if(pos==start-2*4-1){ out= (st==2)?5:6; break;}
    }
    outc[out]++;
    if(out==5||out==1){ if(n>worst){worst=n; fprintf(stderr,"worst %lld:",n); for(int i=0;i<L;i++)fprintf(stderr," %d",tl[i]); fprintf(stderr,"\n");}
      if(maxp-end>worstRight)worstRight=maxp-end; }
    else { fprintf(stderr,"BAD out=%d:",out); for(int i=0;i<L;i++)fprintf(stderr," %d",tl[i]); fprintf(stderr,"\n");}
    cnt++;
  }
  printf("K=%d L=%d cnt=%lld halt=%lld exC=%lld bad(deep=%lld right=%lld fuel=%lld exOther=%lld) worst=%lld right=%d\n",K,L,cnt,outc[1],outc[5],outc[2],outc[3],outc[4],outc[6],worst,worstRight);
}
