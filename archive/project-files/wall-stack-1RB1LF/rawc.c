// lines: LEFT STATE RIGHT   (RIGHT includes head cell first; "-" for empty) -> prints HALT lines only (with input), and a summary
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define T (1<<20)
static unsigned char tape[T];
static const int W_[6][2]={{1,1},{1,1},{1,1},{0,0},{0,-1},{1,0}};
static const int D_[6][2]={{1,-1},{-1,1},{1,-1},{1,1},{1,0},{1,-1}};
static const int Q_[6][2]={{1,5},{2,3},{0,0},{0,4},{2,-1},{5,2}};
int main(int argc,char**argv){
  long limit=atol(argv[1]); static char l[1<<16],r[1<<16],qs[8]; long n=0,h=0,oob=0;
  while(scanf("%s %s %s",l,qs,r)==3){
    memset(tape,0,T); int pos=T/2; int L=strcmp(l,"-")?strlen(l):0, R=strcmp(r,"-")?strlen(r):0;
    for(int i=0;i<L;i++) tape[pos-L+i]=l[i]-'0';
    for(int i=0;i<R;i++) tape[pos+i]=r[i]-'0';
    int q=qs[0]-'A'; long t=0; int res=0;
    while(t<limit){ int s=tape[pos]; if(Q_[q][s]<0){res=1;break;} tape[pos]=W_[q][s]; pos+=D_[q][s]; q=Q_[q][s]; t++; if(pos<4||pos>T-4){res=2;break;} }
    n++; if(res==1){ h++; printf("HALT %ld %s %s %s\n",t,l,qs,r);} if(res==2) oob++;
  }
  printf("runs %ld halts %ld oob %ld\n",n,h,oob);
}
