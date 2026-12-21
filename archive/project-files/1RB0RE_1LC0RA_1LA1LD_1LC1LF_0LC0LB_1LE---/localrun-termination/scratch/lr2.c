#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int W[6][2]={{1,0},{1,0},{1,1},{1,1},{0,0},{1,-1}};
int Dm[6][2]={{1,1},{-1,1},{-1,-1},{-1,-1},{-1,-1},{-1,0}};
int S[6][2]={{1,4},{2,0},{0,3},{2,5},{2,1},{4,-1}};
#define N 20000
unsigned char tape[N];
// prints: outcome steps maxreach-last ext nExtEvents
int main(){
  int L; static int tl[5000];
  while(scanf("%d",&L)==1){
    for(int i=0;i<L;i++) if(scanf("%d",&tl[i])!=1) return 1;
    memset(tape,0,N);
    int p=0; for(int i=0;i<8;i++) tape[p++]=i%2;
    int start=p; tape[p++]=1; tape[p++]=1;
    for(int i=0;i<L;i++){tape[p++]=0; for(int j=0;j<tl[i];j++) tape[p++]=1;}
    int last=p-1; while(last>0&&tape[last]==0) last--;
    int cur=last; int nev=0;
    int pos=start, st=1, mx=pos; long long n=0; int out=0;
    while(1){
      int a=tape[pos];
      if(st==5&&a==1){out=1;break;}
      int w=W[st][a];
      tape[pos]=w; if(w==1 && pos>cur){cur=pos; nev++;}
      pos+=Dm[st][a]; st=S[st][a]; n++;
      if(pos>mx)mx=pos;
      if(pos<0){out=(st==2)?2:3;break;}
      if(pos>=N-1){out=4;break;}
    }
    int last2=N-1; while(last2>0&&tape[last2]==0) last2--;
    printf("%d %lld %d %d %d\n",out,n,mx-last,last2-last,nev);
    fflush(stdout);
  }
}
