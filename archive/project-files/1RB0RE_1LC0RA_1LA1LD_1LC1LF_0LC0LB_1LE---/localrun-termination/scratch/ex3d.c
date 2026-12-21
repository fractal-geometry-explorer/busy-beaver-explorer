#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int W[6][2]={{1,0},{1,0},{1,1},{1,1},{0,0},{1,-1}};
int Dm[6][2]={{1,1},{-1,1},{-1,-1},{-1,-1},{-1,-1},{-1,0}};
int S[6][2]={{1,4},{2,0},{0,3},{2,5},{2,1},{4,-1}};
#define N 512
unsigned char tape[N]; int cr[N];
int main(int argc,char**argv){
  int K=atoi(argv[1]), L=atoi(argv[2]);
  int tl[64]; long long total=1; for(int i=0;i<L;i++) total*=K;
  int worstc=0;
  for(long long code=0; code<total; code++){
    long long c=code; for(int i=0;i<L;i++){tl[i]=c%K; c/=K;} if(argc>3){for(int i=0;i<L;i++)tl[i]=argv[3][i]-48; code=total;}
    if(L>0 && tl[L-1]==0) continue;
    memset(tape,0,N); memset(cr,0,sizeof cr);
    int p=0; for(int i=0;i<8;i++){tape[p++]= (i%2);}
    int start=p; tape[p++]=1; tape[p++]=1;
    for(int i=0;i<L;i++){tape[p++]=0; for(int j=0;j<tl[i];j++) tape[p++]=1;}
    int pos=start, st=1, front=1<<30; int lo=pos,hi=pos; int mx=pos;
    while(1){
      int a=tape[pos];
      if(st==5&&a==1) break;
      tape[pos]=W[st][a]; int np=pos+Dm[st][a]; st=S[st][a];
      int b= np<pos?np:pos; cr[b]++; if(b<lo)lo=b; if(b>hi)hi=b;
      pos=np; if(pos>mx)mx=pos; if(front==(1<<30) && mx-pos>=4){front=pos; for(int i=0;i<N;i++)cr[i]=0; lo=hi=pos;}
      if(pos<front){ if(argc>3){int m=0;for(int i=lo;i<=hi;i++)if(cr[i]>m)m=cr[i]; printf("front %d->%d max %d lo %d hi %d\n",front,pos,m,lo,hi);} front=pos; for(int i=lo;i<=hi;i++){ if(cr[i]>worstc){worstc=cr[i]; fprintf(stderr,"worst %d:",worstc); for(int q=0;q<L;q++)fprintf(stderr," %d",tl[q]); fprintf(stderr,"\n");} cr[i]=0;} lo=hi=pos; }
      if(pos<1) break;
      if(pos>N-3){printf("RIGHT\n");break;}
    }
  }
  printf("K=%d L=%d worst crossings %d\n",K,L,worstc);
}
