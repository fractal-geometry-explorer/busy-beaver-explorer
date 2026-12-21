// lines "W N": run from W A> 0 b^N 1 to the first later config of the same form (wall ending in 1); print "W N -> W' N'" or HALT/LIMIT
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define T (1<<20)
static unsigned char tape[T];
static const int W_[6][2]={{1,1},{1,1},{1,1},{0,0},{0,-1},{1,0}};
static const int D_[6][2]={{1,-1},{-1,1},{1,-1},{1,1},{1,0},{1,-1}};
static const int Q_[6][2]={{1,5},{2,3},{0,0},{0,4},{2,-1},{5,2}};
int main(int argc,char**argv){
  long limit=atol(argv[1]); static char w[1<<16]; long N;
  while(scanf("%s %ld",w,&N)==2){
    memset(tape,0,T); int L=strlen(w); int pos=T/2;
    for(int i=0;i<L;i++) tape[pos-L+i]=w[i]-'0';
    for(long i=0;i<N;i++){tape[pos+1+3*i]=1;tape[pos+2+3*i]=1;}
    tape[pos+1+3*N]=1;
    int lo=pos-L, hi=pos+1+3*N; int q=0; long t=0; int res=0;
    while(t<limit){
      int s=tape[pos];
      if(q==0&&s==0&&t>0&&tape[pos-1]==1){ while(hi>pos&&!tape[hi])hi--;
        int ok=tape[hi]==1 && (hi-pos-1)%3==0;
        for(int i=pos+1;ok&&i<hi;i+=3) if(!(tape[i]&&tape[i+1]&&!tape[i+2])) ok=0;
        if(ok){ int a=lo; while(a<pos&&!tape[a])a++; printf("%s %ld -> ",w,N); for(int i=a;i<pos;i++)putchar('0'+tape[i]); printf(" %d %ld\n",(hi-pos-1)/3,t); res=2; break; } }
      if(Q_[q][s]<0){res=1;break;}
      tape[pos]=W_[q][s]; pos+=D_[q][s]; q=Q_[q][s]; t++;
      if(pos<lo)lo=pos; if(pos>hi)hi=pos;
      if(pos<8||pos>T-8){res=3;break;}
    }
    if(res!=2) printf("%s %ld -> %s %ld\n",w,N,res==1?"HALT":res==3?"OOB":"LIMIT",t);
  }
}
