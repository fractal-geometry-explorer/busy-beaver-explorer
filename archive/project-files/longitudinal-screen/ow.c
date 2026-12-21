#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define T (1<<22)
static unsigned char tape[T];
static signed char lst[T], rst[T]; // -1 none, -2 mixed, else state
static int lcnt[T], rcnt[T];
int main(int argc,char**argv){
  long N=atol(argv[1]); char id[64],tm[64];
  while(scanf("%63s %63s",id,tm)==2){
    int ns[6][2],nw[6][2],nd[6][2];
    for(int s=0;s<6;s++)for(int b=0;b<2;b++){char*p=tm+s*7+b*3;
      if(p[2]=='-'){ns[s][b]=-1;nw[s][b]=1;nd[s][b]=1;}else{nw[s][b]=p[0]-'0';nd[s][b]=p[1]=='R'?1:-1;ns[s][b]=p[2]-'A';}}
    memset(tape,0,T);memset(lst,-1,T);memset(rst,-1,T);memset(lcnt,0,sizeof lcnt);memset(rcnt,0,sizeof rcnt);
    long pos=T/2,mn=pos,mx=pos;int s=0;long t;int halted=0;
    for(t=0;t<N;t++){int b=tape[pos];int q=ns[s][b];if(q<0){halted=1;break;}
      tape[pos]=nw[s][b];
      if(nd[s][b]>0){ // crossing boundary pos|pos+1 rightward
        long x=pos; rcnt[x]++; if(rst[x]==-1)rst[x]=q; else if(rst[x]!=q)rst[x]=-2; pos++;}
      else {long x=pos-1; lcnt[x]++; if(lst[x]==-1)lst[x]=q; else if(lst[x]!=q)lst[x]=-2; pos--;}
      s=q; if(pos<mn)mn=pos; if(pos>mx)mx=pos; if(pos<2||pos>T-3)break;}
    // boundaries with >=4 crossings
    int Lb=0,Lc=0,Rb=0,Rc=0;
    for(long x=mn;x<mx;x++){ if(lcnt[x]>=4){Lb++; if(lst[x]>=0)Lc++;} if(rcnt[x]>=4){Rb++; if(rst[x]>=0)Rc++;}}
    printf("%s %s halted=%d t=%ld width=%ld Lconst=%d/%d Rconst=%d/%d\n",id,tm,halted,t,mx-mn,Lc,Lb,Rc,Rb);
    fflush(stdout);
  }
}
