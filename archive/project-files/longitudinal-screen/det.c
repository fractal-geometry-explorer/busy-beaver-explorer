#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define T (1<<22)
static unsigned char tape[T];
static signed char lst[T], rst[T];
static int lcnt[T], rcnt[T]; static unsigned lmask[T],rmask[T];
int main(int argc,char**argv){
  long N=atol(argv[1]); char*tm=argv[2];
    int ns[6][2],nw[6][2],nd[6][2];
    for(int s=0;s<6;s++)for(int b=0;b<2;b++){char*p=tm+s*7+b*3;
      if(p[2]=='-'){ns[s][b]=-1;nw[s][b]=1;nd[s][b]=1;}else{nw[s][b]=p[0]-'0';nd[s][b]=p[1]=='R'?1:-1;ns[s][b]=p[2]-'A';}}
    long pos=T/2,mn=pos,mx=pos;int s=0;long t;
    for(t=0;t<N;t++){int b=tape[pos];int q=ns[s][b];if(q<0)break;
      tape[pos]=nw[s][b];
      if(nd[s][b]>0){ rcnt[pos]++; rmask[pos]|=1<<q; pos++;}
      else { lcnt[pos-1]++; lmask[pos-1]|=1<<q; pos--;}
      s=q; if(pos<mn)mn=pos; if(pos>mx)mx=pos;}
    printf("mn=%ld mx=%ld (rel to start) pos=%ld\n",mn-T/2,mx-T/2,pos-T/2);
    // print run-length summary of (lmask,rmask) by boundary
    long x=mn; 
    while(x<mx){long y=x; while(y<mx && lmask[y]==lmask[x]&&rmask[y]==rmask[x]) y++;
      char a[8],b2[8];int k=0;for(int i=0;i<6;i++)if(lmask[x]>>i&1)a[k++]='A'+i;a[k]=0;k=0;for(int i=0;i<6;i++)if(rmask[x]>>i&1)b2[k++]='A'+i;b2[k]=0;
      printf("[%ld..%ld) n=%ld L{%s} R{%s} lcnt0=%d\n",x-T/2,y-T/2,y-x,a,b2,lcnt[x]); x=y;}
}
