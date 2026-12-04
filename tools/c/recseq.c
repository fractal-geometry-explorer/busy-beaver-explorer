/* recseq: for each machine on stdin, run from blank and print the record-alternation sequence:
   every time the head sets a new record on the side opposite to the previous record, print side,lo,hi,state.
   usage: recseq STEPS MAXEV < machines */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define W (1LL<<27)
static unsigned char *tape;
int main(int argc,char**argv){
  long long T=atoll(argv[1]); int MAXEV=atoi(argv[2]);
  tape=malloc(W); char M[128];
  while(scanf("%127s",M)==1){
    int ns=(strlen(M)+1)/7, wr[8][2],dr[8][2],nx[8][2];
    for(int s=0;s<ns;s++)for(int y=0;y<2;y++){const char*t=M+7*s+3*y;
      if(t[2]=='-'||t[2]<'A'||t[2]>='A'+ns){nx[s][y]=-1;wr[s][y]=0;dr[s][y]=0;}
      else{wr[s][y]=t[0]-'0';dr[s][y]=t[1]=='R'?1:-1;nx[s][y]=t[2]-'A';}}
    memset(tape,0,W); long long h=W/2,lo=h,hi=h; int st=0,last=-1,nev=0; long long i; int halted=0,oob=0;
    printf("%s",M);
    for(i=0;i<T;i++){int y=tape[h]; int n=nx[st][y]; if(n<0){halted=1;break;}
      tape[h]=wr[st][y]; h+=dr[st][y]; st=n;
      if(h<lo){lo=h; if(last!=0){last=0; printf(" 0:%lld:%lld:%c",W/2-lo,hi-W/2,'A'+st); if(++nev>=MAXEV)break;} if(lo<=1){oob=1;break;}}
      else if(h>hi){hi=h; if(last!=1){last=1; printf(" 1:%lld:%lld:%c",W/2-lo,hi-W/2,'A'+st); if(++nev>=MAXEV)break;} if(hi>=W-2){oob=1;break;}}
    }
    printf(" | steps=%lld halted=%d oob=%d nev=%d\n",i,halted,oob,nev); fflush(stdout);
  }
}
