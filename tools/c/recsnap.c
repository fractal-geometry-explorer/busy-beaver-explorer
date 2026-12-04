/* recsnap M STEPS EV0 EV1: print the tape (RLE) at alternation events EV0..EV1 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define W (1LL<<27)
int main(int argc,char**argv){
  const char*M=argv[1]; long long T=atoll(argv[2]); int e0=atoi(argv[3]),e1=atoi(argv[4]);
  unsigned char*tape=calloc(W,1);
  int ns=(strlen(M)+1)/7, wr[8][2],dr[8][2],nx[8][2];
  for(int s=0;s<ns;s++)for(int y=0;y<2;y++){const char*t=M+7*s+3*y;
    if(t[2]=='-'||t[2]<'A'||t[2]>='A'+ns){nx[s][y]=-1;wr[s][y]=0;dr[s][y]=0;}
    else{wr[s][y]=t[0]-'0';dr[s][y]=t[1]=='R'?1:-1;nx[s][y]=t[2]-'A';}}
  long long h=W/2,lo=h,hi=h; int st=0,last=-1,nev=0;
  for(long long i=0;i<T;i++){int y=tape[h]; int n=nx[st][y]; if(n<0){printf("halt\n");break;}
    tape[h]=wr[st][y]; h+=dr[st][y]; st=n; int ev=0;
    if(h<lo){lo=h; if(last!=0){last=0;ev=1;}} else if(h>hi){hi=h; if(last!=1){last=1;ev=1;}}
    if(ev){ nev++; if(nev>=e0&&nev<=e1){ printf("%d %c side%d step%lld: ",nev,'A'+st,last,i+1);
        long long p=lo; while(p<=hi){ int c=tape[p]; long long q=p; while(q<=hi&&tape[q]==c&&q!=h)q++; if(p==h){printf("[%c%d] ",'A'+st,c);p++;continue;} printf("%d^%lld ",c,q-p); p=q;} printf("\n"); }
      if(nev>e1)break; }
  }
}
