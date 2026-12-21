// g4: apply the top map G(X) = 0 V(X) four times to X read from argv/stdin; print result. 3b table.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int W[6][2]={{1,1},{1,0},{0,0},{1,1},{1,-1},{1,0}}, M[6][2]={{1,1},{1,1},{1,-1},{-1,1},{-1,0},{1,1}}, S[6][2]={{1,5},{2,5},{3,2},{4,0},{2,-1},{1,4}};
#define N (1<<24)
static unsigned char t[N];
int main(int argc,char**argv){
  int reps=atoi(argv[1]); static char buf[N]; if(!fgets(buf,N,stdin)) return 1; int L=strlen(buf); while(L&&(buf[L-1]=='\n'||buf[L-1]=='\r')) L--;
  long q=100; memset(t,0,N); t[q-3]=t[q-2]=t[q-1]=1; for(int i=0;i<L;i++) t[q+i]=buf[i]-'0';
  for(int r=0;r<reps;r++){
    long p=q; int st=1; long n=0;
    while(p!=q-1){ int c=t[p]; if(S[st][c]<0){ printf("HALT\n"); return 2;} t[p]=W[st][c]; int ns=S[st][c]; p+=M[st][c]; st=ns; n++; if(p>=N-2){printf("OVER\n");return 3;} }
    if(st!=2){ printf("EXIT %d\n",st); return 4; }
    // V(X) is t[q..]; G = 0 V: new q = q-1 with t[q-1]=0 ; left 111 at q-4..q-2
    t[q-1]=0; t[q-2]=t[q-3]=t[q-4]=1; q--; 
    if(q<10){ printf("LEFT\n"); return 5; }
  }
  long hi=N-1; while(hi>q && !t[hi]) hi--;
  for(long i=q;i<=hi;i++) putchar('0'+t[i]); putchar('\n'); return 0;
}
