// k A-carries on X (end region) behind Z words 1110 (all digits 2): each carry is an A-send from the first digit.
// Row: (1001)^m 1 blank behind X; m given as a large reserve; prints X' and the change of m.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int W[6][2]={{1,1},{1,0},{1,1},{1,0},{1,0},{0,0}}, M[6][2]={{1,1},{-1,-1},{1,-1},{1,-1},{1,1},{0,1}}, N[6][2]={{1,5},{2,1},{4,3},{4,1},{0,4},{-1,2}};
int main(){
  static char buf[1<<20]; long long k; int Z; long long dm=0;
  if(scanf("%d %lld %s",&Z,&k,buf)!=3) return 1;
  int L=strlen(buf); int cap=1<<22; unsigned char *t=malloc(cap); int n=L;
  for(int i=0;i<L;i++) t[i]=buf[i]-'0';
  for(long long c=0;c<k;c++){
    // the digits: Z words 1110 in front, crossed in state A (2 -> 0 carry); simulate them too
    int off=4*Z; // tape = digits + X
    static unsigned char *T=0; static int Tcap=0;
    int tot=off+n; if(!T||Tcap<tot+64){Tcap=2*(tot+64); T=realloc(T,Tcap);} 
    for(int i=0;i<Z;i++){T[4*i]=1;T[4*i+1]=1;T[4*i+2]=1;T[4*i+3]=0;}
    memcpy(T+off,t,n);
    int h=0, st=0; long long s=0; int len=tot;
    while(h>=0){
      if(h==len){
        if(st==5){ dm++; st=2; h=len-1; continue; }
        if(len+4>Tcap){Tcap*=2; T=realloc(T,Tcap);} T[len]=1;T[len+1]=0;T[len+2]=0;T[len+3]=1; len+=4; dm--;
      }
      int b=T[h]; int nx=N[st][b]; if(nx<0){printf("HALT\n");return 0;}
      T[h]=W[st][b]; h+=M[st][b]; st=nx; s++;
      if(s>100000000LL){printf("LONG\n");return 0;}
    }
    if(st!=1&&st!=3){printf("STATE %d\n",st);return 0;}
    for(int i=0;i<4*Z;i++){ int e[4]={0,1,1,0}; if(T[i]!=e[i%4]){printf("DIGITS\n");return 0;} }
    n=len-off; if(n>cap){cap=2*n; t=realloc(t,cap);} memcpy(t,T+off,n);
  }
  // strip trailing row words
  while(n>=4 && t[n-4]==1&&t[n-3]==0&&t[n-2]==0&&t[n-1]==1){ n-=4; dm++; }
  for(int i=0;i<n;i++) putchar('0'+t[i]); printf(" %lld\n",dm);
  return 0;
}
