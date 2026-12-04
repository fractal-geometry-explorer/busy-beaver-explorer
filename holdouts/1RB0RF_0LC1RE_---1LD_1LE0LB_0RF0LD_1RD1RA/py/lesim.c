// Run a 2-symbol TM from head at position pos (state q) on tape until the next "left-end visit":
// state == lq and pos < minone (leftmost 1). Returns steps, or -1 halt, -2 overflow, -3 maxsteps.
#include <string.h>
long long run_le(const char *M, unsigned char *tape, long long N, long long *ppos, int *pq, int lq, long long maxst,
                 long long *pmin, long long *pmax, long long *pst){
  int W[12],D[12],Q[12];
  for(int i=0;i<6;i++)for(int b=0;b<2;b++){const char*s=M+7*i+3*b;int k=2*i+b;
    if(s[0]=='-'){Q[k]=-1;W[k]=0;D[k]=0;} else {W[k]=s[0]-'0';D[k]=s[1]=='R'?1:-1;Q[k]=s[2]-'A';}}
  long long pos=*ppos,mn=*pmin,mx=*pmax; int q=*pq; long long st=0;
  while(st<maxst){
    int k=2*q+tape[pos];
    if(Q[k]<0){*ppos=pos;*pq=q;*pmin=mn;*pmax=mx;*pst=st;return -1;}
    tape[pos]=W[k]; if(W[k]){if(pos<mn)mn=pos;if(pos>mx)mx=pos;}
    pos+=D[k]; q=Q[k]; st++;
    if(pos<=0||pos>=N-1){*ppos=pos;*pq=q;*pst=st;return -2;}
    if(q==lq && pos<mn){*ppos=pos;*pq=q;*pmin=mn;*pmax=mx;*pst=st;return 0;}
  }
  *ppos=pos;*pq=q;*pmin=mn;*pmax=mx;*pst=st;return -3;
}
