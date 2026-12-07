// Reset X T = 0^inf 1 B> 1 0 (10)^X T with the tail T read from a file of 0/1 cells (T0own or T0twin of
// lean/ResetMap.lean): for X = lo, lo+step, ..., hi, run the real machine up to cap steps and print the X that halt.
// usage: gcc -O2 -o xscan c/xscan.c && ./xscan tail.txt lo hi step cap
// The tails: python3 -c "import sys; sys.path.insert(0, 'py'); import tailhash as th; print(''.join(map(str, th.lean_list('L0own'))))" > t0own.txt
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
// The table of 1RB0LF_0LC0RE_0RA1LD_1LB0LD_0RA1RC_1LA---, A..F = 0..5 (q = 6: halt).
int W[6][2]={{1,0},{0,0},{0,1},{1,0},{0,1},{1,-1}}, Dd[6][2]={{1,-1},{-1,1},{1,-1},{-1,-1},{1,1},{-1,0}}, Q[6][2]={{1,5},{2,4},{0,3},{1,3},{0,2},{0,6}};
int main(int argc,char**argv){
  FILE*f=fopen(argv[1],"r"); char buf[100000]; int L=fread(buf,1,sizeof buf,f); fclose(f);
  int lo=atoi(argv[2]),hi=atoi(argv[3]),step=atoi(argv[4]); double capd=atof(argv[5]); long long cap=(long long)capd;
  long long N=1<<26; unsigned char*t=malloc(N);
  for(int X=lo;X<=hi;X+=step){
    memset(t,0,N); long long off=N/2, p=off; t[off-1]=1; long long i=off; t[i++]=1;t[i++]=0;
    for(int k=0;k<X;k++){t[i++]=1;t[i++]=0;} for(int k=0;k<L;k++) if(buf[k]=='0'||buf[k]=='1') t[i++]=buf[k]-'0';
    int q=1; long long n=0; int halted=0;
    while(n<cap){ if(p<=0||p>=N-1){printf("X %d out of tape\n",X);break;}
      int s=t[p]; if(q==5&&s==1){halted=1;break;}
      int w=W[q][s]; t[p]=w; p+=Dd[q][s]; q=Q[q][s]; n++; }
    if(halted) printf("X %d HALT after %lld steps\n",X,n);
    fflush(stdout);
  }
  printf("done\n"); return 0;}
