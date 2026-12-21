#include <stdio.h>
#include <stdlib.h>
int W_[6][2]={{1,1},{1,0},{1,1},{1,0},{1,0},{-1,0}}; int M_[6][2]={{1,1},{-1,-1},{1,-1},{1,-1},{1,1},{0,1}}; int N_[6][2]={{1,5},{2,1},{4,3},{4,1},{0,4},{-1,2}};
// l, r stacks: top = nearest
int main(int argc,char**argv){ long N=atol(argv[1]); int SZ=1<<24; unsigned char*l=malloc(SZ),*r=malloc(SZ); long nl=0,nr=0; int st=0;
 for(long s=0;s<N;s++){ int b= nr? r[nr-1]:0; int nx=N_[st][b]; if(nx<0){printf("halt\n");return 1;} int w=W_[st][b];
  if(M_[st][b]==1){ l[nl++]=w; if(nr) nr--; } else { int lh = nl? l[nl-1]:0; if(nl) nl--; if(nr) nr--; r[nr++]=w; r[nr++]=lh; }
  st=nx; }
 printf("%d %ld %ld\n",st,nl,nr); FILE*f=fopen("L.txt","w"); for(long i=nl-1;i>=0;i--) fputc('0'+l[i],f); fclose(f); f=fopen("R.txt","w"); for(long i=nr-1;i>=0;i--) fputc('0'+r[i],f); fclose(f); }
