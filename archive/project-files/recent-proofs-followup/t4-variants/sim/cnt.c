#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int main(int argc,char**argv){
  char*m=argv[1]; int st=argv[2][0]-'A'; long N=atol(argv[3]);
  int W=1<<24; unsigned char*t=calloc(W,1); long p=W/2;
  int nb[12],dir[12],ns[12],h[12];
  for(int q=0;q<6;q++)for(int b=0;b<2;b++){char*x=m+q*7+b*3; int k=2*q+b; h[k]=x[0]=='-'; if(!h[k]){nb[k]=x[0]-'0';dir[k]=x[1]=='R'?1:-1;ns[k]=x[2]-'A';}}
  long c[12]={0}; long i; long lo=p,hi=p;
  for(i=0;i<N;i++){int k=2*st+t[p]; if(h[k]){printf("HALT at %ld\n",i);break;} c[k]++; t[p]=nb[k]; p+=dir[k]; st=ns[k]; if(p<lo)lo=p; if(p>hi)hi=p; if(p<1||p>=W-1){printf("out\n");break;}}
  for(int k=0;k<12;k++) printf("%c%d:%ld ",'A'+k/2,k%2,c[k]); printf("\nsteps %ld width %ld\n",i,hi-lo);
}
