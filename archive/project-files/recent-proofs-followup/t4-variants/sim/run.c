#include <stdio.h>
#include <stdlib.h>
int main(int argc,char**argv){
  char*m=argv[1]; int st=argv[2][0]-'A'; long N=atol(argv[3]);
  long W=1L<<28; unsigned char*t=calloc(W,1); long p=W/2;
  int nb[12],dir[12],ns[12],h[12];
  for(int q=0;q<6;q++)for(int b=0;b<2;b++){char*x=m+q*7+b*3; int k=2*q+b; h[k]=x[0]=='-'; if(!h[k]){nb[k]=x[0]-'0';dir[k]=x[1]=='R'?1:-1;ns[k]=x[2]-'A';}}
  long i; long lo=p,hi=p;
  for(i=0;i<N;i++){int k=2*st+t[p]; if(h[k]){printf("HALT at %ld state %c\n",i,'A'+st);break;} t[p]=nb[k]; p+=dir[k]; st=ns[k]; if(p<lo)lo=p; if(p>hi)hi=p; if(p<1||p>=W-1){printf("out\n");break;}
   if((i&((1L<<33)-1))==0){printf("%ld width %ld\n",i,hi-lo);fflush(stdout);}}
  printf("steps %ld width %ld\n",i,hi-lo);
}
