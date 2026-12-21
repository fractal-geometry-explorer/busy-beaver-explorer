#include <stdio.h>
#include <stdlib.h>
int main(int argc,char**argv){
  char*m=argv[1]; int st=argv[2][0]-'A'; long N=atol(argv[3]); int show=atoi(argv[4]);
  long W=1L<<26; unsigned char*t=calloc(W,1); long p=W/2;
  int nb[12],dir[12],ns[12],h[12];
  for(int q=0;q<6;q++)for(int b=0;b<2;b++){char*x=m+q*7+b*3; int k=2*q+b; h[k]=x[0]=='-'; if(!h[k]){nb[k]=x[0]-'0';dir[k]=x[1]=='R'?1:-1;ns[k]=x[2]-'A';}}
  long i,cls[4]={0}; int shown=0;
  for(i=0;i<N;i++){int k=2*st+t[p]; if(h[k]){printf("HALT at %ld\n",i);break;}
   if(k==4){int c=t[p-1]*2+t[p-2]; cls[c]++; if(shown<show){shown++; printf("%ld: ",i); for(long j=p-30;j<=p+10;j++){ if(j==p)putchar('[');putchar('0'+t[j]); if(j==p)putchar(']');} printf("\n");}}
   t[p]=nb[k]; p+=dir[k]; st=ns[k];}
  printf("C0 events: left(p-1,p-2)=00:%ld 01:%ld 10:%ld 11:%ld\n",cls[0],cls[1],cls[2],cls[3]);
}
