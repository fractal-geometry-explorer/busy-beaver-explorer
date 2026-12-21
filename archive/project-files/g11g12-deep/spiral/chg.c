#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int W[6][2]={{1,1},{1,1},{1,0},{1,0},{0,1},{0,0}}, Mv[6][2]={{1,-1},{-1,1},{-1,-1},{-1,1},{1,1},{0,1}}, Nq[6][2]={{1,2},{0,3},{0,0},{3,4},{5,1},{-1,2}};
#define OFF 100000
#define N 200000
unsigned char T[N]; long C[N]; long V[N];
int main(int argc,char**argv){
  FILE*f=fopen("state.txt","r"); static char line[1<<22]; long h=0; int q=0;
  while(fgets(line,sizeof line,f)){
    if(!strncmp(line,"h ",2)) h=atol(line+2); else if(!strncmp(line,"q ",2)) q=atoi(line+2);
    else if(!strncmp(line,"tape ",5)){ char*p=line+5; long n=strtol(p,&p,10); for(long i=0;i<n;i++){long x=strtol(p,&p,10); T[x+OFF]=1;} } }
  long steps=atol(argv[1]);
  for(long s=0;s<steps;s++){
    int r=T[h+OFF]; if(Nq[q][r]<0){printf("HALT at +%ld\n",s);return 0;}
    int w=W[q][r]; if(w!=r) C[h+OFF]++; V[h+OFF]++; T[h+OFF]=w; int nq=Nq[q][r]; h+=Mv[q][r]; q=nq; }
  for(long x=-14370;x<=-13930;x++) printf("%ld %d %ld %ld\n",x,T[x+OFF],C[x+OFF],V[x+OFF]);
}
