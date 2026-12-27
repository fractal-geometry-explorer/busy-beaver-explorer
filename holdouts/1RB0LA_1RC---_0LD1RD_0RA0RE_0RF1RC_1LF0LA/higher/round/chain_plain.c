// plain check of one chain step: ./chain_plain TM "L runs" "target L runs" maxsteps
// start: L C> 0^inf (state C, head on the first blank cell right of L). Succeeds when the machine is in state C
// with the head on the first cell right of the target L, the tape left of the head equals target L (with blank
// further left... both share the same left end) and everything from the head on is blank.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N (1L<<30)
static unsigned char *t,*g;
static long put(unsigned char*a,long p,const char*runs){char*s=strdup(runs);char*x;for(x=strtok(s," ");x;x=strtok(0," ")){long k=atol(x+2);for(long i=0;i<k;i++)a[p++]=x[0]-'0';}return p;}
int main(int c,char**v){const char*tm=v[1];t=calloc(N,1);g=calloc(N,1);long p0=N/2;long q=put(t,p0,v[2]);long gq=put(g,p0,v[3]);
 long max=atol(v[4]);int st=2;long hi=q;
 for(long s=0;s<=max;s++){
  if(st==2&&q==gq&&hi<=q){ if(!memcmp(t,g,gq)&&t[q]==0){printf("REACHED after %ld steps\n",s);return 0;} }
  int b=t[q];const char*e=tm+st*7+b*3;if(e[0]=='-'){printf("HALT step %ld\n",s);return 2;}
  t[q]=e[0]-'0';q+=e[1]=='R'?1:-1;st=e[2]-'A';if(q>hi)hi=q;if(q<=0||q>=N-1){printf("oob\n");return 1;}}
 printf("not reached in %ld steps\n",max);return 3;}
