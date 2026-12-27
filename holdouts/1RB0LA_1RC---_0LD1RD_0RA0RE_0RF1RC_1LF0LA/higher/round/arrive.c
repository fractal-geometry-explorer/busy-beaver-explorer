// Arrival of a lone walker at the remains of the old main counter of 1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA,
// by plain simulation on a reduced tape. usage: arrive Lfile Rfile
// Lfile: runs "1^64 0^2 1^3 ..." (a short wall, then the walker's cells), Rfile: runs of the right side (gap, remains);
// state C, head on the first cell of R. Stops the first time the machine is in state C with only blank tape from
// the head on. Prints "steps S wall W' minleft M" and the runs of the tape left of the head. Exit 3 if the head ever
// goes left of the wall's first cell (then the reduction is not valid).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static const char *TM="1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA";
static unsigned char *t; static long N;
static char *slurp(const char*f){FILE*h=fopen(f,"r");if(!h){perror(f);exit(9);}fseek(h,0,SEEK_END);long n=ftell(h);rewind(h);char*s=malloc(n+1);if(fread(s,1,n,h)!=(size_t)n)exit(9);s[n]=0;fclose(h);return s;}
static long total(const char*s){long T=0;const char*p=s;while(*p){while(*p==' '||*p=='\n')p++;if(!*p)break;p+=2;T+=atol(p);while(*p&&*p!=' '&&*p!='\n')p++;}return T;}
static long put(long q,const char*s){const char*p=s;while(*p){while(*p==' '||*p=='\n')p++;if(!*p)break;int sym=*p-'0';p+=2;long k=atol(p);while(*p&&*p!=' '&&*p!='\n')p++;for(long i=0;i<k;i++)t[q++]=sym;}return q;}
int main(int c,char**v){char*Ls=slurp(v[1]),*Rs=slurp(v[2]);long nl=total(Ls),nr=total(Rs);N=nl+nr+(1L<<22);t=calloc(N,1);long base=16;
 long q=put(base,Ls);long hi=put(q,Rs)-1;while(hi>=0&&!t[hi])hi--;int st=2;unsigned long long s=0;long lo=q;
 for(;;s++){
  if(st==2&&q>hi&&s>0)break;
  int b=t[q];const char*e=TM+st*7+b*3;if(e[0]=='-'){printf("HALT\n");return 2;}
  int w=e[0]-'0';t[q]=w;if(w){if(q>hi)hi=q;}else if(q==hi){while(hi>=0&&!t[hi])hi--;}
  q+=e[1]=='R'?1:-1;st=e[2]-'A';if(q<lo)lo=q;if(q<base){printf("LEFT\n");return 3;}if(q>=N-1){printf("oob\n");return 1;}}
 long i=base;long W=0;while(t[i]==1){W++;i++;}
 printf("steps %llu wall %ld minleft %ld\nL:",s,W,lo-base);i=base;
 while(i<q){int sym=t[i];long k=0;while(i<q&&t[i]==sym){k++;i++;}printf(" %d^%ld",sym,k);}printf("\n");return 0;}
