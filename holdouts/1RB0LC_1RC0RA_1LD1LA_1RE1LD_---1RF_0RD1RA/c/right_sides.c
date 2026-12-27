// right_sides V L STEPS PART(0..3)   (README step 9)
// all right sides 101 0 G S with G up to L runs of size 0..V; words: overflow ones and safe ones; which halt within LIM steps?
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static const char *M="1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA"; static unsigned char t[20000];
static int run(const int*W,int nw,const int*G,int ng,int lim,int*st){ memset(t+4000,0,12000); int h0=10000,p=h0; for(int i=nw-1;i>=0;i--){for(int j=0;j<W[i];j++)t[p--]=1;p--;} p=h0+1; t[p]=1;t[p+2]=1;p+=3; for(int i=0;i<ng;i++){p++;for(int j=0;j<G[i];j++)t[p++]=1;} t[p+1]=1;t[p+3]=1; int h=h0,q=0; for(int s=0;s<lim;s++){const char*e=M+q*7+t[h]*3; if(e[2]=='-'){*st=s;return 1;} t[h]=e[0]-48;h+=e[1]=='R'?1:-1;q=e[2]-65;if(h<4005||h>15990)break;} return 0;}
int main(int c,char**v){ int V=atoi(v[1]),L=atoi(v[2]),lim=atoi(v[3]),part=atoi(v[4]); int ov[8][5]={{1},{3},{1,3,1},{1,2,1},{3,2,3},{1,3,3},{1,2,1,3,1},{5,3,1}},on[8]={1,1,3,3,3,3,5,3}; long tot=0,sh=0;
 for(int ng=1;ng<=L;ng++){ long N=1;for(int i=0;i<ng;i++)N*=V+1; for(long x=0;x<N;x++){ if(x%4!=part)continue; int G[10];long y=x;for(int i=0;i<ng;i++){G[i]=y%(V+1);y/=V+1;} int trip=0; for(int i=0;i+1<ng;i++)if(!G[i]&&!G[i+1])trip=1; if(trip)continue; int dang=1;for(int i=0;i<ng;i++)if(G[i]>1)dang=0; int mask=0,s=0,ms=0; for(int i=0;i<8;i++)if(run(ov[i],on[i],G,ng,lim,&s)){mask|=1<<i;if(s>ms)ms=s;} tot++;
   int sm=0,W[3],ss=0; for(int a=1;a<=5;a++)for(int b=0;b<=5;b++){W[0]=b;W[1]=a;int*w=b?W:W+1;int n=b?2:1; int o=(n==1&&a%2); if(o)continue; if(run(w,n,G,ng,lim,&ss)){sm++;if(ss>ms)ms=ss;}} for(int a=1;a<=5;a++)for(int b=1;b<=5;b++){W[0]=1+(a+b)%3;W[1]=b;W[2]=a; if(W[0]%2&&a%2&&(b==2||b==3))continue; if(run(W,3,G,ng,lim,&ss)){sm++;if(ss>ms)ms=ss;}}
   if(sm)sh++; if((mask&&!dang)||sm){ for(int i=0;i<ng;i++)printf("%d ",G[i]); printf("| ovf %02x safe %d dang %d steps %d\n",mask,sm,dang,ms);} } } fprintf(stderr,"part %d right sides %ld, with a safe word halting %ld\n",part,tot,sh); }
