/* turns M TAPE MAXSTEPS : print the tape at each direction reversal (RLE, head marked) */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define SZ (1<<20)
unsigned char t[SZ]; int W[6][2],MV[6][2],NS[6][2];
void show(long h,int q,long long n,long lo,long hi){printf("%lld ",n);long a=lo,b=hi;while(a<h&&!t[a])a++;while(b>h&&!t[b])b--;
 for(long i=a;i<=b;){if(i==h)printf("%c>",'A'+q);long j=i;while(j<=b&&t[j]==t[i]&&(j==i||j!=h))j++;if(i<h&&j>h)j=h;
 if(j-i==1)printf("%d ",t[i]);else printf("%d^%ld ",t[i],j-i);i=j;}printf("\n");}
int main(int c,char**v){char*m=v[1];for(int s=0;s<6;s++)for(int b=0;b<2;b++){char*x=m+s*7+b*3;if(x[2]=='-'){NS[s][b]=-1;continue;}W[s][b]=x[0]-'0';MV[s][b]=x[1]=='R'?1:-1;NS[s][b]=x[2]-'A';}
 long p=SZ/2,h=-1;int q=0;char*s=strdup(v[2]);for(char*tok=strtok(s," ");tok;tok=strtok(0," ")){char*g=strchr(tok,'>');if(g){q=tok[0]-'A';h=p;tok=g+1;}int sym=tok[0]-'0',n=1;char*e=strchr(tok,'^');if(e)n=atoi(e+1);for(int i=0;i<n;i++)t[p++]=sym;}
 long lo=SZ/2-1,hi=p;long long N=atoll(v[3]);int pd=0;
 for(long long n=0;n<N;n++){int r=t[h];if(NS[q][r]<0){show(h,q,n,lo,hi);printf("halted %lld\n",n);return 0;}int d=MV[q][r];if(pd&&d!=pd)show(h,q,n,lo,hi);pd=d;t[h]=W[q][r];h+=d;q=NS[q][r];if(h<lo)lo=h;if(h>hi)hi=h;}
 show(h,q,N,lo,hi);printf("running\n");}
