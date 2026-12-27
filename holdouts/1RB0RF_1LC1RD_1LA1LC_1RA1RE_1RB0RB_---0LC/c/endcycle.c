// Watch the 436-visit cycle at the end where a halt must happen: count the arrivals with the 499-cell end word, report
// every gap other than 436 visits and every arrival that has only part of the word (100 cells or more).
// usage: endcycle MACHINE END(L|R) STEPS STATE   (STATE = this table's A: A, B, B for the three machines; see README)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N (1<<24)
static unsigned char t[N];static char F[600];
static const int W[72]={3,0,0,3,0,1,0,1,1,3,5,2,0,1,0,0,0,1,4,2,4,3,0,0,0,0,0,0,0,0,0,1,1,1,1,0,1,0,2,0,0,0,4,0,2,3,0,2,2,0,3,0,0,0,1,0,1,5,1,0,1,5,5,2,0,0,0,1,0,1,1,0}; // endWord of lean/Cycle.lean: frames 1^(3j+4) 0^(3r+2)

int main(int c,char**v){const char*m=v[1];int R=v[2][0]=='R';double S=atof(v[3]);int sA=v[4][0]-'A';int tab[12];for(int s=0;s<6;s++)for(int b=0;b<2;b++){const char*q=m+s*7+b*3;tab[s*2+b]=q[0]=='-'?-1:(q[0]-'0')|((((q[1]=='R')!=R)?1:0)<<1)|((q[2]-'A')<<2);}
 int p=0;
#define RUN(b,n) for(int i=0;i<(n);i++)F[p++]=48+(b);
 RUN(1,7)RUN(0,3)RUN(1,7)RUN(0,17)for(int k=0;k<36;k++){RUN(1,3*W[2*k]+4)RUN(0,3*W[2*k+1]+2)}RUN(1,4)RUN(0,2)
 int h=N/2,s=0,lo=h,seen=0,hi=h;long vis=0,lastF=0,cyc=0,dev=0,first=0;long k=0;
 for(;k<S;k++){int w=tab[s*2+t[h]];if(w<0){printf("HALT %ld\n",k);break;}t[h]=w&1;h+=(w&2)-1;s=w>>2;if(h<lo){lo=h;if(lo<8)break;}
  if(h-lo<6){if(seen){vis++;if(h-lo==5&&s==sA&&t[lo]){int e=0;while(e<499&&t[lo+e]==F[e]-48)e++;if(e>=100){ if(e<499){dev++;printf("near-F e=%d visit %ld step %ld\n",e,vis,k);} else {if(!first)first=k;if(lastF&&vis-lastF!=436){dev++;printf("gap %ld visits at step %ld\n",vis-lastF,k);}lastF=vis;cyc++;}}}}seen=0;}else if(h-lo>14)seen=1;}
 printf("%s steps %.3g visits %ld F-arrivals %ld first at step %ld deviations %ld last F %ld visits ago lo %d\n",m,(double)k,vis,cyc,first,dev,vis-lastF,lo-N/2);}
