// The run on blank tape from a given state: in which state does the head first reach each cell on the right, at an even or odd distance from
// the left edge?  Lists the cells first reached in E at an even distance.   usage: arrival STEPS STATE   (e.g. 3e8 E)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static const char*TM[]={"1RB1LA","1RC1RE","1RD0RD","1LA1RC","1RF0LE","1RA---"};
int main(int c,char**v){long S=atof(v[1]);int q=v[2][0]-'A';long O=2000000,M=60000000;char*t=calloc(M,1);
 int W[6][2],D[6][2],N[6][2];for(int a=0;a<6;a++)for(int b=0;b<2;b++){const char*x=TM[a]+3*b;W[a][b]=x[0]=='1';D[a][b]=x[1]=='R'?1:-1;N[a][b]=x[0]=='-'?9:x[2]-'A';}
 long p=O,lo=O,hi=O,s,cnt[2][6]={0},nE=0;long L[4000];int nl=0;long vis=0;
 for(s=0;s<S;s++){if(p<lo){lo=p;vis++;}
  if(p>hi){hi=p;int e=(p-lo)&1;cnt[e][q]++;if(!e&&q==4){nE++;if(nl<4000)L[nl++]=p-O;}}
  int b=t[p];int n=N[q][b];if(n==9){printf("HALT\n");break;}t[p]=W[q][b];p+=D[q][b];q=n;}
 printf("steps %ld, cells right %ld, left %ld, visits to the edge %ld\n",s,hi-O,O-lo,vis);for(int e=0;e<2;e++){printf(e?"odd: ":"even: ");for(int a=0;a<6;a++)printf("%c %ld  ",'A'+a,cnt[e][a]);puts("");}
 printf("E at even distance, first visit, cells: ");for(int i=0;i<nl;i++)if(i<60||i>nl-12)printf("%ld ",L[i]);printf("(%ld)\n",nE);}
