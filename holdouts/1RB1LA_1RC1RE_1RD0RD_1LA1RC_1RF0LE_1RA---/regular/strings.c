// rows from stdin; packets are fed at the right end; at every exit to the right: state, displacement of the left edge, parity of the exit position against the row's grid
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static char b[8000000];
int main(int c,char**v){long max=atol(v[1]);int np=atoi(v[2]);long M=80000000,O=3000000;char*t=malloc(M);
static const int W[6][2]={{1,1},{1,1},{1,0},{1,1},{1,0},{1,-1}},D[6][2]={{1,-1},{1,1},{1,1},{-1,1},{1,-1},{1,0}},N[6][2]={{1,0},{2,4},{3,3},{0,2},{5,4},{0,0}};
while(scanf("%s",b)==1){long n=strlen(b),s=0;memset(t,0,O+n+1000000<M?O+n+1000000:M);for(long i=0;i<n;i++)t[O+i]=b[i]-'0';long lo=O,end=O+n,p,vis=0,cnt=0,ls=-1,ld=-1;int away=1,q;
 for(int k=0;k<np&&s<max;k++){memcpy(t+end,"\1\0\0\0\1\1\1\1\1\0",10);p=end;end+=10;q=4;
  while(p<end&&s<max){int y=t[p];if(q==5&&y){printf("HALT@%ld ",s);goto x;}t[p]=W[q][y];if(p<lo&&t[p])lo=p;p+=D[q][y];q=N[q][y];s++;
   if(p<=lo){if(away){vis++;away=0;}}else if(p>lo+1000)away=1;}
  if(s>=max){printf("long(edge %ld) ",O-lo);break;}
  long d=O-lo;if(q!=ls||d!=ld){if(cnt)printf("x%ld ",cnt);printf("%c:%ld/%ld",'A'+q,d,vis);ls=q;ld=d;cnt=0;}cnt++;
  if(q!=3)break;}
 x:printf("x%ld\n",cnt);fflush(stdout);}}
