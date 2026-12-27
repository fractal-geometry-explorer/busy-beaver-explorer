// plain run of a row on blank tape until its right end makes the row long enough; prints a hash of the tape (used by py/follow.py rows)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
// input file: "head state cells"; arguments: file, step limit, length of the row
static char buf[200000000];
int main(int c,char**v){long pos;int q;FILE*f=fopen(v[1],"r");if(fscanf(f,"%ld %d %s",&pos,&q,buf)!=3)return 1;long n=strlen(buf);long O=1000000,M=n+O+100000000;char*t=calloc(M,1);for(long i=0;i<n;i++)t[O+i]=buf[i]-'0';
long max=atol(v[2]);long want=atol(v[3]);long lo=O;while(!t[lo])lo++;
static const int W[6][2]={{1,1},{1,1},{1,0},{1,1},{1,0},{1,-1}},D[6][2]={{1,-1},{1,1},{1,1},{-1,1},{1,-1},{1,0}},N[6][2]={{1,0},{2,4},{3,3},{0,2},{5,4},{0,0}};
long p=O+pos,hi=O+n-1;int k=0;long s;while(hi>0&&!t[hi])hi--;
for(s=0;s<max;s++){int y=t[p];
 if(q==3&&!y&&p==hi+1){int ok=!t[p-9];for(int i=1;i<=8;i++)ok&=t[p-i];if(ok){++k;if(p-lo+1>=want){t[p]=1;p--;q=0;s++;break;}}}
 if(q==5&&y){printf("HALT %ld\n",s);return 0;}
 t[p]=W[q][y];if(p>hi&&t[p])hi=p;if(p<lo&&t[p])lo=p;p+=D[q][y];q=N[q][y];}
printf("%d %ld %ld %d ",k,s,p-O,q);long a=0;while(!t[a])a++;long b=M-1;while(!t[b])b--;printf("%ld %ld ",a-O,b-O);unsigned long h=1469598103934665603UL;for(long i=a;i<=b;i++){h^=t[i];h*=1099511628211UL;}printf("%lu\n",h);}
