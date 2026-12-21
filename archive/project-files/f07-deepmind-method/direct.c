#include <string.h>
#include <stdio.h>
#include <stdlib.h>
// direct sim: prints "halt steps ones" or "run N"
int main(int c,char**v){char*m=v[1];long long N=atoll(v[2]);int W[6][2],D[6][2],S[6][2];int ns=(strlen(m)+1)/7;
for(int q=0;q<ns;q++)for(int b=0;b<2;b++){char*t=m+q*7+b*3;if(t[0]=='-'){S[q][b]=-1;continue;}W[q][b]=t[0]-'0';D[q][b]=t[1]=='R'?1:-1;S[q][b]=t[2]-'A';}
int sz=1<<26;unsigned char*tp=calloc(sz,1);long long p=sz/2;int q=0;
for(long long i=0;i<N;i++){int b=tp[p];if(S[q][b]<0){long long o=0;for(int j=0;j<sz;j++)o+=tp[j];printf("halt %lld %lld\n",i+1,o);return 0;}tp[p]=W[q][b];p+=D[q][b];q=S[q][b];if(p<0||p>=sz){printf("oob\n");return 0;}}
printf("run %lld\n",N);}
