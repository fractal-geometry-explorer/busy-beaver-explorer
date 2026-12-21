#include <stdio.h>
#include <stdlib.h>
#include <string.h>
// count uses of each transition; print first few step indices of a given transition, with tape context
int main(int c,char**v){char*m=v[1];int s0=v[2][0]-'A';long long N=atoll(v[3]);int wq=v[4][0]-'A',wb=v[4][1]-'0';
int W[6][2],D[6][2],S[6][2];
for(int q=0;q<6;q++)for(int b=0;b<2;b++){char*t=m+q*7+b*3;if(t[0]=='-'){S[q][b]=-1;continue;}W[q][b]=t[0]-'0';D[q][b]=t[1]=='R'?1:-1;S[q][b]=t[2]-'A';}
int sz=1<<24;unsigned char*tp=calloc(sz,1);long long p=sz/2;int q=s0;long long cnt[6][2]={0};int shown=0;
for(long long i=0;i<N;i++){int b=tp[p];cnt[q][b]++;if(S[q][b]<0){printf("halt %lld\n",i);break;}
 if(q==wq&&b==wb&&shown<atoi(v[5])){shown++;printf("step %lld: ",i);for(long long j=p-30;j<=p+30;j++){if(j==p)putchar('[');putchar('0'+tp[j]);if(j==p)putchar(']');}putchar('\n');}
 tp[p]=W[q][b];p+=D[q][b];q=S[q][b];}
for(int q=0;q<6;q++)for(int b=0;b<2;b++)printf("%c%d:%lld ",'A'+q,b,cnt[q][b]);printf("\n");}
