// samp MACHINE STEPS START EVERY: print the nonblank tape span at steps START, START+EVERY, ... up to STEPS (tools/upstream-screen, 21 Dec 2026)
#include <stdio.h>
#include <stdlib.h>
int main(int c,char**v){char*m=v[1]; long long N=atoll(v[2]),S0=atoll(v[3]),E=atoll(v[4]);
 int T[8][2][3],H[8][2];int q=0;char*p=m;
 while(*p){for(int b=0;b<2;b++){if(p[0]=='-'){H[q][b]=1;}else{H[q][b]=0;T[q][b][0]=p[0]-'0';T[q][b][1]=p[1]=='R'?1:-1;T[q][b][2]=p[2]-'A';}p+=3;}q++;if(*p=='_')p++;}
 long long S=1LL<<26; unsigned char*t=calloc(S,1); long long pos=S/2,lo=S/2,hi=S/2,n=0,ev=0; q=0;
 while(n<N){int b=t[pos]; if(H[q][b]){printf("HALT %lld\n",n);return 0;} t[pos]=T[q][b][0]; pos+=T[q][b][1]; q=T[q][b][2]; n++;
  if(pos<=1||pos>=S-2){printf("EDGE\n");return 0;}
  int atend=0; if(pos<lo){lo=pos;atend=1;} else if(pos>hi){hi=pos;atend=1;} else if(pos==lo||pos==hi) atend=1;
  if(n>=S0 && (n-S0)%E==0){ { long long a=lo,z=hi; while(a<z&&!t[a])a++; while(z>a&&!t[z])z--; for(long long i=a;i<=z;i++)putchar('0'+t[i]); putchar('\n'); } } }
 return 0;}
