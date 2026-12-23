/* tuse MACHINE STEPS: per-slot use count, first and last step from the blank tape (standalone; a 2^28-cell tape). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
// usage: tuse MACHINE STEPS ; prints per-slot count first last
int main(int c,char**v){const char*m=v[1];long N=atol(v[2]);int W[12],D[12],S[12];
 for(int i=0;i<6;i++)for(int j=0;j<2;j++){const char*p=m+i*7+j*3;int k=i*2+j;if(p[0]=='-'){S[k]=-1;W[k]=0;D[k]=0;}else{W[k]=p[0]-'0';D[k]=p[1]=='R'?1:-1;S[k]=p[2]-'A';}}
 long L=1L<<28;unsigned char*t=calloc(L,1);long pos=L/2;int s=0;long cnt[12]={0},fi[12],la[12];for(int i=0;i<12;i++)fi[i]=la[i]=-1;long n=0;int halted=0;
 for(n=1;n<=N;n++){int k=s*2+t[pos];cnt[k]++;if(fi[k]<0)fi[k]=n;la[k]=n;if(S[k]<0){halted=1;break;}t[pos]=W[k];pos+=D[k];s=S[k];if(pos<=1||pos>=L-2){break;}}
 printf("#%s %ld %d\n",m,n>N?N:n,halted);for(int k=0;k<12;k++)printf("%c%d %ld %ld %ld\n",'A'+k/2,k%2,cnt[k],fi[k],la[k]);}
