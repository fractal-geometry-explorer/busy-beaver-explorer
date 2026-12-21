// ltok MAX EVERY : at each new-leftmost visit (sampled), print step, number of cells, and RLE token list of the t-parse ((01)^k0 tokens split at 00), nonstandard pieces as [..]
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int W[6][2],Mv[6][2],Nx[6][2];
int main(int argc,char**v){char*m="1RB0LC_1LA1RD_1LA1LF_0RE---_1RA1RE_0RB0LA";for(int i=0;i<6;i++)for(int b=0;b<2;b++){char*p=m+i*7+b*3;if(p[2]=='-'){Nx[i][b]=-1;}else{W[i][b]=p[0]-'0';Mv[i][b]=p[1]=='R'?1:-1;Nx[i][b]=p[2]-'A';}}
 long long max=atoll(v[1]); long every=atol(v[2]); long long from=argc>3?atoll(v[3]):0;
 int SZ=1<<26; unsigned char*t=calloc(SZ,1); long h=SZ/2,lo=h,hi=h; int s=0; long cnt=0;
 for(long long k=1;k<=max;k++){int b=t[h]; if(Nx[s][b]<0){printf("HALT %lld\n",k);return 0;} t[h]=W[s][b]; h+=Mv[s][b]; s=Nx[s][b];
  if(h>hi)hi=h;
  if(h<lo){lo=h; cnt++; if(k<from||cnt%every) continue; printf("%lld %ld %c:",k,hi-lo,'A'+s);
    long i=lo; int prev=-1,rep=0;
    while(i<=hi){ long j=i; while(j<hi && !(t[j]==0&&t[j+1]==0)) j++;
       int ok=1,ones=0; long L=j-i+1; for(long q=i;q<=j;q++){ if(t[q]!=((q-i)%2==1)) ok=0; ones+=t[q]; }
       int tokv = (ok && L>=3 && L%2==1)? ones : -1;
       if(tokv>=0 && tokv==prev){rep++;}
       else { if(prev>=0){ if(rep>1) printf(" %d^%d",prev,rep); else printf(" %d",prev);} prev=tokv; rep=1;
              if(tokv<0){ printf(" ["); for(long q=i;q<=j&&q<i+40;q++)putchar('0'+t[q]); printf("]"); prev=-1; } }
       i=j+1; }
    if(prev>=0){ if(rep>1) printf(" %d^%d",prev,rep); else printf(" %d",prev);}
    printf("\n");}
 }}
