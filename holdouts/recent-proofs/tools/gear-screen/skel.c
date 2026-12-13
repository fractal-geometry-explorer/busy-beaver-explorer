// Complement-invariant skeleton: at each step where the head visits a new cell, take the run-length list of the
// trimmed tape, keep only blocks of length >= 3 (their lengths, not their symbol), hash the sequence (min with its
// reverse, so mirror images match). Prints unique informative hashes.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define TS 400000
static unsigned char tape[TS];
int W[6][2],D[6][2],N[6][2],H[6][2];
int cmp(const void*a,const void*b){unsigned long long x=*(unsigned long long*)a,y=*(unsigned long long*)b;return x<y?-1:x>y;}
int main(int argc,char**argv){
  char*m=argv[1]; long steps=atol(argv[2]);
  for(int s=0;s<6;s++)for(int b=0;b<2;b++){char*t=m+7*s+3*b; if(t[2]=='-'){H[s][b]=1;}else{H[s][b]=0;W[s][b]=t[0]-'0';D[s][b]=t[1]=='R'?1:-1;N[s][b]=t[2]-'A';}}
  long pos=TS/2,lo=pos,hi=pos; int s=0;
  static unsigned long long out[300000]; int no=0; static int L[TS];
  for(long t=0;t<steps;t++){
    int b=tape[pos]; if(H[s][b])break; tape[pos]=W[s][b]; pos+=D[s][b]; s=N[s][b];
    if(pos<3||pos>TS-3)break;
    int nw=0; if(pos<lo){lo=pos;nw=1;} if(pos>hi){hi=pos;nw=1;}
    if(!nw) continue;
    long a=lo,z=hi; while(a<=z&&!tape[a])a++; while(z>=a&&!tape[z])z--;
    int n=0; long i=a; while(i<=z){ long j=i; while(j<=z&&tape[j]==tape[i])j++; if(j-i>=3) L[n++]=j-i; i=j; }
    if(n<4) continue;
    int dist=0; for(int x=0;x<n&&dist<3;x++){int new=1; for(int y=0;y<x;y++) if(L[y]==L[x]){new=0;break;} dist+=new;}
    if(dist<3) continue;
    unsigned long long h1=1469598103934665603ULL,h2=h1;
    for(int x=0;x<n;x++){h1=(h1^L[x])*1099511628211ULL; h2=(h2^L[n-1-x])*1099511628211ULL;}
    if(no<300000) out[no++]=h1<h2?h1:h2;
  }
  qsort(out,no,8,cmp);
  for(int x=0;x<no;x++) if(x==0||out[x]!=out[x-1]) printf("%llx\n",out[x]);
}
