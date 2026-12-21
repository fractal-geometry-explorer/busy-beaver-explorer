// lsnap STEPS EVERY: at each new-leftmost visit print step, state, and runs: tape from head split at "00"; each piece printed as count of 1 if piece is 1(01)* form else raw
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int W[6][2],Mv[6][2],N[6][2];
int main(int argc,char**v){char*m="1RB0LC_1LA1RD_1LA1LF_0RE---_1RA1RE_0RB0LA";for(int i=0;i<6;i++)for(int b=0;b<2;b++){char*p=m+i*7+b*3;if(p[2]=='-'){N[i][b]=-1;}else{W[i][b]=p[0]-'0';Mv[i][b]=p[1]=='R'?1:-1;N[i][b]=p[2]-'A';}}
 long long max=atoll(v[1]); long every=atol(v[2]); int side=argc>3?v[3][0]:'L';
 int SZ=1<<24; unsigned char*t=calloc(SZ,1); long h=SZ/2,lo=h,hi=h; int s=0; long cnt=0;
 for(long long k=1;k<=max;k++){int b=t[h]; if(N[s][b]<0){printf("HALT %lld\n",k);return 0;} t[h]=W[s][b]; h+=Mv[s][b]; s=N[s][b];
  int nw=0; if(h<lo){lo=h;nw='L';} if(h>hi){hi=h;nw='R';}
  if(nw&&nw==side){cnt++; if(cnt%every) continue; printf("%lld %c %c ",k,nw,'A'+s);
    // print raw prefix up to first 00 then pieces
    long i=lo; 
    while(i<=hi){ long j=i; while(j<hi && !(t[j]==0&&t[j+1]==0)) j++; // piece i..j (j is first 0 of 00) 
       // piece string t[i..j]
       int ok=1,ones=0; long L=j-i+1; // expect 1 0 1 0 ... 1 0  pattern?
       for(long q=i;q<=j;q++){ if(t[q]!=((q-i)%2==1)) ok=0; ones+=t[q]; }
       if(ok && L>=3 && t[j]==0 && L%2==1) printf("%d ",ones); else {putchar('[');for(long q=i;q<=j;q++)putchar('0'+t[q]);printf("] ");}
       i=j+1; }
    printf("\n");}
 }}
