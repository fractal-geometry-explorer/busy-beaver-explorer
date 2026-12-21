// at CfgR events (A on 0, then 1,0,0) whose left is 111 (01)^k, print step, k, depth of 111-run to the left and the right side as words
#include <stdio.h>
#include <stdlib.h>
int main(int c,char**v){char*m=v[1];long N=atol(v[2]);long mx=atol(v[3]);int W[6][2],M[6][2],S[6][2];
for(int i=0;i<6;i++)for(int b=0;b<2;b++){char*t=m+7*i+3*b;W[i][b]=t[0]-'0';M[i][b]=t[1]=='R'?1:-1;S[i][b]=t[2]=='-'?-1:t[2]-'A';}
long L=1<<26;unsigned char*tp=calloc(L,1);long p=L/2,lo=p,hi=p;int s=0;long np=0;
for(long n=0;n<N;n++){int b=tp[p];
 if(s==0&&b==0&&tp[p+1]==1&&tp[p+2]==0&&tp[p+3]==0){
   long i=p-1,k=0; while(tp[i]==1&&tp[i-1]==0){k++;i-=2;}
   if(k>0&&tp[i]==1&&tp[i-1]==1&&tp[i-2]==1){ long d=0; long j=i; while(tp[j]==1&&tp[j-1]==1&&tp[j-2]==1&&tp[j-3]!=1 ? 0:0){}
     // count 111 blocks: left words before (01)^k
     if(np++<mx){ printf("%ld k=%ld R:",n,k); long q=p+4; while(q<=hi+1){ if(tp[q]==1){long r=q;while(tp[r]==1)r++; if(tp[r]==0&&tp[r+1]==0&&((r-q)%2==1)){printf(" D%ld",(r-q)/2);q=r+2;continue;} printf(" 1^%ld",r-q); q=r; } else {long r=q;while(tp[r]==0&&r<=hi+1)r++; if(r>hi) break; printf(" 0^%ld",r-q); q=r;} } printf("\n"); }
   }
 }
 int ns=S[s][b];if(ns<0){printf("halt %ld\n",n);return 0;}tp[p]=W[s][b];p+=M[s][b];s=ns;if(p<lo)lo=p;if(p>hi)hi=p;}
}
