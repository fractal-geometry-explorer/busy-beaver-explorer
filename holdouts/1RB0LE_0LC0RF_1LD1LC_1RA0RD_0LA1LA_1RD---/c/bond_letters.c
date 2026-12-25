// bond_letters STEPS K: raw run; the states in which the head crosses the boundaries -3-4k (k < K; lower case: going left), one
// line each, the first 20,000
#include <stdio.h>
#include <stdlib.h>
static const int W[6][2]={{1,0},{0,0},{1,1},{1,0},{0,1},{1,-1}},D[6][2]={{1,-1},{-1,1},{-1,-1},{1,1},{-1,-1},{1,0}},X[6][2]={{1,4},{2,5},{3,2},{0,3},{0,0},{3,0}};
int main(int c,char**v){long N=atol(v[1]);int K=atoi(v[2]);long S=1<<24;char*t=calloc(S,1);long p=S/2,o=p;int q=0;long cap=20000;char*b=malloc(K*cap);long*n=calloc(K,8);
 for(long s=0;s<N;s++){int x=t[p];if(W[q][x]<0){printf("HALT %ld\n",s);return 0;}int d=D[q][x],y=X[q][x];t[p]=W[q][x];long bd=(d>0?p:p-1)-o;p+=d;q=y;if(bd<=-3&&!((bd+3)&3)){long k=(-3-bd)/4;if(k<K&&n[k]<cap)b[k*cap+n[k]++]=(d>0?'A':'a')+q;}}
 for(int k=0;k<K;k++){fwrite(b+k*cap,1,n[k],stdout);puts("");}}
