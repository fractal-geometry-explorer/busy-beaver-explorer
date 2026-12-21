#include <stdio.h>
#include <stdlib.h>
#include <string.h>
// 1RB0LC_1RC0RA_1LA0LD_1LE0RB_1RB1LF_0LA---
int W[6][2]={{1,0},{1,0},{1,0},{1,0},{1,1},{0,9}};
int M[6][2]={{1,0},{1,1},{0,0},{0,1},{1,0},{0,9}}; // 1=R
int N[6][2]={{1,2},{2,0},{0,3},{4,1},{1,5},{0,-1}};
int main(int c,char**v){ long long T=atoll(v[1]); long L=4000000; unsigned char*t=calloc(L,1); long p=L/2,lo=p,hi=p; int s=0; long long i;
 for(i=0;i<T;i++){ int r=t[p]; int ns=N[s][r]; if(ns<0){printf("HALT %lld\n",i);return 0;} t[p]=W[s][r]; p+= M[s][r]?1:-1; s=ns; if(p<lo)lo=p; if(p>hi)hi=p; }
 long a=lo,b=hi; while(a<=b&&!t[a])a++; while(b>=a&&!t[b])b--;
 printf("state %c head-first %ld\n",'A'+s,p-a);
 long k; for(k=a;k<=b;k++) putchar('0'+t[k]); putchar('\n'); return 0; }
