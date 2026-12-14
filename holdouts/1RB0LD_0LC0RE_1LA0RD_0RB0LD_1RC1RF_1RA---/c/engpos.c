// engpos.c: the engine cell of each counting phase = the busiest C cell in the first WIN steps after each tape of py/preov.py
// (the transient is under 40,000 steps). usage: gcc -O2 -o engpos c/engpos.c && ./engpos preov.txt LINE WIN  -> "LINE CELL"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int W[6][2]={{1,0},{0,0},{1,0},{0,0},{1,1},{1,0}};
int M[6][2]={{1,-1},{-1,1},{-1,1},{1,-1},{1,1},{1,0}};
int N[6][2]={{1,3},{2,4},{0,3},{1,3},{2,5},{0,-1}};
#define SZ 100000
#define OFF 40000
unsigned char tp[SZ]; long long cnt[SZ];
int main(int ac,char**av){
  FILE*f=fopen(av[1],"r"); int li=atoi(av[2]); long long win=atoll(av[3]);
  static char line[200000]; long long t0=0,t1=0; int lo=0,p=0; char st[4]; static char cells[100000];
  for(int i=0;i<=li+1;i++){ if(!fgets(line,sizeof line,f)) return 1; long long t; int l,pp; char s[4]; char T[4]; int e;
    sscanf(line,"%s %*s %d %d %s %d %s",T,&l,&pp,s,&e,cells);
    if(i==li){t0=t;lo=l;p=pp;strcpy(st,s); memset(tp,0,SZ); for(int k=0;cells[k];k++) tp[OFF+lo+k]=cells[k]-'0';}
    if(i==li+1) t1=t; }
  int s=st[0]-'A'; p+=OFF; long long n=win, t=0; (void)t1; int last=-1;
  while(t<n){ memset(cnt,0,sizeof cnt); long long e=t+win; if(e>n)e=n;
    for(;t<e;t++){ if(s==2) cnt[p]++; int b=tp[p]; int w=W[s][b], m=M[s][b], ns=N[s][b]; if(ns<0){printf("halt\n");return 0;} tp[p]=w; p+=m; s=ns; }
    int bi=0; for(int i=0;i<SZ;i++) if(cnt[i]>cnt[bi]) bi=i;
    printf("%d %d\n",li,bi-OFF); return 0; }
  return 0; }
