// exact simulator: start tape string with head at index h, state q; track left records; print leftmost cells
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int T[6][2][3];
int main(int argc,char**argv){
  char*m=argv[1]; for(int s=0;s<6;s++)for(int r=0;r<2;r++){char*t=m+7*s+3*r; if(t[0]=='-'){T[s][r][2]=-1;continue;} T[s][r][0]=t[0]-'0';T[s][r][1]=t[1]=='R'?1:-1;T[s][r][2]=t[2]-'A';}
  char*init=argv[2]; int h=atoi(argv[3]); int q=argv[4][0]-'A'; double lim=atof(argv[5]); int maxrec=atoi(argv[6]);
  long N=1L<<26; unsigned char*t=calloc(N,1); long off=N/2; long n0=strlen(init);
  for(long i=0;i<n0;i++) t[off+i]=init[i]-'0';
  long p=off+h, lo=off, hi=off+n0-1; long long st=0; int rec=0;
  while(st<lim){
    int r=t[p]; int ns=T[q][r][2];
    if(ns<0){ printf("HALT at %lld p-lo %ld\n",st,p-lo); fflush(stdout);
      printf("tape: "); for(long i=lo;i<=lo+80;i++) putchar('0'+t[i]); printf("\n"); return 0;}
    t[p]=T[q][r][0]; p+=T[q][r][1]; q=ns; st++;
    if(p<lo){ lo=p; rec++; printf("LREC %d at %lld q=%c width %ld: ",rec,st,'A'+q,hi-lo+1); for(long i=lo;i<=lo+60;i++) putchar(i==p?'[':' '),putchar('0'+t[i]); printf("\n"); fflush(stdout); if(rec>=maxrec) return 0;}
    if(p>hi) hi=p; if(rec>0){ static char prev[64]; char cur[64]; for(int i=0;i<40;i++) cur[i]=48+t[lo+i]; cur[40]=0; if(strcmp(cur,prev)){ int touch=0; printf("CH %lld p-lo %ld q=%c %s\n",st,p-lo,65+q,cur); strcpy(prev,cur);} }
    if(p<1000||p>N-1000){printf("OOB\n");return 1;}
  }
  printf("END %lld lo %ld hi %ld\n",st,lo-off,hi-off);
}
