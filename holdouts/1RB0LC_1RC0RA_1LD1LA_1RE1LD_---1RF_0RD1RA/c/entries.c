// entries: usage  entries TRIALS MAXBLOCKS MAXLEN
// outcomes of entering a random block word P from the right in state A, C or D on its last cell (a 1):
// state in which the head first steps right of P, the last two cells of P then, P again blocks with single 0s?
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define N (1<<14)
static unsigned char t[N];
static const int wr[6][2]={{1,0},{1,0},{1,1},{1,1},{0,1},{0,1}}, mv[6][2]={{1,-1},{1,1},{-1,-1},{1,-1},{0,1},{1,1}}, nx[6][2]={{1,2},{2,0},{3,0},{4,3},{-1,5},{3,0}};
int main(int c,char**v){ int trials=atoi(v[1]), NB=atoi(v[2]), ML=atoi(v[3]); srand(13);
 for(int e=0;e<3;e++){ int entry=(e==0?0:e==1?2:3); long cnt[6][4]; memset(cnt,0,sizeof cnt); long halt=0,bad=0,un=0;
  for(int k=0;k<trials;k++){ memset(t,0,N); int p=N/2, lo=p; int nb=1+rand()%NB; for(int i=0;i<nb;i++){ int len=1+rand()%ML; for(int j=0;j<len;j++)t[p++]=1; t[p++]=0; } p--; int end=p; p=end-1; int s=entry; long n; int done=0;
   for(n=0;n<50000000;n++){ int b=t[p]; if(s==4&&b==0){halt++;done=1;break;} t[p]=wr[s][b]; int d=mv[s][b]; s=nx[s][b]; p+=d; if(p<lo)lo=p; if(p>=end){ done=1; cnt[s][t[end-1]*2+t[end-2]]++; int dz=0; for(int i=lo;i<end-2;i++) if(!t[i]&&!t[i+1])dz=1; if(dz||(!t[end-1]&&!t[end-2]))bad++; break; } if(p<8)break; }
   if(!done)un++; }
  printf("entry %c: ",'A'+entry); for(int s=0;s<6;s++)for(int x=0;x<4;x++) if(cnt[s][x]) printf("%c[..%d%d]:%ld ",'A'+s,x&1,x>>1,cnt[s][x]); printf(" halts %ld, double 0 %ld, unfinished %ld\n",halt,bad,un); } }
