#include <stdio.h>
#include <stdlib.h>
#include <string.h>
/* Direct runs of 1RB0RF_1LC0RA_1LD1LB_0LE---_1LA0LA_1RE1LD from a fresh block of s zeros:
   0^inf 1 (01)^5 0^s 1 B> 1 01 0^inf  (the round start  1 P5 Z(s) | (1, 0)  of the block rules).
   For each s = 1..S prints the halts (and any run that is still going after MAXSTEPS or runs far right);
   a run that walks left of the block's left neighbour is not printed (the block was used up without a halt).
   Prediction of py/tgram.py: s halts exactly when s = c + 2 for a position c where T restarts or spawns
   (2, 28, 74, 114, 288, 622, 715, 772, 1044, 1209, 3391 below 4000).
   usage: gcc -O2 -o gapdirect gapdirect.c && ./gapdirect 4000 4000000000 */
int W[6][2]={{1,0},{1,0},{1,1},{0,0},{1,0},{1,1}}, Dm[6][2]={{1,1},{-1,1},{-1,-1},{-1,0},{-1,-1},{1,-1}}, N[6][2]={{1,5},{2,0},{3,1},{4,0},{0,0},{4,3}};
int main(int argc,char**argv){int S=atoi(argv[1]); long long MAXS=atoll(argv[2]); static unsigned char t[1<<22];
 for(int s=1;s<=S;s++){memset(t,0,sizeof t); int o=1<<20,p=o; t[p++]=1; for(int i=0;i<5;i++){t[p++]=0;t[p++]=1;} p+=s; t[p++]=1; t[p]=1;t[p+1]=0;t[p+2]=1; int st=1; long long n;
  for(n=0;n<MAXS;n++){int b=t[p]; if(st==3&&b==1){printf("%d halt %lld\n",s,n);break;} t[p]=W[st][b]; p+=Dm[st][b]; st=N[st][b]; if(p<o){break;} if(p>=(1<<22)-2){printf("%d far\n",s);break;}}
  if(n==MAXS) printf("%d running\n",s);}
}
