/* The right side of 1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC run alone: the tape is the given word of 0s and 1s with
 * blank tape after it, and the head enters at the leftmost cell in state B again and again (all the left side ever
 * does to it). Runs until the first visit to the blank end that ends in B, return sweep included.
 * Prints the visits ("B", "DB", or with "H" for a halt) and then the run lengths of the tape.
 * usage: stepb WORD     used by py/conveyor.py */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static const char*M="1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC";
static int W[6][2],D[6][2],T[6][2];
static unsigned char t[20000];
int main(int c,char**v){const char*w=v[1];int n=strlen(w);for(int i=0;i<n;i++)t[i]=w[i]-'0';
  for(int s=0;s<6;s++)for(int x=0;x<2;x++){const char*p=M+s*7+x*3;if(p[0]=='-'){T[s][x]=-1;continue;}W[s][x]=p[0]-'0';D[s][x]=p[1]=='R'?1:-1;T[s][x]=p[2]-'A';}
  char out[64];int no=0;int done=0;
  while(!done&&no<8){int pos=0,st=1;int visited=0;char first=0;
    while(pos>=0){int x=t[pos];
      if(T[st][x]<0){out[no++]='H';out[no]=0;printf("%s\n",out);return 0;}
      if(pos>=n){ if(!visited){visited=1;first='A'+st;} n=pos+1;}
      t[pos]=W[st][x];int d=D[st][x];st=T[st][x];pos+=d;}
    if(visited){out[no++]=first;if(first=='B')done=1;}
  }
  out[no]=0;printf("%s",out);
  int i=0;while(i<n){int j=i;while(j<n&&t[j]==1)j++;printf(" %d",j-i);i=j+1;}
  printf("\n");return 0;}
