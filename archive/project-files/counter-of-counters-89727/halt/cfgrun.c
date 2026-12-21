// each line: LEFT|RIGHT cells; head on first RIGHT cell in state E; blank around
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define W (1<<22)
static unsigned char tape[W];
static const int wr[6][2]={{1,1},{1,0},{1,0},{0,1},{1,-1},{0,0}};
static const int mv[6][2]={{1,1},{-1,-1},{1,-1},{1,1},{1,0},{1,-1}};
static const int nx[6][2]={{1,5},{2,5},{3,1},{0,4},{3,-1},{2,0}};
int main(int argc,char**argv){ long cap=atol(argv[1]); int st0=atoi(argv[2]); char line[8192];
 while(fgets(line,sizeof line,stdin)){ line[strcspn(line,"\n")]=0; memset(tape,0,W);
  long i=W/2,pos=0; for(char*p=line;*p;p++){ if(*p=='|'){pos=i;continue;} tape[i++]=*p-'0'; }
  int st=st0; long s; for(s=0;s<cap;s++){int r=tape[pos]; if(st==4&&r==1)break; tape[pos]=wr[st][r]; int d=mv[st][r]; st=nx[st][r]; pos+=d; if(pos<2||pos>W-2){s=-2;break;}}
  printf("%s : %s %ld\n",line,s==cap?"run":(s<0?"edge":"HALT"),s);} }
