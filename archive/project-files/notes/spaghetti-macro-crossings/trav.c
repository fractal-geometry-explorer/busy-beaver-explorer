/* per epoch (new extreme at SIDE end): traversals = head moving between the 1/4 and 3/4 points of the tape */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define W (1<<24)
static unsigned char tape[W];
int main(int argc,char**argv){const char*M=argv[1];long long T=atoll(argv[2]);int side=atoi(argv[3]);
 int wr[8][2],dr[8][2],nx[8][2];for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*x=M+7*s+3*r;wr[s][r]=x[0]-'0';dr[s][r]=x[1]=='R'?1:-1;nx[s][r]=(x[2]=='-')?-1:x[2]-'A';}
 long long p=W/2,lo=p,hi=p,mn=p,mx=p;int st=0,saw=0;long ep=0;int zone=0;long tr=0,tot=0;long mxh[2]={0,0};long long wid=0;long eps_with=0;
 for(long long k=0;k<T;k++){int r=tape[p];if(nx[st][r]<0){printf("HALT\n");return 0;}tape[p]=wr[st][r];int d=dr[st][r];st=nx[st][r];p+=d;
  long long w=hi-lo; if(w>40){ if(p<lo+w/4 && zone!=1){ if(zone)tr++; zone=1;} else if(p>hi-w/4 && zone!=2){ if(zone)tr++; zone=2;} }
  if(p<mn)mn=p;if(p>mx)mx=p;if(p<lo){lo=p;if(side==1&&mx>lo+20)saw=1;}if(p>hi){hi=p;if(side==0&&mn<hi-20)saw=1;}
  if(saw){saw=0;mn=mx=p; if(tr>mxh[k>T/2])mxh[k>T/2]=tr; tot+=tr; if(tr>1)eps_with++; tr=0;ep++;}
 }
 printf("%s side=%d epochs=%ld width=%lld total_traversals=%ld epochs_with_2plus=%ld max_trav_per_epoch first_half=%ld second_half=%ld\n",M,side,ep,hi-lo,tot,eps_with,mxh[0],mxh[1]);}
