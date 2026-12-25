// Starts 1RB0LF_1LC1RA_0RD1LB_0LA0RE_1RC1RB_---0LD exactly at the rare case of py/list_map.py (n = -1, one run left,
// of length 2 before tail a, or 1 or 2 before tail b) with random numbers elsewhere, and runs it step by step.
//   rare_starts TRIALS SEED STEPS SIZE
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define SZ 200000
static unsigned char T[SZ];static char s[SZ];
int main(int c,char**v){int tr=atoi(v[1]);srand48(atoi(v[2]));long lim=atof(v[3]);int mx=atoi(v[4]);int H=0;long sum=0;
 const char*M="1RB0LF_1LC1RA_0RD1LB_0LA0RE_1RC1RB_---0LD";int w[12],m[12],nn[12];for(int i=0;i<12;i++){const char*t=M+7*(i/2)+3*(i%2);w[i]=t[0]-'0';m[i]=t[1]=='R'?1:-1;nn[i]=t[0]=='-'?-1:t[2]-'A';}
 for(int t=0;t<tr;t++){int L=0;
#define P(z) for(const char*q=z;*q;q++)s[L++]=*q;
#define R(z,k) for(int i=0;i<(k);i++)P(z)
  int d=lrand48()%5;for(int e=0;e<d;e++){int p=3*(lrand48()%mx)-1;if(!L&&p<0)continue;if(p<0){P("0")}else{P("0001")R("001",p)}}
  int j=5+3*(lrand48()%(4*mx));P("0")P("0001")R("001",j)int head=L;int kind=lrand48()%3; // a2, b1, b2
  int k=kind==1?1:2;R("000001",k)P("001")if(kind)P("1111001001")
  memmove(s+head,s+head+1,L-head-1);L--;
  static int lo=0,hi=SZ;memset(T+lo,0,hi-lo);int p=SZ/2-1000,b=p;for(int i=0;i<L;i++)T[b+i]=s[i]=='1';p+=head;int q=2;lo=b-10;hi=b+L+10;long i;
  for(i=0;i<lim&&p>8&&p<SZ-8;i++){int e=2*q+T[p];if(nn[e]<0){H++;printf("halt %ld kind %d j %d d %d\n",i+1,kind,j,d);break;}T[p]=w[e];p+=m[e];q=nn[e];if(p<lo)lo=p;if(p>=hi)hi=p+1;}sum+=i;}
 printf("rare starts %d halts %d steps %ld\n",tr,H,sum);}
