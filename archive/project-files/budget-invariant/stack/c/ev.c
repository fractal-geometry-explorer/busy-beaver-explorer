/* ev: read lines "n1 m1 n2 m2 ... | r1 r2 ..." (levels nearest first), run H47099 table from G(s,rs) to the next
   G-event, print "s... | rs..." or HALT / EDGE / MAX.  Table 1RB0LD_0RC1RA_1RD1RE_1LA0LE_0RA0RF_1RC---. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define SZ 20000
static int WR[6][2]={{1,0},{0,1},{1,1},{1,0},{0,0},{1,-1}}, MV[6][2]={{1,-1},{1,1},{1,1},{-1,-1},{1,1},{1,0}}, NX[6][2]={{1,3},{2,0},{3,4},{0,4},{0,5},{2,-1}};
unsigned char t[SZ];
int main(){ char line[100000];
 while(fgets(line,sizeof line,stdin)){ int lv[2000],nl=0,rs[2000],nr=0; char*p=line; int side=0;
  for(char*tok=strtok(p," \n");tok;tok=strtok(0," \n")){ if(tok[0]=='|'){side=1;continue;} if(side) rs[nr++]=atoi(tok); else lv[nl++]=atoi(tok);}
  memset(t,0,SZ); int h=SZ/2; int pos=h-1;
  /* levels nearest first: level i = 1^n (01)^m, separated by single 0; write leftwards */
  for(int i=0;i<nl/2;i++){ int n=lv[2*i],m=lv[2*i+1]; if(i>0){t[pos--]=0;} for(int k=0;k<m;k++){t[pos--]=1;t[pos--]=0;} for(int k=0;k<n;k++)t[pos--]=1; }
  int q=2; pos=h; for(int i=0;i<nr;i++){ t[pos++]=0; for(int k=0;k<rs[i];k++){t[pos++]=0;t[pos++]=1;} }
  long st=0; int done=0;
  while(st<2000000){
   if(st>0&&q==2&&t[h]==0&&t[h+1]==0){ /* parse right */
     int hi=SZ-1; while(hi>h&&!t[hi])hi--; int ok=1,i=h; int out[4000],no=0; if(!t[hi]) i=hi+1;
     while(i<=hi){ if(t[i]!=0){ok=0;break;} i++; int r=0; while(i+1<=hi+1 && t[i]==0 && t[i+1]==1){r++;i+=2;} out[no++]=r; }
     if(ok){ /* parse left stack */
       int lo=0; while(lo<h&&!t[lo])lo++; int j=h-1; int L[4000],nL=0;
       while(1){ int m=0; while(j>=1&&t[j]==1&&t[j-1]==0){m++;j-=2;} int n=0; while(j>=0&&t[j]==1){n++;j--;} L[nL++]=n;L[nL++]=m; if(j<lo)break; j--; if(j<lo){break;} }
       for(int k=0;k<nL;k++)printf("%d ",L[k]); printf("|"); for(int k=0;k<no;k++)printf(" %d",out[k]); printf("\n"); done=1; break; }
   }
   int r=t[h]; if(NX[q][r]<0){printf("HALT\n");done=1;break;}
   t[h]=WR[q][r]; h+=MV[q][r]; q=NX[q][r]; st++;
   if(h<2||h>SZ-3){printf("EDGE\n");done=1;break;}
  }
  if(!done)printf("MAX\n"); fflush(stdout);
 }}
