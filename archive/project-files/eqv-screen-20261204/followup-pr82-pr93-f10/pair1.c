/* pair1: read lines "q_state cells head" for machine X and "q cells head" for Y (two lines per case);
   run each until halt, or until it makes a new right record after having made a new left record (one round trip),
   or MAX steps. Print outcome per machine: H steps | T steps state tape | X */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define W (1<<22)
static unsigned char t[W];
static void parse(const char*M,int wr[8][2],int dr[8][2],int nx[8][2]){int ns=(strlen(M)+1)/7; for(int s=0;s<ns;s++)for(int y=0;y<2;y++){const char*q=M+7*s+3*y; if(q[2]=='-'){nx[s][y]=-1;}else{wr[s][y]=q[0]-'0';dr[s][y]=q[1]=='R'?1:-1;nx[s][y]=q[2]-'A';}}}
int main(int c,char**v){ int wr[2][8][2],dr[2][8][2],nx[2][8][2]; parse(v[1],wr[0],dr[0],nx[0]); parse(v[2],wr[1],dr[1],nx[1]); long long MAX=atoll(v[3]);
  static char cells[W]; char st[4]; long long head; int which=0;
  while(scanf("%3s %s %lld",st,cells,&head)==3){ int m=which; which^=1;
    memset(t,0,W); long long n=strlen(cells), off=W/2-n/2; for(long long i=0;i<n;i++) t[off+i]=cells[i]-'0';
    long long h=off+head, lo=off, hi=off+n-1; int q=st[0]-'A'; int leftdone=0; long long i; int res=0;
    for(i=0;i<MAX;i++){ int y=t[h]; int nq=nx[m][q][y]; if(nq<0){res=1;break;} t[h]=wr[m][q][y]; h+=dr[m][q][y]; q=nq;
      if(h<lo){lo=h; leftdone=1;} else if(h>hi){hi=h; if(leftdone){res=2;break;}} if(h<2||h>W-3){res=3;break;} }
    if(res==1) printf("H %lld\n",i); else if(res==2){ printf("T %lld %c %lld ",i+1,'A'+q,h-lo); for(long long p=lo;p<=hi;p++)putchar('0'+t[p]); putchar('\n'); } else printf("X %d\n",res);
    fflush(stdout);
  }
}
