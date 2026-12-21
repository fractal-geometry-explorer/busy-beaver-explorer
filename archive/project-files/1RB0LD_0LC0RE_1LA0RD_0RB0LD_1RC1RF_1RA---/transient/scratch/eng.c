// eng.c: per overflow: engine (busiest C cell) during the transient window [tov+ret, tov+lset] and after
// [tov+lset, tov+lset+30000]; the right part at the first engine C-visit after the head is back.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int W[6][2]={{1,0},{0,0},{1,0},{0,0},{1,1},{1,0}};
int M[6][2]={{1,-1},{-1,1},{-1,1},{1,-1},{1,1},{1,0}};
int N[6][2]={{1,3},{2,4},{0,3},{1,3},{2,5},{0,-1}};
#define SZ 400000
#define OFF 150000
unsigned char tp[SZ]; static int cntA[SZ], cntB[SZ];
static char s[300000], tstr[5000];
int rparse(int st,int hi){ int i=st;
  while(i<=hi){ if(i+4<=hi+1 && tp[i]==1&&tp[i+1]==0&&tp[i+2]==1&&tp[i+3]==0){ i+=4; continue; }
    if(i+3<=hi+1 && ((tp[i]==0&&tp[i+1]==1&&tp[i+2]==0)||(tp[i]==1&&tp[i+1]==1&&tp[i+2]==0)||(tp[i]==1&&tp[i+1]==0&&tp[i+2]==0))){ i+=3; continue;}
    break; }
  return i; }
int main(int argc,char**argv){
  FILE*f=fopen(argv[1],"r"); FILE*g=fopen(argv[2],"r"); int i1=atoi(argv[3]);
  char T[4],st[4]; int lo,pos; long long e1; char gl[2000];
  for(int li=0; fscanf(f,"%s %s %d %d %s %lld %s",T,tstr,&lo,&pos,st,&e1,s)==7; li++){
    if(!fgets(gl,sizeof gl,g)) break; if(li>=i1)break;
    long long lset=atoll(strstr(gl,"lset=")+5); if(lset<0){ printf("%d unsettled\n",li); continue; }
    memset(tp,0,sizeof tp); memset(cntA,0,sizeof cntA); memset(cntB,0,sizeof cntB);
    int L=strlen(s); for(int k=0;k<L;k++) tp[OFF+lo+k]=s[k]-'0';
    int q=st[0]-'A'; int p=OFF+pos; int mn=OFF+lo, mx=OFF+lo+L-1; int B0=p;
    long long tov=-1, tret=-1; int lpn=0; long long lpt[8]; int lpp[8];
    for(long long t=0;;t++){
      int c=tp[p];
      if(q==5&&c){printf("HALT\n");break;}
      if(tov>=0 && q==2&&c==0&&tp[p+1]&&tp[p+2]&&tp[p-1]&&!tp[p-2]&&tp[p-3] && lpn<8){ lpt[lpn]=t-tov; lpp[lpn++]=p; }
      if(tov>=0 && tret<0 && p>=B0-40) tret=t-tov;
      if(tov>=0 && tret>=0 && q==2){ long long u=t-tov; if(u<lset) cntA[p]++; else if(u<lset+30000) cntB[p]++; else break; }
      tp[p]=W[q][c]; p+=M[q][c]; q=N[q][c]; if(p<mn){mn=p; if(tov<0) tov=t;} if(p>mx)mx=p;
    }
    int ba=0,bb=0; for(int k=0;k<SZ;k++){ if(cntA[k]>cntA[ba])ba=k; if(cntB[k]>cntB[bb])bb=k; }
    printf("%d tov=%lld ret=%lld lset=%lld Btr=%+d Bpost=%+d nC=%d/%d LP2",li,tov,tret,lset,ba-B0,bb-B0,cntA[ba],cntB[bb]);
    for(int k=0;k<lpn;k++) printf(" %lld@%+d",lpt[k],lpp[k]-ba);
    printf("\n"); fflush(stdout);
  }
}
