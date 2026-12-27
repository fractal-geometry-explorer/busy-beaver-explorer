/* Every word of n cells (then 0s): one trip from `plc Z> prc W`, head confined right of the region start.
   Counts returns, wrong returns, exits (by state), halts, and runs past LIMIT.
   usage: texh TABLE(12 triples w,d,s; s=-1 halt) PLC PRC Z Y H J0 n LIMIT */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int W[6][2],Dd[6][2],S[6][2];
int main(int argc,char**argv){
  char*t=argv[1]; for(int i=0;i<12;i++){int s=i/2,b=i%2; if(t[3*i]=='-'){S[s][b]=-1;continue;} W[s][b]=t[3*i]-'0'; Dd[s][b]=t[3*i+1]=='R'?1:-1; S[s][b]=t[3*i+2]-'A';}
  char*plc=argv[2],*prc=argv[3]; int Z=argv[4][0]-'A',Y=argv[5][0]-'A',H=atoi(argv[6]); char*j0=argv[7]; int n=atoi(argv[8]); long lim=atol(argv[9]);
  int np=strcmp(plc,"-")?strlen(plc):0, nr=strcmp(prc,"-")?strlen(prc):0, nj=strlen(j0);
  static unsigned char tp[1<<20]; long cnt[5]={0},ex[6]={0};
  for(long w=0;w<(1L<<n);w++){
    memset(tp,0,np+nr+n+8192);
    for(int i=0;i<np;i++) tp[i]=plc[i]-'0'; for(int i=0;i<nr;i++) tp[np+i]=prc[i]-'0';
    for(int i=0;i<n;i++) tp[np+nr+i]=(w>>i)&1;
    int pos=np,st=Z; long k; int res=4;
    for(k=0;k<lim;k++){
      int b=tp[pos]; if(S[st][b]<0){res=2; printf("HALT w=%lx\n",w); break;}
      tp[pos]=W[st][b]; pos+=Dd[st][b]; st=S[st][b];
      if(pos<0){res=3; ex[st]++; break;}
      if(pos==0&&st==Y&&tp[0]==H){ int ok=1; for(int i=0;i<nj;i++) if(tp[i]!=j0[i]-'0') ok=0; res=ok?0:1; break;}
      if(pos>=(1<<20)-2){res=4;break;}
    }
    cnt[res]++;
  }
  printf("n=%d ret=%ld wrong=%ld halt=%ld exit=%ld over=%ld exits:",n,cnt[0],cnt[1],cnt[2],cnt[3],cnt[4]);
  for(int s=0;s<6;s++) printf(" %c:%ld","ABCDEF"[s],ex[s]); printf("\n"); return 0;}
