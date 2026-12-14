// build: gcc -O2 -o /tmp/clustersnap tools/defectgas/clustersnap.c
// usage: clustersnap MACHINE L|R STEPS EVERY : tape snapshots; counts 001111 clusters, 1111 and 111 words, and pairs
// (001111 with a 1111 or a 111 starting 4..20 cells after it), ignoring the 12 cells around the head
#include <stdio.h>
#include <stdlib.h>
int W[6][2],D[6][2],S[6][2],H[6][2]; unsigned char*tp;
int run(long s){ if(tp[s-1]||!tp[s]) return 0; long e=s; while(tp[e]) e++; return e-s; }
int main(int argc,char**argv){ char*m=argv[1]; int mir=argv[2][0]=='R'; long long N=atoll(argv[3]),E=atoll(argv[4]);
  for(int i=0;i<6;i++)for(int r=0;r<2;r++){char*t=m+7*i+3*r; if(t[2]=='-'){H[i][r]=1;continue;} H[i][r]=0;W[i][r]=t[0]-'0';D[i][r]=(t[1]=='R'?1:-1)*(mir?-1:1);S[i][r]=t[2]-'A';}
  long L=1L<<28; tp=calloc(L,1); long p=L/2,lo=p,hi=p; int st=0; long long wallc=0,cl=0,w4=0,w3=0,pr4[64]={0},pr3[64]={0},snaps=0;
  for(long long n=0;n<N;n++){int r=tp[p]; if(H[st][r]){printf("HALT\n");return 0;}
    if(n%E==0){ snaps++; for(long s=lo;s<=hi;s++){ if(labs(s-p)<12) continue; int k=run(s); if(k==4) w4++; if(k==3) w3++;
        if(k==4&&!tp[s-2]&&!tp[s-3]){ cl++; if(s-lo<40) wallc++; for(int g=4;g<=20;g++){ long q=s+4+g; if(labs(q-p)<12) continue; int k2=run(q); if(k2==4) pr4[g]++; if(k2==3) pr3[g]++; } } } }
    tp[p]=W[st][r]; p+=D[st][r]; st=S[st][r]; if(p<lo)lo=p; if(p>hi)hi=p; }
  printf("clusters within 40 of the wall %lld\nsnapshots %lld tape %ld: 001111 %lld, 1111 %lld, 111 %lld\npairs 001111+gap+1111 by gap:",wallc,snaps,hi-lo,cl,w4,w3);
  for(int g=4;g<=20;g++) printf(" %d:%lld",g,pr4[g]); printf("\npairs 001111+gap+111 by gap:"); for(int g=4;g<=20;g++) printf(" %d:%lld",g,pr3[g]); printf("\n");
}
