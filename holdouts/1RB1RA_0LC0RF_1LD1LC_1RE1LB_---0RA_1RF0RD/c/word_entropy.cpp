// The word W after VISITS visits (the run of ones is taken as endless): different pieces of k cells in its finished part, and the information of
// one more cell when the k-1 before it are known.  Writes W to W.txt.   ./word_entropy 3e7      (1.5 minutes)
#include <bits/stdc++.h>
using namespace std;typedef unsigned char u8;
static const int Tw[6][2]={{1,1},{0,0},{1,1},{1,1},{9,0},{1,0}},Tm[6][2]={{1,1},{-1,1},{-1,-1},{1,-1},{0,1},{1,1}},Tn[6][2]={{1,0},{2,5},{3,2},{4,1},{0,0},{5,3}};
int main(int c,char**v){long V=atof(v[1]);vector<u8>t(6000000,1);const int O=2000000;for(int i=0;i<=O;i++)t[i]=0;long h=O,q=2,fr=O+1;long vis=0;
 while(vis<V){if(q==0&&h>=fr){vis++;long f=h;while(t[f-1])f--;h=f-1;q=2;continue;}int x=t[h];if(Tw[q][x]==9){puts("halt");return 0;}if(h>=fr)fr=h+1;t[h]=Tw[q][x];h+=Tm[q][x];q=Tn[q][x];}
 long f=fr;while(t[f-1])f--;printf("visits %ld W grown %ld loss-rate %.5f\n",vis,f-O,(f-O)/(double)vis);
 double pH=0,pc=0;long lo=O+2000,hi=f-3000;for(int k=1;k<=16;k++){vector<int>n(1u<<k,0);unsigned w=0;for(long i=lo;i<hi;i++){w=(w<<1|t[i])&((1u<<k)-1);if(i-lo>=k-1)n[w]++;}double H=0;long d=0,N=hi-lo-k+1;for(int x:n)if(x){d++;H-=x/(double)N*log2(x/(double)N);}printf("k=%d words %ld ratio %.3f cond entropy %.5f\n",k,d,pc?d/pc:0,H-pH);pH=H;pc=d;}
 FILE*g=fopen("W.txt","w");for(long i=O;i<f;i++)fputc(48+t[i],g);fclose(g);}
