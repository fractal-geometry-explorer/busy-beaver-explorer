// Random tapes of the form seen at the left end of 1RB0LD_1RC1RB_1RD0RA_0LE1LF_---1LA_1LA0LC, run until they halt or time out.
//   g++ -O2 -o random_lists random_lists.cpp && ./random_lists MODE COUNT STEPS SEED
// The tape is a row of alternating stretches 1 0 1 0 .. that meet in a double cell; head in A on the blank cell left of it.
// MODE 0: first stretch 4j+1 cells, the others 4u-1;  1: the others 8u-1;  2: any odd lengths;  3: any lengths.
#include <bits/stdc++.h>
using namespace std; int main(int c,char**a){ const char*M="1RB0LD_1RC1RB_1RD0RA_0LE1LF_---1LA_1LA0LC"; int mode=atoi(a[1]); int nt=atoi(a[2]); long long lim=atoll(a[3]);
 int W[6][2],D[6][2],S[6][2]; for(int i=0;i<6;i++)for(int b=0;b<2;b++){const char*p=M+i*7+3*b; S[i][b]=p[2]=='-'?-1:p[2]-'A';W[i][b]=p[0]-'0';D[i][b]=p[1]=='R'?1:-1;}
 mt19937 g(atoi(a[4])); int N=1<<18; vector<char>T(N); int halts=0; map<int,int> hx;
 for(int it=0;it<nt;it++){ fill(T.begin(),T.end(),0); int k=1+g()%9; vector<int> L; int x; 
   if(mode==0){x=4*(g()%6)+1; for(int i=0;i<k;i++)L.push_back(4*(1+g()%5)-1);} // any u
   if(mode==1){x=4*(g()%6)+1; for(int i=0;i<k;i++)L.push_back(8*(1+g()%3)-1);} // even u
   if(mode==2){x=2*(g()%8)+1; for(int i=0;i<k;i++)L.push_back(2*(g()%8)+1);} // any odd
   if(mode==3){x=1+g()%16; for(int i=0;i<k;i++)L.push_back(1+g()%16);} // any lengths
   int p=N/2; int lo=p; int q=p+1; for(int i=0;i<x;i++)T[q++]=1-(i&1); int last=1-((x-1)&1); for(int l:L){for(int i=0;i<l;i++){T[q++]=last^(i&1);} last=last^((l-1)&1);} 
   int s=0; long long t=0; bool h=false; while(t<lim&&p>8&&p<N-8){int b=T[p]; if(S[s][b]<0){h=true;break;} T[p]=W[s][b];p+=D[s][b];s=S[s][b];t++;}
   if(h){halts++; if(halts<=8){printf("halt t=%lld x=%d:",t,x);for(int l:L)printf(" %d",l);puts("");}} }
 printf("mode %d: %d of %d halt\n",mode,halts,nt); }
