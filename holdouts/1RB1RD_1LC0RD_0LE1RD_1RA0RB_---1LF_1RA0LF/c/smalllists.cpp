// Every short counter list with small counters, run plainly from the left end of the tape (state F on a 0).
//   form 0: first c1 S c2 00 c3 S c4 00 2      form 1: first c1 x c2 y c3 with x, y in {S, 00, 0000}
// (S = 001010000, counter c = (101)^c, four words of bulk before the list, five choices of `first`).
//   g++ -O3 -fopenmp -o /tmp/smalllists smalllists.cpp && /tmp/smalllists 2000000 9 0      steps, counters below, form
#include <bits/stdc++.h>
using namespace std;
int nx[12],wr[12],d[12]; string PRE="000101101101101010100000000010110101010000101000000001010";
int go(const string&t,long N,long&n){ vector<unsigned char> T(24000,0); long p=12000; for(size_t i=0;i<t.size();i++) T[p+1+i]=t[i]-'0'; int s=5; for(n=0;n<N;n++){ int k=2*s+T[p]; if(nx[k]<0) return 1; T[p]=wr[k]; p+=d[k]; s=nx[k]; if(p<5||p>23990) return 2;} return 0; }
int main(int c,char**v){ long N=atol(v[1]); int K=atoi(v[2]); const char*M="1RB1RD1LC0RD0LE1RD1RA0RB---1LF1RA0LF"; for(int i=0;i<12;i++){const char*q=M+3*i; wr[i]=q[0]=='1'; d[i]=q[1]=='R'?1:-1; nx[i]=q[2]=='-'?-1:q[2]-'A';}
 const char*s1[]={"000","00000","000001010000","0001010000","01011"}; const char*sp[]={"001010000","00","0000"};
 auto rep=[](int k){string s;while(k--)s+="101";return s;}; string S="001010000";
 vector<pair<string,string>> J; string bulk; for(int i=0;i<4;i++)bulk+="00000001010";
 int form=atoi(v[3]);
 for(int f=0;f<5;f++)for(int a=0;a<K;a++)for(int b=0;b<K;b++)for(int e=0;e<K;e++){ 
   if(form==0) for(int g=0;g<K;g++) J.push_back({bulk+s1[f]+rep(a)+S+rep(b)+"00"+rep(e)+S+rep(g)+"00"+rep(2), string(s1[f])+" "+to_string(a)+" S "+to_string(b)+" 00 "+to_string(e)+" S "+to_string(g)+" 00 2"});
   else for(int x=0;x<3;x++)for(int y=0;y<3;y++) J.push_back({bulk+s1[f]+rep(a)+sp[x]+rep(b)+sp[y]+rep(e),string(s1[f])+" "+to_string(a)+" "+sp[x]+" "+to_string(b)+" "+sp[y]+" "+to_string(e)}); }
 long h=0; vector<pair<long,string>> R;
 #pragma omp parallel for schedule(dynamic,64)
 for(size_t i=0;i<J.size();i++){ long n; int r=go(PRE+J[i].first,N,n); if(r==1){
  #pragma omp critical
  { h++; R.push_back({n,J[i].second}); } } }
 sort(R.begin(),R.end()); printf("form %d: %ld halts of %zu\n",form,h,J.size()); for(size_t i=0;i<R.size()&&i<14;i++)printf("  %ld: %s\n",R[i].first,R[i].second.c_str()); }
