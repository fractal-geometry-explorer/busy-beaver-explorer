// Perturb the lengths of the (10)^k runs (k>=2) of real configurations by up to +-D and run on.
// usage: perturb SAMPLE_RANGE SAMPLES STEPS D SIDE(1 right, 2 left, 3 both) words_out.txt
// perturb sea lengths in the right part (or left part) of real configs and simulate
#include <bits/stdc++.h>
using namespace std;
long long COLL=1;
int W[6][2]={{1,0},{0,0},{1,1},{0,-1},{1,0},{1,1}};
int M[6][2]={{1,1},{-1,1},{-1,-1},{-1,0},{-1,-1},{1,-1}};
int N[6][2]={{1,1},{2,0},{4,3},{4,-1},{5,2},{0,1}};
mt19937_64 rng(7);
string perturb(const string& w,int maxd){ // change lengths of runs (10)^k k>=2
  string out; size_t i=0;
  while(i<w.size()){ size_t j=i; int k=0; while(j+1<w.size() && w[j]=='1'&&w[j+1]=='0'){k++;j+=2;}
    if(k>=2){ int nk=max(1,k+(int)(rng()%(2*maxd+1))-maxd); for(int q=0;q<nk;q++) out+="10"; i=j; }
    else { out+=w[i]; i++; } }
  return out;
}
unordered_set<string> words; int KT=1;
string tok(const vector<char>& t,long a,long b){ string out; long q=a; while(q<=b){ long k=0,z=q; while(z+1<=b && t[z]==1&&t[z+1]==0){k++;z+=2;} if(k>=KT){out+='A';q=z;continue;} out+=char('0'+t[q]); q++; if(out.size()>400) break;} return out; }
long long simulate(const string& left,const string& right,int s,long long steps,long long &where){
  long pad=4000000; vector<char> t(left.size()+right.size()+2*pad,0); long p=pad; for(char c:left) t[p++]=c-'0'; long h=p; for(char c:right) t[p++]=c-'0'; p=h;
  long hi=h+right.size()-1; for(long long i=0;i<steps;i++){ if(p>hi) hi=p; if(i%COLL==0) words.insert(tok(t,p,hi)); int r=t[p]; if(N[s][r]<0){where=p-h; return i;} t[p]=W[s][r]; p+=M[s][r]; s=N[s][r]; if(p<=0||p>=(long)t.size()-1) return -2; }
  return -1;
}
int main(int argc,char**argv){
  long long NN=atoll(argv[1]); int samples=atoi(argv[2]); long long S=atoll(argv[3]); int maxd=atoi(argv[4]); int side=atoi(argv[5]);
  const long SZ=1<<23; vector<char> t(SZ,0); long p=SZ/2,lo=p,hi=p; int s=0;
  vector<long long> times; for(int i=0;i<samples;i++) times.push_back(rng()%NN); sort(times.begin(),times.end());
  size_t k=0; int tested=0,halts=0;
  for(long long i=0;i<NN && k<times.size();i++){
    while(k<times.size() && times[k]==i){ string L,R; for(long j=lo;j<p;j++) L+=char('0'+t[j]); for(long j=p;j<=hi;j++) R+=char('0'+t[j]);
      string L2=L,R2=R; if(side&1) R2=perturb(R,maxd); if(side&2) L2=perturb(L,maxd);
      long long where=0; long long h=simulate(L2,R2,s,S,where); tested++;
      if(h>=0){ halts++; if(halts<=6) printf("HALT after %lld (t=%lld state %c): L=...%s R=%s...\n",h,i,'A'+s,L2.substr(max(0,(int)L2.size()-50)).c_str(),R2.substr(0,70).c_str()); }
      k++; }
    int r=t[p]; t[p]=W[s][r]; p+=M[s][r]; s=N[s][r]; lo=min(lo,p); hi=max(hi,p);
  }
  printf("tested %d halts %d\n",tested,halts); FILE*f=fopen(argv[6],"w"); for(auto&w:words) fprintf(f,"%s\n",w.c_str()); fclose(f);
}
