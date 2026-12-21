// decoupling test for a right DFA: swap right parts between real configs with the same (state, DFA class)
#include <bits/stdc++.h>
using namespace std;
int W[6][2]={{1,0},{0,0},{1,1},{0,-1},{1,0},{1,1}};
int M[6][2]={{1,1},{-1,1},{-1,-1},{-1,0},{-1,-1},{1,-1}};
int N[6][2]={{1,1},{2,0},{4,3},{4,-1},{5,2},{0,1}};
vector<array<int,2>> T;
int cls(const string& right){ int r=0; for(int i=(int)right.size()-1;i>=0;i--) r=T[r][right[i]-'0']; return r; }
unordered_set<string> words;
string tok(const vector<char>& t,long a,long b){ string out; long q=a; while(q<=b){ long k=0,z=q; while(z+1<=b && t[z]==1&&t[z+1]==0){k++;z+=2;} if(k>=1){out+='A';q=z;continue;} out+=char('0'+t[q]); q++; if(out.size()>300) break;} return out; }
long long simulate(string left,string right,int s,long long steps){
  // tape: left + right, head at left.size()
  int pad=steps>1000000?1000000:steps; 
  vector<char> t(left.size()+right.size()+2*pad+10,0); long p=pad; for(char c:left) t[p++]=c-'0'; long h=p; for(char c:right) t[p++]=c-'0';
  p=h;
  long hi=h+right.size()-1; for(long long i=0;i<steps;i++){ if(p>hi)hi=p; words.insert(tok(t,p,hi)); int r=t[p]; if(N[s][r]<0) return i; t[p]=W[s][r]; p+=M[s][r]; s=N[s][r]; if(p<=0||p>=(long)t.size()-1) return -2; }
  return -1;
}
int main(int argc,char**argv){
  FILE*f=fopen(argv[1],"r"); char m[100]; int mir,n; if(fscanf(f,"%s %d %d",m,&mir,&n)!=3) return 1; T.resize(n);
  for(int i=0;i<n;i++) if(fscanf(f,"%d %d",&T[i][0],&T[i][1])!=2) return 1;
  long long NN=atoll(argv[2]); int samples=atoi(argv[3]); long long S=atoll(argv[4]);
  const long SZ=1<<22; vector<char> t(SZ,0); long p=SZ/2,lo=p,hi=p; int s=0;
  mt19937_64 rng(1); vector<long long> times; for(int i=0;i<samples;i++) times.push_back(rng()%NN); sort(times.begin(),times.end());
  struct Cfg{int s; string L,R; int c; long long t;}; vector<Cfg> cf; size_t k=0;
  for(long long i=0;i<NN && k<times.size();i++){
    while(k<times.size() && times[k]==i){ string L,R; for(long j=lo;j<p;j++) L+=char('0'+t[j]); for(long j=p;j<=hi;j++) R+=char('0'+t[j]);
      cf.push_back({s,L,R,cls(R),i}); k++; }
    int r=t[p]; t[p]=W[s][r]; p+=M[s][r]; s=N[s][r]; lo=min(lo,p); hi=max(hi,p);
  }
  if(argc>5){ // random words from grammar file: H list ; S list
    vector<string> HS={"","0","00","000","001","0011","01","011","1","11","111"}, SS={"0","1","11"};
    int tested=0,halts=0;
    for(auto&c:cf){ for(int tries=0;tries<2000;tries++){ string w=HS[rng()%HS.size()]; int ns=rng()%6; for(int j=0;j<ns;j++){ int a=1+rng()%8; for(int q=0;q<a;q++) w+="10"; w+=SS[rng()%SS.size()]; } int a=1+rng()%8; for(int q=0;q<a;q++) w+="10";
        if(cls(w)!=c.c) continue; tested++; long long h=simulate(c.L,w,c.s,S);
        if(h>=0){ halts++; if(halts<=8) printf("HALT after %lld: state %c left(t=%lld)=...%s | real right=%s... | fake=%s\n",h,'A'+c.s,c.t,c.L.substr(max(0,(int)c.L.size()-30)).c_str(),c.R.substr(0,40).c_str(),w.c_str()); }
        break; } }
    printf("random tested %d halts %d\n",tested,halts); FILE*fo=fopen("/tmp/i24/sw_words.txt","w"); for(auto&w:words) fprintf(fo,"%s\n",w.c_str()); fclose(fo); return 0; }
  map<pair<int,int>,vector<int>> g; for(int i=0;i<(int)cf.size();i++) g[{cf[i].s,cf[i].c}].push_back(i);
  int tested=0,halts=0,sink=0; 
  for(auto&kv:g){ auto&v=kv.second; if(kv.first.second==n-1) {} 
    for(int a=0;a<(int)v.size() && a<6;a++) for(int b=0;b<(int)v.size() && b<6;b++) if(a!=b){
      tested++; long long h=simulate(cf[v[a]].L,cf[v[b]].R,cf[v[a]].s,S);
      if(h>=0){ halts++; if(halts<=5) printf("HALT after %lld: state %c left(t=%lld)=...%s right(t=%lld)=%s...\n",h,'A'+cf[v[a]].s,cf[v[a]].t,cf[v[a]].L.substr(max(0,(int)cf[v[a]].L.size()-40)).c_str(),cf[v[b]].t,cf[v[b]].R.substr(0,60).c_str()); }
    } }
  printf("groups %zu tested %d halts %d\n",g.size(),tested,halts);
}
