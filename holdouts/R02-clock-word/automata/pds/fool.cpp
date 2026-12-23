// Fooling sets for closed-set (FAR / MITM-DFA) certificates.
// Sample configurations (u, s, v) of the real run from blank tape (u = tape left of the head, v = from the head on).
// Two samples with the same state conflict if a swapped configuration (u_i, s, v_j) or (u_j, s, v_i) halts.
// Samples that pairwise conflict (a clique) must lie in pairwise different rectangles L x {s} x R of any closed set
// that contains the run and no halting configuration, so the clique size bounds (left states) x (right states) below.
// usage: fool TABLE STEPS NSAMPLES CAP SEED
#include <bits/stdc++.h>
using namespace std;
int W[6][2],D[6][2],S[6][2];
struct Cfg{ string u,v; int s; long t; };
bool halts(const string&u,int st,const string&v,long cap){
  static thread_local vector<char> t; long L=u.size()+cap+2; t.assign(L+u.size()+v.size()+cap+4,0);
  // place u ending at L-1, v from L
  memcpy(&t[L-u.size()],u.data(),u.size()); memcpy(&t[L],v.data(),v.size()); long pos=L;
  for(long n=0;n<cap;n++){ int b=t[pos]; if(S[st][b]<0) return true; t[pos]=W[st][b]; pos+=D[st][b]; st=S[st][b]; }
  return false; }
int main(int argc,char**argv){
  const char*TAB=argv[1]; long STEPS=atof(argv[2]); int NS=atoi(argv[3]); long CAP=atof(argv[4]); mt19937_64 rng(atoi(argv[5]));
  for(int s=0;s<6;s++)for(int b=0;b<2;b++){const char*t=TAB+(s*2+b)*3; if(t[0]=='-'){S[s][b]=-1;continue;} W[s][b]=t[0]-'0';D[s][b]=t[1]=='R'?1:-1;S[s][b]=t[2]-'A';}
  // sample times: log-uniform
  vector<long> times; for(int i=0;i<NS;i++){ double x=exp(log(1000.0)+(log((double)STEPS)-log(1000.0))*(rng()%1000000)/1e6); times.push_back((long)x);} sort(times.begin(),times.end());
  long N=1<<22; vector<char> t(2*N,0); long pos=N,lo=N,hi=N; int st=0; size_t k=0; vector<Cfg> cf;
  for(long n=0;n<=STEPS&&k<times.size();n++){
    while(k<times.size()&&times[k]==n){ Cfg c; c.u.assign(&t[lo],&t[pos]); c.v.assign(&t[pos],&t[hi+1]); c.s=st; c.t=n; cf.push_back(c); k++; }
    int b=t[pos]; if(S[st][b]<0){ printf("HALT at %ld\n",n); return 1; } t[pos]=W[st][b]; pos+=D[st][b]; st=S[st][b]; if(pos<lo)lo=pos; if(pos>hi)hi=pos; }
  int n=cf.size(); fprintf(stderr,"%d samples, tape %ld cells\n",n,hi-lo+1);
  vector<vector<char>> cross(n,vector<char>(n,0)); long nh=0,np=0;
  #pragma omp parallel for schedule(dynamic,4) reduction(+:nh,np)
  for(int i=0;i<n;i++) for(int j=0;j<n;j++) if(i!=j&&cf[i].s==cf[j].s){ np++; if(halts(cf[i].u,cf[i].s,cf[j].v,CAP)){ cross[i][j]=1; nh++; } }
  printf("swapped pairs tested %ld, halting within %ld steps: %ld\n",np,CAP,nh);
  for(int s=0;s<6;s++){ vector<int> idx; for(int i=0;i<n;i++) if(cf[i].s==s) idx.push_back(i); if(idx.empty()) continue;
    // greedy clique in the conflict graph, several random orders
    size_t best=0; vector<int> bestc; for(int rep=0;rep<200;rep++){ shuffle(idx.begin(),idx.end(),rng); vector<int> cl; for(int i:idx){ bool ok=true; for(int j:cl) if(!(cross[i][j]||cross[j][i])){ok=false;break;} if(ok) cl.push_back(i);} if(cl.size()>best){best=cl.size();bestc=cl;} }
    long conf=0; for(int i:idx) for(int j:idx) if(i<j&&(cross[i][j]||cross[j][i])) conf++;
    printf("state %c: %zu samples, %ld conflicting pairs, largest clique found %zu",'A'+s,idx.size(),conf,best);
    sort(bestc.begin(),bestc.end()); printf("  (sample times:"); for(size_t q=0;q<bestc.size()&&q<12;q++) printf(" %ld",cf[bestc[q]].t); printf(")\n"); }
}
