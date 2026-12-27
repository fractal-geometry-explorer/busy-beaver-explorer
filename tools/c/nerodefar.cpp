// nerodefar: learn a finite automaton from halting behaviour and check it as a non-halting certificate.
// Two words u, u' (the tape left of the head, read from its far end) are put in one class when, for every state q and
// every right word v of V cells, the runs from (u, q, v) and (u', q, v) agree on "halts within STEPS steps".  Classes are
// found breadth first by appending a cell.  If they are finite in number they form a DFA; the smallest closed right side
// (an NFA) is then computed as in finite automata reduction, and PROOF is printed only if blank tape is outside it, so
// a wrong guess of the classes can never give a wrong PROOF.  Both directions are tried, V = VMIN..VMAX.
//   g++ -O3 -march=native -o nerodefar nerodefar.cpp;  ./nerodefar STEPS VMIN VMAX MAXCLASSES [std] < machines
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64;
int W[6][2],D[6][2],Q[6][2]; const int N=40000; static unsigned char T[N]; long MX;
bool halts(const string&u,int q,int v,int L){int o=N/2,lo=o-(int)u.size(),hi=o+L;for(size_t i=0;i<u.size();i++)T[o-1-i]=u[u.size()-1-i]-'0';for(int i=0;i<L;i++)T[o+i]=(v>>i)&1;
 int p=o;bool h=false;for(long k=0;k<MX;k++){int b=T[p];if(Q[q][b]<0){h=true;break;}T[p]=W[q][b];p+=D[q][b];q=Q[q][b];if(p<lo)lo=p;if(p>hi)hi=p;if(p<5||p>N-5)break;}
 memset(T+lo-1,0,hi-lo+3);return h;}
void load(const string&m){for(int i=0;i<6;i++)for(int b=0;b<2;b++){string t=m.substr(7*i+3*b,3);if(t[0]=='-'){Q[i][b]=-1;W[i][b]=1;D[i][b]=1;}else{W[i][b]=t[0]-'0';D[i][b]=t[1]=='R'?1:-1;Q[i][b]=t[2]-'A';}}}
bool far_(const vector<array<int,2>>&de){int n=de.size(),B=6*n,S=6*n+1,w=(S+63)/64;vector<u64>R[2];R[0].assign((size_t)S*w,0);R[1]=R[0];
 auto set=[&](int b,int i,int j){R[b][(size_t)i*w+j/64]|=1ull<<(j%64);};for(int b=0;b<2;b++)set(b,B,B);
 for(int c=0;c<n;c++)for(int q=0;q<6;q++)for(int b=0;b<2;b++){if(Q[q][b]<0)set(b,6*c+q,B);else if(D[q][b]>0)set(b,6*c+q,6*de[c][W[q][b]]+Q[q][b]);}
 vector<u64>Y(w);bool ch=true;int it=0;while(ch&&it++<400){ch=false;for(int q=0;q<6;q++)for(int b=0;b<2;b++)if(Q[q][b]>=0&&D[q][b]<0)for(int c=0;c<n;c++)for(int a=0;a<2;a++){
   fill(Y.begin(),Y.end(),0);u64*r=&R[a][(size_t)(6*c+Q[q][b])*w];for(int k=0;k<w;k++){u64 x=r[k];while(x){int j=__builtin_ctzll(x)+64*k;x&=x-1;u64*z=&R[W[q][b]][(size_t)j*w];for(int t=0;t<w;t++)Y[t]|=z[t];}}
   u64*d=&R[b][(size_t)(6*de[c][a]+q)*w];for(int t=0;t<w;t++)if(Y[t]&~d[t]){d[t]|=Y[t];ch=true;}}}
 if(ch||de[0][0]!=0)return false;
 vector<u64>X(w,0);X[0]|=1;std::set<vector<u64>>vis;while(vis.insert(X).second){if(X[B/64]>>(B%64)&1)return false;fill(Y.begin(),Y.end(),0);for(int k=0;k<w;k++){u64 x=X[k];while(x){int j=__builtin_ctzll(x)+64*k;x&=x-1;u64*z=&R[0][(size_t)j*w];for(int t=0;t<w;t++)Y[t]|=z[t];}}X=Y;}
 return true;}
int main(int c,char**a){MX=atol(a[1]);int v0=atoi(a[2]),v1=atoi(a[3]);size_t mc=atoi(a[4]);int dirs=c>5?1:2;string m;
 while(cin>>m){string mm=m;for(char&x:mm)x=x=='L'?'R':x=='R'?'L':x;string out;bool win=false;
  for(int o=0;o<dirs&&!win;o++){load(o?mm:m);out+=o?" | mir":" std";for(int V=v0;V<=v1;V++){
   auto vec=[&](const string&u){string r;for(int q=0;q<6;q++)for(int v=0;v<(1<<V);v++)r+=halts(u,q,v,V)?'1':'0';return r;};
   unordered_map<string,int>id;vector<string>rep{""};vector<array<int,2>>de;id[vec("")]=0;
   for(size_t i=0;i<rep.size()&&rep.size()<mc;i++){array<int,2>t;for(int b=0;b<2;b++){string u=rep[i]+char('0'+b),x=vec(u);auto it=id.find(x);if(it==id.end()){it=id.emplace(x,rep.size()).first;rep.push_back(u);}t[b]=it->second;}de.push_back(t);}
   bool closed=de.size()==rep.size();bool ok=closed&&far_(de);out+=" v"+to_string(V)+":"+to_string(rep.size())+(closed?(ok?"PROOF":"closed"):"open");if(ok){win=true;break;}if(!closed)break;}}
  printf("%s%s\n",m.c_str(),out.c_str());fflush(stdout);}
}
