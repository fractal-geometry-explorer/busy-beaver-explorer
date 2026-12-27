// Is there a small finite automaton that proves non-halting for all four machines with this table at once?
// Exhaustive search over deterministic automata that read the gap side of the tape, from its far end towards the head,
// one gap (1, 2, 3 or 4) per move; a gap of any other size counts as leaving the set.  The block side is left to the
// least set of (automaton state, machine state) pairs from which a halt could follow (finite automata reduction).
// Automata are built lazily along the four real runs (400,000 steps each), so an automaton is refused as soon as the
// part already fixed lets one of the four starts reach a halt.
// usage: gapdfa STATES SECONDS 4      (env PP, PK: do share PK of PP of the work, to split a search over cores)
// "none" with a time below SECONDS means the search ran to the end; 6 states take about 7 minutes on 4 cores.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64;
const char*M="1RB0RC_1LC1LA_1RD0LB_1RE1RC_1RA0RF_1RC---"; // gaps are on the right; mirrored below
int W[12],V[12],X[12];int n;double lim;
int Z=5,side=0,WR=2,maxg=4;/* side 1: blocks; count wraps Z -> WR */ // ctx: 0 = blank, 1 = dead, 2+q*Z+z  (z zeros since the last 1, 0..4)
int C,H,NN;static vector<vector<u64>> A[2];static vector<vector<int>> out[2],inn[2];int B;
vector<array<int,2>> D; // cell DFA, -1 undefined
vector<array<int,3>> trail;size_t head=0;bool bad=false;vector<char>acc;vector<int>acl;
int starts[4]={0,1,2,4};int ns; // reference states the four machines start in
inline void add(int p,int r,int x){u64&w=A[r][p][x>>6];u64 b=1ull<<(x&63);if(!(w&b)){w|=b;trail.push_back({p,r,x});}}
void setacc(int p){vector<int>st;if(acc[p])return;acc[p]=1;acl.push_back(p);st.push_back(p);while(st.size()){int x=st.back();st.pop_back();for(int q:inn[0][x])if(!acc[q]){acc[q]=1;acl.push_back(q);st.push_back(q);}}}
bool sat(){while(head<trail.size()){auto[p,a,x]=trail[head++];out[a][p].push_back(x);inn[a][x].push_back(p);if(a==0&&acc[x])setacc(p);
  if(p!=H){int q=p/6,T=p%6;if(D[q][a]>=0)for(int i=0;i<12;i++)if(X[i]==T&&V[i]==-1){auto&o=out[W[i]][x];for(size_t k=0;k<o.size();k++)add(D[q][a]*6+i/2,i&1,o[k]);}}
  for(int i=0;i<12;i++)if(X[i]>=0&&V[i]==-1&&W[i]==a)for(int b=0;b<2;b++){auto&o=inn[b][p];for(size_t k=0;k<o.size();k++){int z=o[k];if(z!=H&&z%6==X[i]&&D[z/6][b]>=0)add(D[z/6][b]*6+i/2,i&1,x);}}
  for(int j=0;j<ns;j++)if(acc[0*6+starts[j]])return false;}
 return true;}
// define cell transition D[q][b]=t and add what follows
void defi(int q,int b,int t){D[q][b]=t;for(int i=0;i<12;i++)if(X[i]>=0&&V[i]==1&&W[i]==b)add(q*6+i/2,i&1,t*6+X[i]);
 for(int i=0;i<12;i++)if(X[i]>=0&&V[i]==-1){auto&o=out[b][q*6+X[i]];for(size_t k=0;k<o.size();k++){auto&o2=out[W[i]][o[k]];for(size_t l=0;l<o2.size();l++)add(t*6+i/2,i&1,o2[l]);}}}
void undo(size_t t0,size_t a0){while(trail.size()>t0){auto[p,a,x]=trail.back();trail.pop_back();A[a][p][x>>6]&=~(1ull<<(x&63));if(head>trail.size()){head=trail.size();out[a][p].pop_back();inn[a][x].pop_back();}}
 while(acl.size()>a0){acc[acl.back()]=0;acl.pop_back();}}
vector<array<int,2>> trie; // parent, gap in order of first visit
vector<int> lab;int del[32][20];long fins=0;long nodes=0;int dep=0,SP=9,PP=1,PK=0;long pc=0;clock_t t0;int used=1;int best=0;bool found=false;
void finish(){fins++; // everything still undefined is dead
 size_t a=trail.size(),b=acl.size();vector<array<int,2>> u;for(int q=0;q<used;q++)for(int g=side?0:1;g<Z;g++)if(del[q][g]<0)u.push_back({q,g});
 for(auto&e:u){del[e[0]][e[1]]=99;defi(2+e[0]*Z+e[1],!side,1);}
 bool ok=sat();if(ok){found=true;printf("FOUND n=%d nodes %ld\n",n,nodes);for(int q=0;q<used;q++){for(int g=side?0:1;g<Z;g++)printf("%d ",del[q][g]==99?-1:del[q][g]);puts("");}fflush(stdout);}
 for(auto&e:u){del[e[0]][e[1]]=-1;D[2+e[0]*Z+e[1]][!side]=-1;}undo(a,b);
 if(!ok&&!found&&u.size()){auto e=u[0];int q=e[0],g=e[1];for(int t=-1;t<min(n,used+1)&&!found;t++){if(t<0&&u.size()==1)continue;size_t a=trail.size(),b=acl.size();int u0=used;if(t==used)used++;del[q][g]=t<0?99:t;defi(2+q*Z+g,!side,t<0?1:2+t*Z);if(sat())finish();del[q][g]=-1;D[2+q*Z+g][!side]=-1;undo(a,b);used=u0;}}}
void rec(size_t ptr){if(found||double(clock()-t0)/CLOCKS_PER_SEC>lim)return;if(dep==SP&&(pc++)%PP!=PK)return;nodes++;
 while(ptr<trie.size()){int par=trie[ptr][0],g=trie[ptr][1];int d=del[lab[par]][g];if(d<0)break;lab[ptr]=d;ptr++;}
 if((int)ptr>best){best=ptr;}
 if(ptr>=trie.size()){finish();return;}
 int q=lab[trie[ptr][0]],g=trie[ptr][1];
 for(int t=0;t<min(n,used+1)&&!found;t++){size_t a=trail.size(),b=acl.size();int u0=used;if(t==used)used++;del[q][g]=t;defi(2+q*Z+g,!side,2+t*Z);dep++;if(sat())rec(ptr);dep--;del[q][g]=-1;D[2+q*Z+g][!side]=-1;undo(a,b);used=u0;}
}
int main(int c,char**a){n=atoi(a[1]);lim=atof(a[2]);ns=atoi(a[3]);if(c>4){side=1;Z=atoi(a[4]);WR=atoi(a[5]);maxg=Z-1;}
 for(int i=0;i<12;i++){const char*p=M+(i/2)*7+(i&1)*3;if(p[0]=='-'){X[i]=-1;continue;}W[i]=p[0]-'0';V[i]=(p[1]=='R')==(side==1)?1:-1;X[i]=p[2]-'A';}
 // trie from the runs
 {map<pair<int,int>,int> id;trie.push_back({-1,0});for(int j=0;j<ns;j++){const int L=1<<20;vector<unsigned char>t(L,0);vector<int> nd;/*state per left cell*/int h=L/2,s=starts[j];
  // context of a cell = (trie node or -1 blank, zeros); recomputed on the fly with a stack
  vector<pair<int,int>> st;st.push_back({-1,0});vector<int> cells;
  for(long k=0;k<400000;k++){int i=s*2+t[h];t[h]=W[i];s=X[i];if(V[i]==1){auto q=st.back();pair<int,int> r;if(q.first<0)r=W[i]?make_pair(0,side):q;else if(W[i]==side){int z=q.second+1;if(side&&z==Z)z=WR;r={q.first,z};}else{auto e=id.insert({{q.first,q.second},(int)trie.size()});if(e.second)trie.push_back({q.first,q.second});r={e.first->second,0};}st.push_back(r);h++;}else{h--;if(st.size()>1)st.pop_back();}}}}
 for(auto&e:trie)if(e[0]>=0&&(!side&&(e[1]<1||e[1]>4))){printf("gap %d occurs\n",e[1]);return 1;}
 fprintf(stderr,"n=%d trie %zu\n",n,trie.size());
 C=2+n*Z;H=C*6;NN=H+1;B=(NN+63)/64;for(int r=0;r<2;r++){A[r].assign(NN,vector<u64>(B,0));out[r].resize(NN);inn[r].resize(NN);}D.assign(C,{-1,-1});acc.assign(NN,0);lab.assign(trie.size(),0);memset(del,-1,sizeof del);
 acc[H]=1;add(H,0,H);add(H,1,H);
 for(int i=0;i<12;i++)if(X[i]<0)for(int q=0;q<C;q++)add(q*6+i/2,i&1,H);
 for(int s=0;s<6;s++)for(int r=0;r<2;r++)add(6+s,r,H);
 defi(0,0,0);defi(0,1,2+side);defi(1,0,1);defi(1,1,1);
 for(int q=0;q<n;q++){for(int z=0;z<Z;z++)defi(2+q*Z+z,side,z+1<Z?2+q*Z+z+1:side?2+q*Z+WR:1);if(!side)defi(2+q*Z,1,1);}
 if(getenv("PP")){PP=atoi(getenv("PP"));PK=atoi(getenv("PK"));}
 t0=clock();if(!sat()){puts("root fails");return 1;}
 rec(1);printf("n=%d %s nodes %ld best %d fins %ld time %.1f\n",n,found?"FOUND":"none",nodes,best,fins,double(clock()-t0)/CLOCKS_PER_SEC);}
