// Looks for a tape that halts: the real left side and window at a turning point (turns.txt, from c/turns.c), then a stream
// drawn so that every 16 neighbouring cells occur in the real stream (r1.txt, r2.txt, r3.txt, from c/stream_dump.c with
// BEHIND), LEN cells from the head to the right end.  Of a pool of streams it keeps those that the window eats furthest and
// draws the rest of their cells again.  Prints the first halt and writes it to haltLEN.txt: trips, steps, distance to the
// right end at the first return, left side, right side.
//     g++ -O2 -pthread -o eaten eaten.cpp && ./eaten 300 6000 400 220 11       LEN POOL ROUNDS TRIPS SEED (3 minutes)
#include <bits/stdc++.h>
using namespace std; typedef long long ll;
const char*M="1RB1LD_1RC0RC_1LD0RE_0LB0LA_0RF1LA_---1RC";
int W[6][2],D[6][2],S[6][2];const int n=16;int LEN,TR;set<string>G;string tail;map<string,string>toTail;mt19937 rg;vector<string>TL,TR0;
struct C{int i;string R;int mn=99999,trip=0,first=0;bool halt=false;ll steps=0;};
bool walk(string&s){ // extend to exactly LEN cells including the tail
 while(1){string k=s.substr(s.size()-(n-1));auto f=toTail.find(k);if(f==toTail.end())return false;int need=(int)(f->second.size()+tail.size()-(n-1));int room=LEN-(int)s.size()-need;if(room<=0){if(room<-25)return false;s+=f->second+tail.substr(n-1);return true;}
  string o;for(char b:{'0','1'})if(G.count(k+b)&&toTail.count(k.substr(1)+b))o+=b;if(o.empty())return false;s+=o[rg()%o.size()];}}
void run(C&c){static thread_local vector<char>t;ll g=1000;const string&L=TL[c.i];t.assign(g+L.size()+c.R.size()+4*TR+3000,0);for(size_t i=0;i<L.size();i++)t[g+i]=L[i]-'0';ll h=g+L.size();for(size_t i=0;i<c.R.size();i++)t[h+i]=c.R[i]-'0';
 ll hi=h+c.R.size()-1,k=0,turn=h;int nn=0,q=0;c.mn=99999;c.halt=false;c.first=0;
 while(nn<TR){int b=t[h];if(S[q][b]<0){c.halt=h>=hi;c.trip=nn;break;}t[h]=W[q][b];h+=D[q][b];q=S[q][b];k++;if(h<turn)turn=h;if(h<1000)break;
  if(h>hi){hi=h;if(turn<hi-12){int N=hi-turn;if(nn==1)c.first=N;if(nn&&N<c.mn){c.mn=N;c.trip=nn;}nn++;}turn=h;}}
 c.steps=k;}
int main(int c,char**v){for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*p=M+s*7+r*3;if(p[0]=='-')S[s][r]=-1;else{W[s][r]=p[0]-'0';D[s][r]=p[1]=='R'?1:-1;S[s][r]=p[2]-'A';}}
 LEN=atoi(v[1]);int pool=atoi(v[2]),rounds=atoi(v[3]);TR=atoi(v[4]);rg.seed(atoi(v[5]));vector<string>ws;for(int i=1;i<=3;i++){ifstream f("r"+to_string(i)+".txt");string a,b,x,w;f>>a>>b>>x>>w;ws.push_back(w);}
 for(auto&w:ws)for(size_t i=0;i+n<w.size();i++)G.insert(w.substr(i,n));tail=ws[0].substr(ws[0].size()-40);
 {string a=tail.substr(0,n-1);toTail[a]="";deque<string>q{a};while(q.size()){string x=q.front();q.pop_front();for(char b:{'0','1'}){string g=string(1,b)+x;if(G.count(g)){string y=g.substr(0,n-1);if(!toTail.count(y)){toTail[y]=string(1,g.back())+toTail[x];q.push_back(y);}}}}}
 {ifstream f("turns.txt");string a,b,l,r;while(f>>a>>b>>l>>r){int m=0;for(int i=0;i+n<=(int)r.size()-1;i++)if(!G.count(r.substr(i,n)))m=i+1;if(m<60){TL.push_back(l);TR0.push_back(r.substr(0,m+n));}}printf("turns used %zu\n",TL.size());}
 auto fresh=[&](C&x){do{x.i=rg()%TL.size();x.R=TR0[x.i];}while(!walk(x.R));};
 vector<C>P(pool);for(auto&x:P)fresh(x);
 for(int r=0;r<rounds;r++){vector<thread>T;for(int j=0;j<4;j++)T.emplace_back([&,j]{for(size_t i=j;i<P.size();i+=4)run(P[i]);});for(auto&x:T)x.join();
  for(auto&x:P)if(x.first<LEN-60&&!x.halt)x.mn=9999;
  for(auto&x:P)if(x.halt){printf("HALT round %d len %zu trip %d first %d steps %lld turn %d\n",r,x.R.size(),x.trip,x.first,x.steps,x.i);ofstream f("halt"+to_string(LEN)+".txt",ios::app);f<<x.trip<<" "<<x.steps<<" "<<x.first<<" "<<TL[x.i]<<" "<<x.R<<"\n";if(x.first>=LEN-60)return 0;x.mn=9999;}
  sort(P.begin(),P.end(),[](const C&a,const C&b){return a.mn<b.mn;});{set<string>sR;vector<C>u,d;for(auto&x:P)(sR.insert(x.R.substr(0,max(0,(int)x.R.size()-x.mn+20))).second?u:d).push_back(x);u.insert(u.end(),d.begin(),d.end());P=u;} int top=max(8,pool/12);
  if(r%4==0){printf("round %d best N %d (trip %d first %d) top %d med %d\n",r,P[0].mn,P[0].trip,P[0].first,P[top].mn,P[pool/2].mn);fflush(stdout);}
  for(int i=top;i<pool;i++){if(rg()%10==0){C x;fresh(x);P[i]=x;continue;}for(int tries=0;tries<20;tries++){C x=P[rg()%top];int e=(int)x.R.size()-x.mn;int keep=e+(int)(rg()%340)-280;keep=max(keep,(int)TR0[x.i].size());keep=min(keep,(int)x.R.size()-45);if(keep<(int)TR0[x.i].size())keep=TR0[x.i].size();x.R.resize(keep);if(walk(x.R)){P[i]=x;break;}}}}
}
