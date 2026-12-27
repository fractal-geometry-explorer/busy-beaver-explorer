/* 1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB---: the part  A | short gates | B  between two long gates, as a finite graph.
   Everything is simulated directly, cell by cell; no fitted rule.
   State: the right part from the long gate A on.  A run (0010)^n with n >= LONG counts as long and is replaced by
   24 or 25 words of the same parity (a visit treats all long blocks of one parity and flag alike); what stands behind
   the second long run cannot influence what is in front of it, so it is replaced by a fixed counter.
   Moves: a visit; and, after at least GAP visits, the arrival of the marker at A (which may have lost a word).      */
/* Usage: shortgraph M1 M2 GAP LIMIT.  M2 = 0: one short gate of 1..M1 words; M2 > 0: two, of 1..M1 and 1..M2 words.
   Joints: 0 nothing, 1 the marker, 2 3 4 the waiting phases.  g++ -O3 -o shortgraph shortgraph.cpp */
#include <bits/stdc++.h>
using namespace std; typedef string S;
static const int LONG=15; static int GAP=12;
static const char*T[6][2]={{"1RB","0LC"},{"0RC","0RF"},{"1RD","0LE"},{"1LA","1RA"},{"1LC","1RB"},{"0RB",0}};
static int W_[6][2],D_[6][2],Q_[6][2]; static long long nt=0;
static S rep(int n){S r;while(n-->0)r+="0010";return r;}
// one visit: 0 ok (w replaced by the next right part), 1 halt, 2 other
static int tick(S&w){ static vector<unsigned char> t; int pad=400; t.assign(w.size()+2+pad,0); t[1]=1; for(size_t i=0;i<w.size();i++)t[i+2]=w[i]-'0';
  int h=2,q=1; nt++;
  for(long k=0;k<5000000;k++){ int a=t[h]; if(!T[q][a])return 1; t[h]=W_[q][a]; h+=D_[q][a]; q=Q_[q][a];
    if(h==0)return 2;
    if(h==1&&q==2&&t[1]&&t[2]){ size_t e=t.size(); while(e>3&&!t[e-1])e--; w="0"; for(size_t i=3;i<e;i++)w+=char('0'+t[i]); return 0;}
    if(h>=(int)t.size()-2)t.resize(t.size()+400,0);} return 2;}
static S TAIL; 
static bool canon(S&w){ size_t p=0; int n=0; while(w.compare(p,4,"0010")==0){p+=4;n++;} if(n<LONG)return false;
  S out=rep(24+(n&1)); size_t i=p;
  for(;;i++){ if(i>=w.size())return false; size_t j=i;int m=0; while(w.compare(j,4,"0010")==0){j+=4;m++;} if(m>=LONG){ out+=w.substr(p,i-p)+rep(24+(m&1)); if(j+1>=w.size()||w[j]!='0'){return false;} out+=w.substr(j,2)+TAIL.substr(1); w=out; return true;} }
}
static S part(int m,int f,const S&x){return rep(m)+"0"+char('0'+f)+x.substr(1);}
struct G{unordered_map<S,int> id; vector<S> st; vector<vector<int>> out; vector<char> bad;} g; // bad:1 halt 2 other
static int node(const S&s){auto it=g.id.find(s); if(it!=g.id.end())return it->second; int k=g.st.size(); g.id[s]=k; g.st.push_back(s); g.out.push_back({}); g.bad.push_back(0); return k;}
// nodes: (state,c) with c = visits since the last arrival, capped at GAP
static S key(const S&s,int c){return s+char('A'+c);}
int main(int c,char**v){ int M1=atoi(v[1]),M2=atoi(v[2]); if(c>3)GAP=atoi(v[3]); size_t LIM=c>4?atol(v[4]):3000000;
 for(int q=0;q<6;q++)for(int a=0;a<2;a++)if(T[q][a]){W_[q][a]=T[q][a][0]-'0';D_[q][a]=T[q][a][1]=='R'?1:-1;Q_[q][a]=T[q][a][2]-'A';}
 TAIL=rep(30)+"011"; const char*P[5]={"","001010","00","011010","001110"};
 vector<pair<S,int>> starts; 
 for(int m1=1;m1<=M1;m1++)for(int f1=0;f1<2;f1++)for(int m2=(M2?1:0);m2<=M2;m2++)for(int f2=0;f2<(M2?2:1);f2++)for(int j1=0;j1<5;j1++)for(int j2=0;j2<5;j2++)for(int j3=0;j3<(M2?5:1);j3++)
  for(int x=0;x<16;x++){ S b=part(24+(x&1),x>>1&1,TAIL); S y=M2?part(m1,f1,S(P[j2])+part(m2,f2,S(P[j3])+b)):part(m1,f1,S(P[j2])+b); S s=part(24+(x>>2&1),x>>3&1,S(P[j1])+y);
   S nm=S("j1=")+to_string(j1)+" m1="+to_string(m1)+"/"+to_string(f1)+" j2="+to_string(j2)+(M2?" m2="+to_string(m2)+"/"+to_string(f2)+" j3="+to_string(j3):S(""));
   S t=s; if(!canon(t)){printf("start not canonical %s\n",nm.c_str());continue;} starts.push_back({nm,node(key(t,0))}); }
 size_t i=0; long halts=0,oth=0; map<S,int> unk;
 for(;i<g.st.size()&&g.st.size()<LIM;i++){ S k=g.st[i]; int cc=k.back()-'A'; k.pop_back(); vector<S> nx; 
   {S w=k; int r=tick(w); if(r){g.bad[i]=r; (r==1?halts:oth)++; continue;} if(!canon(w)){g.bad[i]=3;oth++;if(unk.size()<8)unk[k]++;continue;} {int n=node(key(w,min(cc+1,GAP))); g.out[i].push_back(n);}}
   if(cc>=GAP)for(int d=0;d<2;d++){S w="001010"+k.substr(4*d); int r=tick(w); if(r){int n=node(S("bad")+char('0'+r)+k); g.bad[n]=r; g.out[i].push_back(n);(r==1?halts:oth)++;continue;} if(!canon(w)){int n=node("bad3"+k);g.bad[n]=3;g.out[i].push_back(n);oth++;continue;} {int n=node(key(w,0)); g.out[i].push_back(n);}}
 }
 printf("nodes %zu expanded %zu halting %ld other %ld visits %lld\n",g.st.size(),i,halts,oth,nt);
 size_t N=g.st.size(); vector<vector<int>> in(N); for(size_t a=0;a<N;a++)for(int b:g.out[a])in[b].push_back(a);
 for(int kind=1;kind<=3;kind++){ vector<char> R(N,0); deque<int> q; for(size_t a=0;a<N;a++)if(g.bad[a]==kind){R[a]=1;q.push_back(a);} while(!q.empty()){int a=q.front();q.pop_front();for(int b:in[a])if(!R[b]){R[b]=1;q.push_back(b);}}
  map<S,int> ct,tot; for(auto&s:starts){tot[s.first]++; if(R[s.second])ct[s.first]++;} printf("kind %d (1 halt, 2 no return, 3 unreadable): %zu of %zu start classes reach it\n",kind,ct.size(),tot.size()); if(kind==1)for(auto&e:ct)printf("H %s : %d\n",e.first.c_str(),e.second);
  if(kind==3){int z=0;for(auto&e:ct)if(z++<5)printf("U %s\n",e.first.c_str());} }
 for(auto&u:unk)printf("unreadable %s\n",u.first.substr(90).c_str());
}
