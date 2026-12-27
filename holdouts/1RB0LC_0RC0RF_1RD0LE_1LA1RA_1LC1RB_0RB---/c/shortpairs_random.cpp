/* 1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB---: the part  A | short gates | B  between two long gates, as a finite graph.
   Everything is simulated directly, cell by cell; no fitted rule.
   State: the right part from the long gate A on.  A run (0010)^n with n >= LONG counts as long and is replaced by
   24 or 25 words of the same parity (a visit treats all long blocks of one parity and flag alike); what stands behind
   the second long run cannot influence what is in front of it, so it is replaced by a fixed counter.
   Moves: a visit; and, after at least GAP visits, the arrival of the marker at A (which may have lost a word).      */
/* This version: random arrival times (12 to 211 visits apart) from two short gates with clear joints.
   Usage: shortpairs_random TRIALS SEED LO HI MAXARRIVALS.  g++ -O3 -o shortpairs_random shortpairs_random.cpp */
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
int main(int c,char**v){ int trials=atoi(v[1]); unsigned seed=atoi(v[2]); int lo=atoi(v[3]),hi=atoi(v[4]),MX=atoi(v[5]);
 for(int q=0;q<6;q++)for(int a=0;a<2;a++)if(T[q][a]){W_[q][a]=T[q][a][0]-'0';D_[q][a]=T[q][a][1]=='R'?1:-1;Q_[q][a]=T[q][a][2]-'A';}
 TAIL=rep(30)+"011"; const char*P[5]={"","001010","00","011010","001110"};
 mt19937 r(seed); auto R=[&](int n){return (int)(r()%n);};
 // pair (m,m2) with clear joints; arrivals after GAP..GAP+range visits; until halt, or fewer than two short gates
 for(int m=lo;m<=hi;m++)for(int m2=lo;m2<=hi;m2++){ int H=0,gone=0,un=0,cut=0; double arr=0;
  for(int z=0;z<trials;z++){ S w=part(24+R(2),R(2),part(m,R(2),part(m2,R(2),part(24+R(2),R(2),TAIL)))); int a=0,res=0;
   for(;a<MX&&!res;a++){ int g=GAP+R(200); 
     // short part gone or single: count runs before the second long one
     for(int k=0;k<g&&!res;k++){int x=tick(w); if(x){res=x;break;} if(!canon(w)){res=3;break;}}
     if(res)break; { size_t L=w.size()-TAIL.size()-(size_t)(4*25)-2; size_t head=4*24; if(w.compare(96,4,"0010")==0)head+=4; if(L<=head+6){res=4;break;} }
     S u="001010"+w.substr(4*R(2)); int x=tick(u); if(x){res=x;break;} if(!canon(u)){res=3;break;} w=u; }
   if(res==1)H++; else if(res==4)gone++; else if(res)un++; else cut++; arr+=a; }
  printf("%d,%d halt %d merged %d unread %d still short %d  (arrivals %.0f)\n",m,m2,H,gone,un,cut,arr/trials); fflush(stdout);}
}
