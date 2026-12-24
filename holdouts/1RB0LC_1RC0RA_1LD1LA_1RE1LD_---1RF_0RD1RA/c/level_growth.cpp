// level_growth K SEED SECONDS STEPS   (README step 10)
// event-level closure: levels = random walks on a bigram graph of run classes; simulate from random words; add new bigrams; report halts that are not (all trivial & overflow)
#include <bits/stdc++.h>
using namespace std; const char*M="1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA"; mt19937 g;
int K=2; int cl(int v){return v<4?v:4+v%4;} int val(int c){ if(c<4)return c; int v=c%4+4*(1+(g()%2?0:g()%4)); return v; }
typedef vector<int> V; // context: last K-1 tokens; -1 start, 9 end
map<V,set<int>> nx; long ngr=0; map<V,string> why;
bool addG(const V&G,bool chk,string w){ bool nw=false; V c(K-1,-1); for(size_t i=0;i<=G.size();i++){ int t=i<G.size()?cl(G[i]):9; if(!nx[c].count(t)){ nw=true; if(!chk){ nx[c].insert(t); ngr++; V k=c;k.push_back(t); why[k]=w; } } c.erase(c.begin()); c.push_back(t); } return nw; }
V gen(){ while(1){ V c(K-1,-1),G; while(1){ auto&s=nx[c]; int n=s.size(); auto it=s.begin(); advance(it,g()%n); if(G.size()>4&&s.count(9)&&g()%2)it=s.find(9); int t=*it; if(t==9)return G; G.push_back(val(t)); c.erase(c.begin());c.push_back(t); if(G.size()>9)break; } } }
static unsigned char t[40000];
int main(int c,char**v){ K=atoi(v[1]); g.seed(atoi(v[2])); double T0=atof(v[3]); int lim=atoi(v[4]);
 for(int r=0;r<10;r++)addG(V{r},false,"start"); // last run empty = value 0 
 auto t0=chrono::steady_clock::now(); long skp=0,sf=0,it=0,halts=0,okh=0,ev=0; map<string,int>H; size_t shown=0;
 while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<T0){ it++; int nw=1+g()%5; V W; if(g()%2){nw|=1;for(int i=0;i<nw;i++)W.push_back(i%2?2+g()%2:1+2*(g()%3));}else for(int i=0;i<nw;i++)W.push_back(1+g()%(g()%3?3:8));
  bool ov=nw%2; for(int i=0;i<nw;i++)if(i%2?(W[i]!=2&&W[i]!=3):W[i]%2==0)ov=false; int m=1+g()%2; bool tr=true; vector<V>L; string R="101"; for(int i=0;i<m;i++){ V G=gen(); L.push_back(G); if(!(G.size()==1&&G[0]<2))tr=false; for(int x:G)R+="0"+string(x,'1'); R+="01"; int ns=i==m-1?2:2+g()%2; while(--ns)R+="01"; }
  bool bad=true; for(auto&G:L){ size_t i=0; while(i<G.size()&&G[i]<2)i++; if(i==G.size())continue; bad=(G[i]==2&&i+1<G.size()); break; }
  if(bad&&ov){skp++;continue;} string l; for(int u:W)l+=string(u,'1')+"0"; l.pop_back(); memset(t,0,sizeof t); int h0=20000,h=h0; for(size_t i=0;i<l.size();i++)t[h0-(int)l.size()+1+i]=l[i]-48; for(size_t i=0;i<R.size();i++)t[h0+1+i]=R[i]-48; int hi=h0+R.size(),q=0; vector<V>fnd; bool halt=false; string desc; int vis=0;
  for(int n=0;n<lim;n++){ if(q==0&&t[h]&&t[h+1]&&!t[h+2]&&t[h+3]&&!t[h+4]&&n){ ev++; // parse: singles then G ... only first level
     int p=h+5; bool good=true; // skip further singles
     while(p<=hi&&t[p]&&!t[p+1])p+=2; 
     // now t[p-1]==0, p at start of G (empty if t[p]==0)
     if(p<hi){ V G; int zz=0; while(p<=hi){ int j=p; while(t[j])j++; int len=j-p; G.push_back(len); p=j+1; if(G.size()>=2&&G[G.size()-1]==1&&G[G.size()-2]==1){G.pop_back();G.pop_back();break;} if(len==0&&t[p]==0&&p<=hi){good=false;break;} if(G.size()>14){good=false;break;} } if(p>hi+1)good=false; if(good&&G.size()&&addG(G,true,""))fnd.push_back(G); } }
   const char*e=M+q*7+t[h]*3; if(e[2]=='-'){halt=true;break;} t[h]=e[0]-48; if(t[h]&&h>hi)hi=h; h+=e[1]=='R'?1:-1; q=e[2]-65; if(h<5||h>39990)break; if(h>hi&&q==2&&!t[h]&&++vis>1)break; }
  string d; for(int u:W)d+=to_string(u)+" "; d+="|"; for(auto&G:L){for(int x:G)d+=" "+to_string(x);d+=" S";}
  if(halt){ halts++; if(!ov)sf++; if(shown<12){shown++; printf("HALT %s\n",d.c_str());} } else for(auto&G:fnd){ string z; for(int x:G)z+=to_string(x)+" "; addG(G,false,d+" => "+z); } }
 printf("skipped %ld, halts from safe words %ld  ",skp,sf); printf("K=%d it %ld events %ld halts %ld ngrams %ld\n",K,it,ev,halts,ngr); int n=0; for(auto&w:why)if(w.second!="start"&&n++<60){ for(int x:w.first)printf("%s ",x==-1?"^":x==9?"$":to_string(x).c_str()); printf("  <- %s\n",w.second.c_str()); } }
