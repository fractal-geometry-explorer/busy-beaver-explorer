// Which step on the way to a halt of levels.cpp is false?  For each state of the way (lines with <- from PROV=1): random sizes, random strings behind,
// and how often the machine halts before the next start with a big front number.  0 above a line with halts: that step forgot something.
//   trail_test sigma.txt KS TRIES < way
#include "runs.h"
typedef vector<int> Wd; enum{T66=20,TW,TF0,TF1,TN,TE};
static int code(const string&s){ const char*n[]={"66","W","F0","F1","N","$"}; for(int i=0;i<6;i++)if(s==n[i])return 20+i; return s=="^"?-1:stoi(s); }
map<Wd,set<int>> g; int KS; mt19937 r(1);
static Wd nx(Wd k,int t){ if(t==TN)return{}; if(k.empty())k={-1}; k.push_back(t); while((int)k.size()>KS)k.erase(k.begin()); return k; }
static ll sz(){ int z=r()%4; return z==0?r()%2:z==1?r()%6:z==2?r()%30:r()%200; }
static It item(string s,ll*v){ int k=0; size_t c=s.find('^'); if(c!=string::npos){k=stoi(s.substr(0,c));s=s.substr(c+1);} ll n=0; size_t i=0; while(i<s.size()){ size_t j=s.find('+',i); if(j==string::npos)j=s.size(); string t=s.substr(i,j-i); if(isalpha(t.back())){ ll m=t.size()>1?stoll(t.substr(0,t.size()-1)):1; n+=m*v[t.back()-'a']; } else n+=stoll(t); i=j+1; } if(!k&&(n==5||n==6))return It{(int)n,1}; return It{k,n}; }
int main(int c,char**a){ KS=atoi(a[2]); ifstream s(a[1]); string ln; while(getline(s,ln)){ size_t i=ln.find(":"); istringstream k(ln.substr(0,i)),v(ln.substr(i+1)); Wd w; string t; while(k>>t)w.push_back(code(t)); v>>t; g[w].insert(code(t)); }
  int n=atoi(a[3]); while(getline(cin,ln)){ istringstream is(ln); string t,w; is>>t>>w; if(w=="back")is>>t; is>>t; string q; is>>q; vector<string> L,P,T; bool dots=false; int st=0; while(is>>t){ if(t=="..|"){dots=true;st=1;continue;} if(t=="|"){st=1;continue;} if(t=="tail"){st=2;continue;} if(t[0]=='(')break; (st==0?L:st==1?P:T).push_back(t); }
    if(dots||q=="H"&&0){ printf("  (open)  %s\n",ln.substr(0,200).c_str()); continue; }
    long h=0,ok=0,lim=0; for(int z=0;z<n;z++){ ll v[26]; for(auto&x:v)x=sz(); V l,p; for(int i=L.size()-1;i>=0;i--){It x=item(L[i],v);pu(l,x.k,x.c);} V x; for(auto&y:P)x.push_back(item(y,v));
      if(!(T.size()&&T[0]=="end")){ Wd k; for(auto&y:T)k.push_back(code(y)); int m=r()%20; for(int i=0;;i++){ auto it=g.find(k); if(it==g.end()||it->second.empty())break; auto&e=it->second; if(i>=m&&e.count(TE))break; if(i>200)break; int u; do{ auto e1=e.begin(); advance(e1,r()%e.size()); u=*e1; }while(u==TE&&e.size()>1); if(u==TE)break; x.push_back(u<18?(u==5||u==6?It{u,1}:It{0,u}):u==T66?It{6,2}:u==TW?It{6,3+sz()}:u==TF0?It{5,2+2*sz()}:u==TF1?It{5,3+2*sz()}:It{0,18+sz()}); k=nx(k,u); } }
      for(int i=x.size()-1;i>=0;i--)pu(p,x[i].k,x[i].c); M m; m.l=l;m.p=p;m.q=q[0]; int e; if(q=="H")m.start(p); for(;;){ e=m.visit(400000); if(e)break; V y=m.p; int P=y.size(),i=0; while(i<P&&(y[P-1-i].k==6||(!y[P-1-i].k&&y[P-1-i].c==4)))i++; if(P>=i+3&&Z(y,i)&&Z(y,i+1)&&!y[P-3-i].k&&y[P-3-i].c>=150&&(!i||y[P-1].c>=3))break; m.start(y); if(m.st>400000){e=2;break;} } if(e==1)h++; else if(e==0)ok++; else lim++; }
    printf("%6ld/%d  %s\n",h,n,ln.substr(0,200).c_str()); } }
