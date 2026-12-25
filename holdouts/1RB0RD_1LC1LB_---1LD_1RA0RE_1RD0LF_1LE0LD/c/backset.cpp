/* backset C K CAP SHOW SEENFILE: works back from the halt (state C on a 0) and lists the patterns (left word, state, head cell, right word) a run must never meet.
 * A word is the first cell and the lengths of the next K alternating stretches, capped at C with their parity kept; Z marks cells never visited.  A pattern using a
 * word the real run never shows (SEENFILE, from seenwords.cpp) is dropped, and the making of that word becomes a new thing to avoid.  If the list closes without
 * the blank start, the machine never halts.  A never-visited cell also reads 0, so a 0 put back on an unknown or blank side may be either: leaving that out gave a
 * false "closed without the start". */
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <string>
#include <unordered_set>
#include <queue>
#include <algorithm>
#include <map>
using namespace std;typedef string Wd; // [v+1, r0, ..., rk], last run partial (at least rk known); "" = nothing known
int C,K;const char*M="1RB0RD_1LC1LB_---1LD_1RA0RE_1RD0LF_1LE0LD";
struct Tr{int q,b,w,dir,t;};vector<Tr> TR;
unordered_set<Wd> seen[2],bad[2],pat;vector<Wd> badl[2];
const char ZZ=100;static bool endz(const Wd&w){return !w.empty()&&w[w.size()-1]==ZZ;}
static int val(const Wd&w){return w[0]-1;}
void pop(const Wd&w,vector<pair<int,Wd>>&o){o.clear();if(w.empty()){o.push_back({0,""});o.push_back({1,""});return;}if(w[0]==ZZ){o.push_back({0,w});return;}int v=val(w);int k=w.size()-1;int r=w[1];
 if(k==1){if(r==1)o.push_back({v,""});else{Wd x=w;x[0]=(1-v)+1;x[1]=r-1;o.push_back({v,x});}return;}
 auto dec=[&](int nr){Wd x;if(nr>0){x=w;x[0]=(1-v)+1;x[1]=nr;}else{if(w[2]==ZZ)x=Wd(1,ZZ);else x=Wd(1,(char)(v+1))+w.substr(2);}o.push_back({v,x});};
 if(r==C-1){dec(C-2);dec(C);}else dec(r-1);}
Wd push(const Wd&w,int x){if(w.empty()){Wd r;r+=(char)(x+1);r+=(char)1;return r;}if(w[0]==ZZ){Wd r;r+=(char)(x+1);r+=(char)1;r+=ZZ;return r;}int v=val(w);if(x==v){Wd r;r+=(char)(x+1);r+=(char)1;r+=w.substr(1);if((int)r.size()-1>K){char q=r[K];r.resize(K+1);if(q!=ZZ)r[K]=1;}return r;}
 Wd r=w;r[0]=x+1;int k=w.size()-1;int a=w[1];if(k==1)r[1]=min(a+1,C);else r[1]=a==C?C-1:a+1;return r;}
// value of the cell at depth into run i given a remaining cells : compute top value of run i
template<class F>bool factors(const Wd&w,F f){ // f(factor) returns true to stop; shortest total first
 int k=w.size()-1;if(k<1)return false;bool ez=endz(w);if(ez)k--;static vector<pair<int,Wd>> fs;fs.clear();int v=val(w);
 for(int i=1;i<=k;i++){int r=w[i];int lastv=(r&1)?v:1-v; // value of last cell of run i
  for(int a=1;a<=r;a++){int sv=(a&1)?lastv:1-lastv;
    if(i==k&&!ez){/* single partial run: covers [sv,p<=a] */ for(int p=1;p<=a;p++){Wd x;x+=(char)(sv+1);x+=(char)p;fs.push_back({p,x});}}
    else{ {/* partial inside the first run: at least p, p<=a */for(int p=1;p<=a;p++){Wd x;x+=(char)(sv+1);x+=(char)p;fs.push_back({p,x});}}
      Wd x;x+=(char)(sv+1);x+=(char)a;int tot=a;for(int j=i+1;j<=k;j++){int rj=w[j];for(int p=1;p<=rj;p++){Wd y=x;y+=(char)p;fs.push_back({tot+p,y});}x+=(char)rj;tot+=rj;}if(ez){x+=ZZ;fs.push_back({tot+1,x});}}}
  v=lastv;}
 stable_sort(fs.begin(),fs.end(),[](const pair<int,Wd>&a,const pair<int,Wd>&b){return a.first<b.first;});
 for(auto&p:fs)if(f(p.second))return true;return false;}
void prefixes(const Wd&w,vector<Wd>&o){o.clear();o.push_back("");if(w.empty())return;if(w[0]==ZZ){o.push_back(w);return;}int k=w.size()-1;if(endz(w)){o.push_back(w);k--;}for(int j=1;j<=k;j++)for(int p=1;p<=w[j];p++){Wd x=w.substr(0,j);x+=(char)p;o.push_back(x);}}
string show(const Wd&w,int out){if(w.empty())return "-";if(w[0]==ZZ)return "Z";string s;int v=val(w);string c;for(size_t i=1;i<w.size();i++){char t[20];if(w[i]==ZZ)sprintf(t,"Z");else sprintf(t,"%d%s",(int)w[i],i+1==w.size()?"+":((int)w[i]>=C-1?"*":""));s+=(i>1?",":"")+string(t);}return string(1,(char)('0'+v))+"("+s+")";}
struct Cf{Wd L;int s,b;Wd R;};
int main(int c,char**v){C=atoi(v[1]);K=atoi(v[2]);size_t cap=atof(v[3]);int show_n=atoi(v[4]);
 for(int i=5;i<c;i++){FILE*f=fopen(v[i],"r");char line[200];while(fgets(line,200,f)){int d=line[0]=='R';vector<int> a;char*p=strtok(line+1," \n");while(p){a.push_back(atoi(p));p=strtok(0," \n");}Wd w;w+=(char)(a[0]+1);for(size_t j=1;j<a.size();j++){if(a[j]==31){w+=ZZ;break;}w+=(char)a[j];}vector<Wd> o;prefixes(w,o);for(auto&x:o)seen[d].insert(x);}fclose(f);}
 for(int s=0;s<6;s++)for(int b=0;b<2;b++){const char*p=M+s*7+b*3;if(p[0]!='-')TR.push_back({s,b,p[0]-'0',p[1]=='R',p[2]-'A'});}
 queue<Cf> Q;Q.push({"",2,0,""});size_t n=0;vector<Cf> all;vector<pair<int,Wd>> P;vector<Wd> pl,pr;size_t proc=0;
 auto key=[](const Wd&L,int s,int b,const Wd&R){return Wd(1,(char)(1+s*2+b))+L+(char)127+R;};
 auto addbad=[&](int d,const Wd&w){bad[d].insert(w);badl[d].push_back(w);pop(w,P);auto PP=P;for(auto&x:PP)for(auto&t:TR)if(t.w==x.first&&t.dir==(d==0)){if(d==1)Q.push({"",t.q,t.b,x.second});else Q.push({x.second,t.q,t.b,""});}};
 while(!Q.empty()&&n<cap){Cf q=Q.front();Q.pop();proc++;bool skip=false;Wd u[2];
  for(int d=0;d<2&&!skip;d++)skip=factors(d?q.R:q.L,[&](const Wd&x){return bad[d].count(x)>0;});if(skip)continue;
  prefixes(q.L,pl);prefixes(q.R,pr);for(auto&x:pl){for(auto&y:pr)if(pat.count(key(x,q.s,q.b,y))){skip=true;break;}if(skip)break;}if(skip)continue;
  Wd un;int ud=-1;for(int d=1;d>=0&&ud<0;d--)if(factors(d?q.R:q.L,[&](const Wd&x){if(!seen[d].count(x)){un=x;return true;}return false;}))ud=d;
  if(ud>=0){addbad(ud,un);continue;}
  pat.insert(key(q.L,q.s,q.b,q.R));all.push_back(q);n++;
  for(auto&t:TR)if(t.t==q.s){ // predecessor before moving onto the present head cell (value q.b)
   if(t.dir){pop(q.L,P);auto PP=P;for(auto&x:PP)if(x.first==t.w){Q.push({x.second,t.q,t.b,push(q.R,q.b)});if(!q.b&&(q.R.empty()||q.R[0]==ZZ))Q.push({x.second,t.q,t.b,Wd(1,ZZ)});}}
   else{pop(q.R,P);auto PP=P;for(auto&x:PP)if(x.first==t.w){Q.push({push(q.L,q.b),t.q,t.b,x.second});if(!q.b&&(q.L.empty()||q.L[0]==ZZ))Q.push({Wd(1,ZZ),t.q,t.b,x.second});}}}
 }
 {/* does the blank start meet the set? */int hit=0;for(auto&p:all)if(p.s==0&&p.b==0&&(p.L.empty()||p.L[0]==ZZ)&&(p.R.empty()||p.R[0]==ZZ))hit++;printf("blank start in the set: %d; ",hit);}
 printf("C %d K %d: %s, patterns %zu, queue %zu, bad right words %zu, bad left words %zu\n",C,K,Q.empty()?"CLOSED":"open",n,Q.size(),badl[1].size(),badl[0].size());
 for(int d=1;d>=0;d--){printf(d?"bad right:":"bad left:");for(size_t i=0;i<badl[d].size()&&(int)i<show_n;i++)printf(" %s",show(badl[d][i],0).c_str());puts("");}
 for(size_t i=0;i<all.size()&&(int)i<show_n;i++)printf("%s %c[%d] %s\n",show(all[i].L,0).c_str(),'A'+all[i].s,all[i].b,show(all[i].R,0).c_str());
 if((int)all.size()>show_n)for(size_t i=all.size()-min<size_t>(show_n,all.size());i<all.size();i++)printf("late %s %c[%d] %s\n",show(all[i].L,0).c_str(),'A'+all[i].s,all[i].b,show(all[i].R,0).c_str());
}
