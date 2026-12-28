// Closed set of low pieces of the word (README, "A single deep front does not halt it").
// Tokens 0 1 2 S; a b c = any number of further 0s, 1s, 2s; X = the weight is 3 L0 or more again, rest not looked at.
// A state is a piece and the weight at its start, in [L0 q^k, L0 q^(k+1)) with q = 3^(1/B).
// RULE is what the table does with the front at a digit 1 (bbtools.tokens.ONE): a b c1 c2 d1 d2 e f g.
// Mode T is the run through several digits of rules f and g.
// usage: tail RULE L0 B eps c SECONDS starts.txt R      or: tail RULE run  (lines WORD N MODE on stdin, for test_tail.py)
#include <bits/stdc++.h>
using namespace std; typedef long long ll; typedef string W;
int R; char rule; int rs; ll stops=0,bad=0; 
static bool star(char c){return c>='a'&&c<='c';}
struct C{W out;ll n;char m;W r;}; // r = rest
// one token step, r nonempty first token plain or empty. returns false on stop; sets fin
static int step(C&c){ // 0 go,1 done,2 stop
  auto&n=c.n; char&m=c.m; W&r=c.r; W&o=c.out;
  if(!r.empty()&&r[0]=='X'){o+=r;r.clear();return 1;}
  if(m=='W'){ if(!n){o+=r;r.clear();return 1;} if(r.empty()){o+='0'+(n+1)%3; n=(n+1)/3; if(n==0)return 1; return 0;} // blank visited: first visit gives 2
     char t=r[0]; r.erase(0,1); if(t=='S'){o+='S';n*=2;} else {n+=t-'0';o+='0'+n%3;n/=3;} return 0;}
  if(m=='T'){ // rules f, g
    if(r.empty()){r=rule=='f'?"2":"02";m='W';return 0;}
    char t=r[0],turn=rule=='f'?'0':'2',on=rule=='f'?'1':'0';
    if(t==turn){r.erase(0,1);o+='S';n=2*n+(rule=='g');m='W';return 0;}
    o+='0'+n%3; r.erase(0,1);
    if(rule=='f'){ if(t=='1'){n=n/3+1;return 0;} n=n/3+2; m=t=='2'?'Z':'F'; return 0; }
    if(t=='0'){n/=3;return 0;} n=n/3+1; if(t=='1'){m='Z';return 0;} m='F'; return 4; // 4: the rest gets 2 visits
  }
  if(m=='Z'){ if(n){n--;m='O';return 0;} if(r.empty())return 1; char t=r[0]; if(t=='0'||t=='1')return 2; r.erase(0,1); o+='0'; m=t=='2'?'Z':'F'; return 0;}
  if(r.empty()){r="2";m='W';return 0;}
  char t=r[0];
  if(m=='O'){ if(t=='1'&&!n)return 2; r.erase(0,1); if(t=='0'||t=='1'){o+='S';n=2*(n-(t-'0'));m='W';} else{o+='0'+(n+1)%3;n=(n+1)/3;m=t=='2'?'Z':'F';} return 0;}
  if(t=='0'){r.erase(0,1);o+='0'+(n+2)%3;n=(n+2)/3;return 0;}
  if(t=='1')return n?3:2;
  r.erase(0,1);o+='S';n*=2;m=t=='2'?'Z':'F';return 0;
}
static void run(C c,vector<W>&res,bool&st);
// the rest gets a visits, the front goes on
static void addrest(const C&c,ll a,vector<C>&to){ vector<W> r; bool st=false; run(C{"",a,'W',c.r},r,st); for(auto&x:r){C d=c;d.r=x;to.push_back(d);} }
// the front at a digit 1 with n>0
static void one(C c,vector<C>&to){
  ll n=c.n-1; W u=c.r.substr(1); c.r=u;
  if(rule=='a'){c.out+='0'+n%3;c.n=1+n/3;addrest(c,1,to);return;}
  if(rule=='b'){c.out+='S';c.n=2*n+1;c.m='O';to.push_back(c);return;}
  if(rule=='f'||rule=='g'){c.out+='S';c.n=2*n+1;c.m='T';to.push_back(c);return;}
  if(u.empty()){c.out+='S';c.n=2*n;c.m='W';c.r=rule=='c'?(rs==1?"S2":"1"):rule=='d'?(rs==1?"S12":"12"):"1";to.push_back(c);return;}
  if(star(u[0])){ C e=c; e.n=n+1; e.r="1"+u.substr(1); one(e,to); e.r=W("1")+char('0'+(u[0]-'a'))+u; one(e,to); return; }
  char x=u[0]; if(x=='X'){ for(char y:{'0','1','2','S'}){C e=c;e.n=n+1;e.r=W("1")+y+u;one(e,to);} return; } c.r=u.substr(1);
  if(rule=='c'){ if(x<='1'){c.out+="SS";c.n=4*n+rs*(x=='0');c.m='W';} else{c.out+='S';c.out+='0'+(2*n+2)%3;c.n=(2*n+2)/3;c.m=x=='2'?'Z':'F';} to.push_back(c);return; }
  if(rule=='d'){ if(x<='1'){c.out+="SS";c.n=4*n+2+rs*(x=='0');c.m='W';} else{c.out+='S';c.out+='0'+2*n%3;c.n=2*n/3+(x=='S');c.m=x=='2'?'O':'F';} to.push_back(c);return; }
  if(x=='0'){c.out+='S';c.n=2*n;c.m='O';c.r="1"+c.r;to.push_back(c);return;}
  if(x=='2'){c.out+="SS";c.n=4*n+1;c.m='W';to.push_back(c);return;}
  c.out+='S';c.out+='0'+(2*n+1)%3;c.n=(2*n+1)/3; if(x=='1'){c.m='Z';to.push_back(c);} else{c.m='F';addrest(c,2,to);}
}
static void run(C c,vector<W>&res,bool&st){
  for(int it=0;it<100000;it++){
    if(!c.r.empty()&&star(c.r[0])&&!(c.m=='W'&&!c.n)){
      char s=c.r[0],d='0'+(s-'a'); W rest=c.r.substr(1);
      if(c.m=='Z'&&c.n){c.n--;c.m='O';}
      C e=c; e.r=W(1,d); e.out=""; int k=step(e); bool same=false; // does one digit leave the state as it is?
      if(k==0&&e.r.empty()){ C f=e; if(f.m=='Z'&&f.n&&c.m=='O'){f.n--;f.m='O';} same=f.m==c.m&&f.n==c.n&&e.out.size()==1&&e.out[0]!='S'; }
      if(same){ c.out+=char('a'+(e.out[0]-'0')); c.r=rest; continue; }
      C g=c; g.r=rest; run(g,res,st); // no more digits
      c.r=W(1,d)+c.r; // one more
    }
    int k=step(c); if(k==0)continue; if(k==1){res.push_back(c.out);return;} if(k==2){st=true;return;}
    vector<C> to; if(k==3)one(c,to); else addrest(c,2,to);
    for(auto&d:to)run(d,res,st); return;
  }
  bad++;
}
// normal form: every star preceded by exactly R copies of its digit, runs longer than R starred
static void norm(const W&T,set<W>&out){
  // merge
  size_t i=0; 
  W o; 
  while(i<T.size()){ char t=T[i]; if(t=='S'||t=='X'){o+=t;i++;continue;} char d=star(t)?'0'+(t-'a'):t; int k=0;bool s=false; while(i<T.size()&&(T[i]==d||T[i]==(char)('a'+(d-'0')))){ if(T[i]==d)k++; else s=true; i++; }
    if(k>R){k=R;s=true;}
    if(s&&k<R){ // expand: k digits exactly, or k+1 and star
      norm(o+W(k,d)+T.substr(i),out); norm(o+W(k+1,d)+char('a'+(d-'0'))+T.substr(i),out); return; }
    o+=W(k,d); if(s)o+=char('a'+(d-'0')); }
  out.insert(o);
}
int main(int a,char**v){ rule=v[1][0]; rs=v[1][1]?v[1][1]-'0':0; a--; v++;
  if(a==2&&string(v[1])=="run"){ string w,n,m; while(cin>>w>>n>>m){ if(w=="-")w=""; vector<W> res; bool st=false; run(C{"",atoll(n.c_str()),m[0],w},res,st); if(st)printf("stop "); for(auto&x:res)printf("%s ",x.empty()?"-":x.c_str()); puts(""); } return 0; } double L0=atof(v[1]);int B=atoi(v[2]);double eps=atof(v[3]),c=atof(v[4]);double lim=atof(v[5]); R=atoi(v[7]); double lq=log(3)/B,q=exp(lq),S2=log(2)/lq;
  typedef pair<W,int> St; unordered_set<string> seen; unordered_map<string,string> par; deque<St> todo; size_t maxlen=0; string cur; ll weird=0;
  ll high=0; double top=B;
  auto put=[&](const W&T,double lg){ // one state for every crossing from weight >= 3 L0 to below, cut off at the next rise
    vector<double> y(T.size()+1); y[0]=lg; bool passed=false; for(size_t j=0;j<T.size();j++){ y[j+1]=y[j]+(T[j]=='X'||star(T[j])?0:T[j]=='S'?S2:-(double)B); if(star(T[j]))passed=true; if(passed&&T[j]!='X'&&y[j+1]>=top-1e-9)weird++; }
    auto low=[&](size_t j){return y[j]<top-1e-9;};
    if(!low(T.size())&&(T.empty()||T.back()!='X'))high++;
    for(size_t j=0;j<=T.size();j++) if(low(j)&&(j==0||!low(j-1))&&!(j<T.size()&&T[j]=='X')){ size_t e=j; while(e<T.size()&&low(e)&&T[e]!='X')e++; 
      W seg=T.substr(j,e-j); if(e<T.size()||!low(e))seg+='X'; set<W> ns; norm(seg,ns); double z=y[j]; int f=floor(z+1e-6),g=ceil(z-1e-6);
      for(auto&t:ns)for(int k:{f,g}){ string key=t+","+to_string(k); if(seen.insert(key).second){todo.push_back({t,k});maxlen=max(maxlen,t.size());} if(f==g)break; } } };
  ifstream in(v[6]);W w;double lg; while(in>>w>>lg)put(w,(log(lg)-log(L0))/lq); size_t ns=seen.size(); auto t0=time(0); size_t done=0,nextp=1000;
  while(todo.size()&&time(0)-t0<lim&&stops<5){ St s=todo.front();todo.pop_front();done++; double lo=L0*pow(q,s.second),hi=lo*q;
    struct A{char m;double f;const char*p;}; for(A z:{A{'F',1,""},A{'F',3,"1"},A{'Z',6,""},A{'O',6,""},A{'T',6,""},A{'W',36,""}}){ ll x=max(0.0,floor(z.f*lo*(1-eps)-c)),y=ceil(z.f*hi*(1+eps)+c);
      if(z.m=='T'&&rule!='f'&&rule!='g')continue;
      // visits of this round that reached the piece before the front: rule a as many as its weight (the fixed beginning sends as many ahead
      // as it lets through), rules e and g a few
      ll p0=rule=='a'?max(0.0,floor(lo*(1-eps)-c)):0, p1=rule=='a'?ceil(hi*(1+eps)+c):rule=='e'||rule=='g'?floor(eps*hi+c):0;
      set<W> us; for(ll p=p0;p<=p1;p++){ vector<W> x; bool st=false; run(C{"",p,'W',s.first},x,st); us.insert(x.begin(),x.end()); }
      for(auto&u:us) for(ll n=x;n<=y;n++){ vector<W> res; bool st=false; run(C{"",n,z.m,z.p+u},res,st); if(st&&stops++<5)printf("STOP %s k%d %c%lld%s\n",s.first.c_str(),s.second,z.m,n,z.p); sort(res.begin(),res.end());res.erase(unique(res.begin(),res.end()),res.end()); for(auto&r:res)put(r,s.second+log(z.f)/lq); } }
    if(done==nextp){fprintf(stderr,"done %zu states %zu todo %zu maxlen %zu\n",done,seen.size(),todo.size(),maxlen);nextp*=3;} }
  printf("L0 %g B %d eps %g c %g R %d: start %zu states %zu todo %zu stops %lld maxlen %zu weird %lld bad %lld high %lld\n",L0,B,eps,c,R,ns,seen.size(),todo.size(),stops,maxlen,weird,bad,high);
}
