// Runs 1RB---_1LC0RF_1LD0LC_0RE0LF_0RD1LA_1RB0LE from C>0 (01101)^n W, W read from a file, by whole sweeps.
//
// A sweep goes from one visit of the head (state C) to the left end of the tape to the next.  The wall W is cut
// into slices.  The head enters a slice from the left as a stream of letters (states); while the head returns
// over a cut in a state that depends only on the state it left in, a slice is a finite machine that turns its
// input stream into the input stream of the next slice.  A periodic input gives a periodic output, so the
// contents of all slices are known at any sweep, and only the sweeps in which the head enters the uncut rest R
// have to be simulated.  Cuts and return states are learned from simulated sweeps.  After every simulated sweep
// the whole wall is compared with the slices, and slices that differ go back to R.  Block lengths: a sweep is
// simulated with a block of 12 words, and with 17 words whenever the head enters W in a new pattern; the run
// stops when the two results differ.  Computation, not proof.
//
// usage: overflow WALL N LMIN SECONDS      (N simulated sweeps at most, slices of at least LMIN cells)
// The last wall before the stop is written to last.txt as "SWEEP WALL".
#include <bits/stdc++.h>
using namespace std; typedef long long ll; typedef __int128 u; typedef string str;
const char*M="1RB---_1LC0RF_1LD0LC_0RE0LF_0RD1LA_1RB0LE";
int Wr[6][2],Dr[6][2],S[6][2];
str ps(u x){if(x<0)return "-"+ps(-x);str s;do s+=char('0'+(int)(x%10));while(x/=10);reverse(s.begin(),s.end());return s;}
struct Str{str w;u off;}; // letter i is w[(i-off)%|w|]
struct Slice{int a,len;u b,c;vector<str>st;vector<ll>cnt;str o;ll P,K;
 const str&state(u n)const{return st[(ll)((n-b)%P)];}
 u outs(u n)const{u x=n-b;return c+x/P*K+cnt[(ll)(x%P)];}
 u need(u m)const{u x=m-c-1;ll r=(ll)(x%K);ll i=lower_bound(cnt.begin(),cnt.end(),r+1)-cnt.begin();return b+x/K*P+i;}};
str prim(const str&w){size_t i=(w+w).find(w,1);return w.substr(0,i);}
struct Cut{signed char m[6]={-1,-1,-1,-1,-1,-1};ll conf=-1;};
vector<Cut>cu(20000); ll it=0;
ll PMAX=400000;int LR=60;
// slice content d fed by stream in from index b; rhoL returns at left cut, rhoR at right cut. 0 ok, else reason
int mk(Slice&g,const str&d,u b,const Str&in,const signed char*rL,const signed char*rR){int len=d.size();g.len=len;g.b=b;g.c=0;g.o="";ll L=in.w.size(),ph=(ll)((b-in.off)%L);
 str t=d;g.st={t};g.cnt={0};
 while(1){for(ll i=0;i<L;i++){int q=in.w[(ph+i)%L]-'A',q0=q;int p=0;ll k=0;
   while(1){if(p<0){if(q!=rL[q0])return 1;break;}if(p>=len){g.o+=char('A'+q);if(rR[q]<0)return 2;q=rR[q];p=len-1;continue;}
    int r=t[p]-'0';if(S[q][r]<0)return 3;t[p]='0'+Wr[q][r];p+=Dr[q][r];q=S[q][r];if(++k>1000000)return 4;}
   g.st.push_back(t);g.cnt.push_back(g.o.size());}
  if(t==d)break;if((ll)g.st.size()*len>PMAX*25)return 5;}
 g.P=g.st.size()-1;g.K=g.o.size();return g.K>0?0:6;}
const str W0="01101";str entry; // letters at the left cut during a sweep
struct Res{int e;str W;ll steps;str ent;int off;};
vector<char>t;
Res sim(const str&W,int n,bool rec){Res z;const int G=64;str s=str(G,'0')+"0";for(int i=0;i<n;i++)s+=W0;ll w0=s.size();s+=W;t.assign(s.size()+64,0);for(size_t i=0;i<s.size();i++)t[i]=s[i]-'0';
 static vector<signed char>pend;if(rec)pend.assign(20000,-1);
 ll h=G,lo=G,mx=s.size()-1,k=0;int q=2;z.e=0;
 while(1){int r=t[h];if(S[q][r]<0){z.e=1;break;}ll h0=h;t[h]=Wr[q][r];h+=Dr[q][r];q=S[q][r];k++;if(h>=(ll)t.size())t.resize(t.size()*2);if(h>mx)mx=h;
  if(h==w0&&h0==w0-1)z.ent+=char('A'+q);
  if(rec){ll p=max(h,h0)-w0;if(p>=0&&p<19000){if(h>h0)pend[p]=q;else if(pend[p]>=0){Cut&c=cu[p];int x=pend[p];if(c.m[x]!=q){if(c.m[x]>=0)c.conf=it;c.m[x]=q;}}}}
  if(h<lo){lo=h;if(h<8){z.e=2;break;} if(q==2&&k>10){break;}}
  if(k>20000000000LL){z.e=3;break;}}
 z.steps=k;str a;for(ll i=lo;i<=mx;i++)a+=char('0'+t[i]);
 if(z.e){z.W=a;return z;}
 size_t p=0;while(p<a.size()&&a[p]=='0')p++;p--; int m=0;size_t x=p+1;
 // expected: zeros then 0 (01101)^m W'  : 0 01101 -> '00' then 1101..; find leading: a = 0..0 0 1101 0 1101
 p=(p>=1&&a.compare(p,5,W0)==0)?p:p; x=p;while(a.compare(x,5,W0)==0&&m<n+1){x+=5;m++;}
 z.off=m-n;z.W=a.substr(x);return z;}
int main(int c,char**v){
 for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*p=M+s*7+r*3;if(p[0]=='-')S[s][r]=-1;else{Wr[s][r]=p[0]-'0';Dr[s][r]=p[1]=='R'?1:-1;S[s][r]=p[2]-'A';}}
 str R;{ifstream f(v[1]);f>>R;} ll N=atof(v[2]);ll LMIN=c>3?atoi(v[3]):8;double tl=c>4?atof(v[4]):60;
 vector<Slice>g;vector<Str>in(1);u T=0;ll lastbreak=0,nexttry=300,E=0;auto t0=clock();ll breaks=0;int kmin=1<<30;
 Res z0;str w0; ll sinceprint=0; ll cum=0;int era=0;
 for(it=1;it<=N;it++){
  if((clock()-t0)/(double)CLOCKS_PER_SEC>tl){puts("time");break;}
  auto cnt=[&](u T,vector<u>*ns){u n=T*E;for(auto&x:g){if(ns)ns->push_back(n);n=x.outs(n);}return n;};
  str W;if(g.size()){u n=cnt(T,0),m=n+1;for(int j=(int)g.size()-1;j>=0;j--)m=g[j].need(m);u T2=(m-1)/E;if(T2<T){puts("BUG");return 1;}T=T2;
   vector<u>ns;cnt(T,&ns);for(size_t i=0;i<g.size();i++)W+=g[i].state(ns[i]);}
  size_t A=W.size();W+=R;
  Res z=sim(W,12,true);
  if(z.e){printf("%s at sweep %s it %lld k=%zu lenR %zu steps %lld\n",z.e==1?"HALT":z.e==2?"LEFT":"LONG",ps(T).c_str(),it,g.size(),R.size(),z.steps);ofstream f("last.txt");f<<ps(T)<<" "<<W<<"\n"<<z.W<<"\n";return 0;}
  if(z.off!=0||z.ent!=w0){Res y=sim(W,17,false);printf("it %lld sweep %s: block +%d ent %s (was %s) steps %lld; n=17: +%d same W %d\n",it,ps(T).c_str(),z.off,z.ent.substr(0,60).c_str(),w0.c_str(),z.steps,y.off,y.W==z.W);
   if(y.off!=z.off||y.W!=z.W||y.e){ofstream f("last.txt");f<<ps(T)<<" "<<W<<"\n"<<z.W<<"\n"<<y.W<<"\n";puts("BLOCK LENGTH MATTERS");return 0;}
   w0=z.ent;}
  cum+=z.off;T++;const str&o=z.W;
  size_t k0=g.size(),k=k0;vector<u>ns;u n2=cnt(T,&ns);
  if(k0&&z.ent!=in[0].w&&prim(z.ent)!=in[0].w)k=0;
  for(size_t i=0;i<k;i++)if(o.compare(g[i].a,g[i].len,g[i].state(ns[i]))){k=i;break;}
  if(k<k0){int a=g[k].a;n2=ns[k];g.resize(k);in.resize(k+1);R=o.substr(a);breaks++;lastbreak=it;nexttry=it+100;
   if(breaks<200||(breaks&-breaks)==breaks)printf("it %lld sweep %s break k %zu->%zu lenR %zu steps %lld\n",it,ps(T-1).c_str(),k0,k,R.size(),z.steps);}
  else R=o.substr(A);
  if(it>=nexttry){ // raise
   nexttry=it+max(100LL,min(100000LL,(it-lastbreak)/2));size_t kk=g.size();
   if(g.empty()){E=w0.size();if(prim(w0).size()!=w0.size()&&0)E=1;in[0].w=w0;in[0].off=0;n2=T*E;}
   int a0=g.empty()?0:g.back().a+g.back().len;str D=R;vector<Slice>best;vector<Str>bi;int budget=400;int wh[8]={0};
   {vector<Slice>cur;vector<Str>ci;
    function<bool(int,u)>rec=[&](int a,u n)->bool{ if(cur.size()>best.size()){best=cur;bi=ci;}
      if(cur.size()>=5)return true;
      const Str&I=ci.empty()?in.back():ci.back(); Str II=I;
      for(int L=LMIN;L<=LMIN+LR&&a-a0+L<(int)D.size()-8;L++){int p=a+L;if(cu[p].conf>=0&&cu[p].conf>it-min(100LL,it-lastbreak)){wh[7]++;continue;}
       bool any=false;for(int x=0;x<6;x++)any|=cu[p].m[x]>=0;if(!any)continue;
       if(--budget<0)return true;
       Slice s;s.a=a;int e=mk(s,D.substr(a-a0,L),n,II,cu[a].m,cu[p].m);wh[e]++;if(e)continue;
       Str os;os.w=prim(s.o);os.off=0;cur.push_back(s);ci.push_back(os);if(rec(p,0))return true;cur.pop_back();ci.pop_back();}
      return false;};
    rec(a0,n2);}
   for(size_t i=0;i<best.size();i++){g.push_back(best[i]);in.push_back(bi[i]);R=R.substr(best[i].len);}
   if(getenv("WHY"))printf("  try it %lld at %d got %zu ok %d ret %d norho %d halt %d long %d per %d noout %d conf %d\n",it,a0,best.size(),wh[0],wh[1],wh[2],wh[3],wh[4],wh[5],wh[6],wh[7]);
   int why=0;
   if(g.size()!=kk){printf("it %lld sweep %s raise k %zu->%zu lenR %zu (why %d) word %zu\n",it,ps(T).c_str(),kk,g.size(),R.size(),why,in.back().w.size());nexttry=it+100;}
  }
  if((it&-it)==it)printf("it %lld sweep %s k %zu lenR %zu steps %lld\n",it,ps(T).c_str(),g.size(),R.size(),z.steps);
 }
 printf("END it %lld sweep %s k=%zu R=%zu block change %lld\n",it,ps(T).c_str(),g.size(),R.size(),cum);}
