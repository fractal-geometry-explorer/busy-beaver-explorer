// Exact macro-block simulator, 2-block windows (previous block + next block) with chain rule.
// usage: macro2 TNF BS maxlaps [every] [from cnt]
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <unordered_map>
#include <string>
typedef unsigned __int128 u128; typedef long long ll; typedef unsigned int u32; typedef unsigned long long u64;
int W[6][2],D[6][2],S[6][2]; int BS;
struct Run{u32 b; ll k;};
struct Res{u32 lo,hi; int st; int dir; ll steps;}; // window after: lo=left block, hi=right block
std::unordered_map<u64,Res> memo;
// window cells: left block (bits BS..2BS-1 of w from high), right block. pos 0..2BS-1
Res macro(int st,int dir,u32 lb,u32 rb){ u64 key=((u64)lb<<36)|((u64)rb<<8)|(st<<1)|(dir>0); auto it=memo.find(key); if(it!=memo.end())return it->second;
  u64 w=((u64)lb<<BS)|rb; int n=2*BS; int pos=dir>0?BS:BS-1; ll steps=0; Res r; int d=2;
  for(;;){ if(pos<0){d=-1;break;} if(pos>=n){d=1;break;}
    int bit=(w>>(n-1-pos))&1; if(S[st][bit]<0){d=0;break;}
    if(W[st][bit])w|=(1ull<<(n-1-pos)); else w&=~(1ull<<(n-1-pos)); pos+=D[st][bit]; st=S[st][bit]; steps++;
    if(steps>100000000){fprintf(stderr,"loop in window\n");exit(1);} }
  r={(u32)(w>>BS),(u32)(w&((1u<<BS)-1)),st,d,steps}; memo[key]=r; return r; }
std::vector<Run> Ls,Rs; // back() nearest head
void push(std::vector<Run>&v,u32 b,ll k){ if(k<=0)return; if(v.empty()&&b==0)return; if(!v.empty()&&v.back().b==b)v.back().k+=k; else v.push_back({b,k}); }
u32 pop1(std::vector<Run>&v,ll*rest){ if(v.empty()){*rest=0;return 0;} u32 b=v.back().b; if(v.back().k>1){v.back().k--;*rest=v.back().k;} else {v.pop_back();*rest=0;} return b; }
std::string str(u128 x){ if(x==0)return "0"; std::string s; while(x){s=char('0'+(int)(x%10))+s;x/=10;} return s;}
void dump(const char*tag,ll laps,u128 steps,int st,int dir){ printf("%s lap %lld steps %s st %c%c | ",tag,laps,str(steps).c_str(),'A'+st,dir>0?'>':'<');
  auto pr=[&](const Run&r){ if(r.k>=3){ putchar('('); for(int i=BS-1;i>=0;i--)putchar('0'+((r.b>>i)&1)); printf(")^%lld ",r.k);} else for(ll j=0;j<r.k;j++){for(int i=BS-1;i>=0;i--)putchar('0'+((r.b>>i)&1)); putchar(' ');} };
  for(size_t i=0;i<Ls.size();i++)pr(Ls[i]); printf("<> "); for(size_t i=Rs.size();i-->0;)pr(Rs[i]); putchar('\n'); fflush(stdout); }
ll llaps=0,lfrom=0,lcnt=0,levery=0,lmax=0;
int main(int c,char**v){ if(getenv("LFROM"))lfrom=atof(getenv("LFROM")); if(getenv("LCNT"))lcnt=atof(getenv("LCNT")); if(getenv("LEVERY"))levery=atof(getenv("LEVERY")); if(getenv("LMAX"))lmax=atof(getenv("LMAX")); char*t=v[1]; BS=atoi(v[2]); ll maxlaps=atof(v[3]); ll every=c>4?atof(v[4]):0; ll from=c>5?atof(v[5]):0, cnt=c>6?atof(v[6]):0;
 for(int i=0;i<6;i++)for(int b=0;b<2;b++){char*p=t+i*7+b*3; if(p[0]=='-'){S[i][b]=-1;continue;} W[i][b]=p[0]-'0';D[i][b]=p[1]=='R'?1:-1;S[i][b]=p[2]-'A';}
 int st=0,dir=1; u128 steps=0;
 const char* inf=getenv("TAPE");
 if(inf){ FILE*f=fopen(inf,"r"); static char kind[16]; static char wd[1<<20]; ll k; std::string pend; std::vector<Run> tmp;
   auto flush=[&](){ while(pend.size()>=(size_t)BS){ u32 b=0; for(int i=0;i<BS;i++)b=(b<<1)|(pend[i]-'0'); pend.erase(0,BS); if(!tmp.empty()&&tmp.back().b==b)tmp.back().k++; else tmp.push_back({b,1}); } };
   while(fscanf(f,"%15s %1048575s %lld",kind,wd,&k)==3){ std::string w=wd; if(kind[0]=='l'){ pend+=w; flush(); }
     else { ll total=(ll)w.size()*k; ll ph=0; // phase in w
       ll need=pend.empty()?0:(BS-(ll)pend.size()); if(need>total)need=total; for(ll i=0;i<need;i++){pend+=w[ph];ph=(ph+1)%w.size();} total-=need; flush();
       ll per=BS; while(per%w.size())per+=BS; // cells per super period
       ll nb=per/BS; ll sup=total/per; if(sup>0){ std::string one; for(ll i=0;i<per;i++)one+=w[(ph+i)%w.size()]; if(nb==1){ u32 b=0; for(int i=0;i<BS;i++)b=(b<<1)|(one[i]-'0'); if(!tmp.empty()&&tmp.back().b==b)tmp.back().k+=sup; else tmp.push_back({b,sup}); } else { for(ll q=0;q<sup;q++){pend+=one;flush();} } total-=sup*per; }
       for(ll i=0;i<total;i++){pend+=w[ph];ph=(ph+1)%w.size();} flush(); } }
   if(!pend.empty()){ while(pend.size()<(size_t)BS)pend+='0'; flush(); }
   for(size_t i=tmp.size();i-->0;) Rs.push_back(tmp[i]);
   st=5; dir=-1; } ll laps=0; ll nextp=1; int trend=0; ll lastbig=0; u64 msteps=0;
 for(;;){ std::vector<Run>&F=dir>0?Rs:Ls; std::vector<Run>&Bk=dir>0?Ls:Rs;
   if(dir<0 && st==5 && (Ls.empty()||(Ls.size()==1&&Ls[0].k==1)) && !Rs.empty()){ static u128 lastd=~(u128)0; if(steps!=lastd){ lastd=steps; llaps++; if((llaps>lfrom&&llaps<=lfrom+lcnt)||(levery&&llaps%levery==0)) dump("L",llaps,steps,st,dir); if(lmax&&llaps>=lmax) return 0; } }
   ll restF,restB; bool frontEmpty=F.empty();
   u32 nb=pop1(F,&restF), pb=pop1(Bk,&restB);
   Res r= dir>0? macro(st,dir,pb,nb) : macro(st,dir,nb,pb);
   u32 fb= dir>0? r.hi : r.lo;  // new content of the front block
   u32 bb= dir>0? r.lo : r.hi;  // new content of the behind block
   msteps++;
   if(r.dir==0){ steps+=r.steps; push(Bk,bb,1); push(F,fb,1); printf("HALT at lap %lld steps %s\n",laps,str(steps+1).c_str()); dump("HALT",laps,steps,r.st,dir); return 0; }
   steps+=r.steps;
   if(r.dir==dir){ // passed through: behind gets bb then fb
     if(r.st==st&&fb==pb&&restF>=1&&F.back().b==nb){ ll k=restF; F.pop_back(); push(Bk,bb,1+k); push(Bk,fb,1); steps+=(u128)r.steps*k; }
     else { push(Bk,bb,1); push(Bk,fb,1); }
     st=r.st;
   } else { // turned back: head now beyond the behind block, moving -dir. front stack gets fb then bb
     bool atRightEnd = dir>0 && F.empty() ;
     push(F,fb,1); push(F,bb,1); st=r.st; dir=-dir;
     if(atRightEnd && restF==0){ laps++; bool p=false; if(every&&laps%every==0)p=true; if(laps==nextp){p=true;nextp*=2;} if(laps>from&&laps<=from+cnt)p=true;
        if(laps%2==0){ ll mid=0; for(auto&q:Ls) if(q.k>mid)mid=q.k; ll second=0; for(auto&q:Ls) if(q.k>second&&q.k<mid)second=q.k;
          int tr= second>lastbig?1:(second<lastbig?-1:trend);  trend=tr; lastbig=second; }
        if(p){dump("R",laps,steps,st,dir); fprintf(stderr,"lap %lld macro steps %llu memo %zu\n",laps,msteps,memo.size());}
        if(laps>=maxlaps){dump("END",laps,steps,st,dir);return 0;} }
   }
 } }
