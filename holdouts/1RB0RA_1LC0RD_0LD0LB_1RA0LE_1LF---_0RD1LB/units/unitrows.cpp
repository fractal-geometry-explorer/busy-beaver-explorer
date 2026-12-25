// One left-end visit to a row of units with any gaps, everything outside alternating: does it halt, and is the tape a row of units again?
// The head comes from the left in every phase that fits, may leave on the right and come back, and the visit ends when it leaves on the left.
// usage: unitrows KIND K MID GAP [N SEED]     build: g++ -O2 -o unitrows unitrows.cpp
//   KIND  rule: whole units, gaps as two colliding units leave them (the table of closepairs.cpp)
//         lone: as rule, but one unit of each row, not the first, is a lone 11, 00 or 0000 with gaps of any length around it (needs N)
//         even: whole units, every even gap; any: also lone 11, 00, 0000 and gaps of every length
//   With WHERE=1 in the environment: after rule, the places where lone pieces are left; after lone, the places from which a visit halts
//   without N: every row of K units, middles up to MID, gaps up to GAP; with N: N random rows of 3 to K units
#include "unitparse.h"
static const int W[6][2]={{1,0},{1,0},{0,0},{1,0},{1,-1},{0,1}}, D[6][2]={{1,1},{-1,1},{-1,-1},{1,-1},{-1,0},{1,-1}}, S[6][2]={{1,0},{2,3},{3,1},{0,4},{5,-1},{3,1}};
static const int PS[4]={0,0,1,3}, PB[4]={1,0,1,0};
// smallest gap between two whole units a, b (kind 2 or 4, middle), for a gap of r mod 4; -1: does not occur
static int least(int a,int am,int b,int bm,int r){
  if(a==2){ if(bm==0) return r?2:am==0?-1:b==2?4:0; if(bm==2) return r?(b==2?2:-1):am==0?4:0; return r?-1:0; }
  if(bm==0) return r?6:b==2?4:0; if(bm==2&&b==2) return r?2:4; return r?2:-1; }
static bool add(string&s,int k,int m,int gap){ bool one=k==1||k==2||k==4; if(!s.empty()){ for(int q=0;q<gap;q++) s.push_back(1-s.back()); if(s.back()==one) return false; }
  if(k==2||k==4){ s+=string(3,1); for(int q=0;q<m;q++) s.push_back(q&1); s+=string(k,0); } else s+=string(k==3?4:2,one); return true; }
static map<string,pair<long,string>> res;
static void note(const string&k,const string&row,int ph){ auto&r=res[k]; if(!r.first++){ for(char x:row) r.second.push_back(x+'0'); r.second+=", phase "+to_string(ph); } }
static map<array<string,5>,array<long,2>> places; static bool where_; static array<string,5> here;    // place: unit before, gap, piece, gap, unit after
static string name(const Unit&u){ if(u.kind==1) return "11"; if(u.kind==0) return "00"; if(u.kind==3) return "0000"; return u.kind==4?"..0000":u.mid?"111..100":"11100"; }
static string gapn(int g){ return g<8?to_string(g):to_string(8+g%4)+"+"; }
static array<string,5> place(const vector<Unit>&u,size_t i){ bool e=i+1==u.size(); return {i?name(u[i-1]):"start",i?gapn(u[i].gap):"-",name(u[i]),e?"-":gapn(u[i+1].gap),e?"end":name(u[i+1])}; }
static void visit(const string&s,int k){ const int P=300; int n=s.size(), L=n+2*P;
  for(int ph=0;ph<4;ph++) if(PB[ph]==s[0]){ vector<char> t(L); copy(s.begin(),s.end(),t.begin()+P); for(int x=P-1;x>=0;x--) t[x]=1-t[x+1]; for(int x=P+n;x<L;x++) t[x]=1-t[x-1];
    for(int x=0;x<P;x++) t[x]^=1;                                      // the head has crossed the cells on the left
    int p=P,q=PS[ph]; for(long z=0;;z++){ if(z>20000000){ note("not finished",s,ph); break; }
      if(p>=L-4){ for(int x=p;x<L;x++) t[x]^=1; p=L-5; for(int x=p+1;x<L;x++) t[x]^=1; q=t[p]?2:1; continue; }   // out on the right and back
      if(p<4){ if(!((q==2&&t[p])||(q==1&&!t[p]))){ note("leaves on the left in another state",s,ph); break; }
        for(int x=0;x<=p;x++) t[x]^=1; int a=-1,b=-1; for(int x=0;x+1<L;x++) if(t[x]==t[x+1]){ if(a<0) a=x; b=x+1; }
        if(a<0){ note("nothing left",s,ph); break; }
        auto u=units(string(t.begin()+a,t.begin()+b+1)); bool odd=false,lone=false; for(auto&x:u){ odd|=x.mid&1; lone|=x.kind!=2&&x.kind!=4; }
        if(odd){ note("NOT a row of units: odd middle",s,ph); break; }
        int d=(int)u.size()-k; int nl=0; for(size_t i=0;i<u.size();i++) if(u[i].kind!=2&&u[i].kind!=4){ nl++; if(where_&&here[0].empty()) places[place(u,i)][0]++; } if(here[0].size()){ note(to_string(nl)+" lone pieces left",s,ph); if(where_) places[here][0]++; break; } note((d>0?"+":"")+to_string(d)+" units, "+(lone?"some lone":"all whole"),s,ph); break; }
      int b=t[p]; if(S[q][b]<0){ note("HALT",s,ph); if(here[0].size()&&where_){ places[here][0]++; places[here][1]++; } break; } t[p]=W[q][b]; p+=D[q][b]; q=S[q][b]; } } }
int main(int c,char**v){ if(c<5) return 1; string kind=v[1]; int K=atoi(v[2]),MM=atoi(v[3]),G=atoi(v[4]); long N=c>5?atol(v[5]):0,rows=0; mt19937 g(c>6?atoi(v[6]):1); bool any=kind=="any",ln=kind=="lone"; where_=getenv("WHERE");
  auto fits=[&](int i,int a,int am,int b,int bm,int gap){ if(!i) return true; if(any) return true; if(gap&1) return false; if(kind=="even") return true; int z=least(a,am,b,bm,gap%4); return z>=0&&gap>=z; };
  if(N) for(;rows<N;rows++){ int k=3+g()%(K-2),a=0,am=0; string s; int at=ln?1+g()%(k-1):-1; for(int i=0;i<k;){ int u=i==at||(any&&g()%12==0)?(int[]){0,1,3}[g()%3]:2+g()%2*2, m=u==2||u==4?g()%(MM/2+1)*2:0, gap=g()%(G+1); if(g()%2) gap%=8; if(g()%2) m%=6; if(!(ln&&(i==at||i==at+1))&&!fits(i,a,am,u,m,gap)) continue; string b=s; if(!add(b,u,m,i?gap:0)) continue; s=b; a=u; am=m; i++; } if(ln) here=place(units(s),at); visit(s,k); }
  else { function<void(int,const string&,int,int)> rec=[&](int i,const string&s,int a,int am){ if(i==K){ rows++; visit(s,K); return; }
      for(int u=0;u<5;u++) for(int m=0;m<=(u==2||u==4?MM:0);m+=2) for(int gap=0;gap<=(i?G:0);gap++){ if(!any&&u!=2&&u!=4) continue; if(!fits(i,a,am,u,m,gap)) continue; string b=s; if(add(b,u,m,gap)) rec(i+1,b,u,m); } }; rec(0,"",0,0); }
  if(ln&&!N) return 1;
  printf("%s, %s%d units, middles up to %d, gaps up to %d: %ld rows%s\n",kind.c_str(),N?"3 to ":"",K,MM,G,rows,N?" (random)":" (all)"); for(auto&r:res) printf("  %-28s %9ld   first: %s\n",r.first.c_str(),r.second.first,r.second.second.size()>90?"(long)":r.second.second.c_str()); 
  if(where_){ printf("places of lone pieces: %zu\n",places.size()); for(auto&x:places){ auto&p=x.first; if(ln&&!x.second[1]) continue; printf("  %8s %3s [%4s] %3s %-8s %8ld",p[0].c_str(),p[1].c_str(),p[2].c_str(),p[3].c_str(),p[4].c_str(),x.second[0]); if(ln) printf("  halts %ld",x.second[1]); puts(""); } } }
