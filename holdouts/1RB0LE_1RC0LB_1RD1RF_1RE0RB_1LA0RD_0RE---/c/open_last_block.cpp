// Two searches for a halt in the game on block lengths, with the length of the last block left open.
// A tape is written from the head to the left; the last block (nearest the head) is not written.
//   parity START MAXWIDTH MAXRUNOUTS   the last block may run out at any sweep, but it keeps its parity:
//                                      M = even (leaves 0, a new defect), N = odd (leaves 1), O = a defect in the first block
//   nozone START MAXWIDTH              the zone is dropped as well: a new defect may arrive at any sweep (e, o)
// START is a tape at an E-record, nearest cell first. The run of the machine: step 431,
//   01010101011001100101001100101001100101
#include <bits/stdc++.h>
using namespace std; typedef string S;
static bool bad; static long raws;
S B(int n){S s; while(n-->0)s+="01"; return s;}
bool st(const S&x,size_t i,const char*p){ for(;*p;p++,i++){char c=i<x.size()?x[i]:'0'; if(c!=*p)return false;} return true;}
S rest(const S&x,size_t i){return i<x.size()?x.substr(i):S();}
S f(int y,const S&x,size_t i){
  if(st(x,i,"1"))return B(y+3)+"0"+rest(x,i+1);
  if(st(x,i,"01"))return f(y+1,x,i+2);
  if(st(x,i,"000"))return B(y)+"001100101"+rest(x,i+3);
  if(st(x,i,"0010"))return B(y+5)+rest(x,i+4);
  if(st(x,i,"00110"))return B(y)+"00110"+f(0,x,i+5);
  if(st(x,i,"001110"))return f(y+3,x,i+6);
  // 001111: run the machine itself on this piece, first right block y+2
  static const char*TM="1RB0LE1RC0LB1RD1RF1RE0RB1LA0RD0RE---"; static char t[4000]; memset(t,'0',sizeof t); int P=2000; int n=x.size()-i;
  for(int j=0;j<n;j++)t[P-1-j]=x[i+j]; int p=P; t[p++]='1'; for(int j=0;j<y+2;j++){t[p++]='1';t[p++]='0';} t[p++]='1'; int e=p; p=P; int q=0;
  for(;;){ if(p>=e){ int l=0; while(t[l]=='0')l++; S r; for(int j=e-1;j>=l;j--)r+=t[j]; raws++; if(q!=3)printf("exit state %d\n",q); return r;}
    const char*a=TM+6*q+3*(t[p]-'0'); if(a[0]=='-'){bad=true;return "";} t[p]=a[0]; p+=a[1]=='R'?1:-1; q=a[2]-'A'; if(p<5){printf("off\n");exit(1);} } }
S trim(S s){while(!s.empty()&&s.back()=='0')s.pop_back();return s;}
S canon(const S&t){ size_t i=0; while(st(t,i,"01"))i+=2; if(st(t,i,"00110"))return ((i/2)%2?"N":"M")+trim(rest(t,i+5)); return "O"+trim(t);}

static int parity(const S&start,size_t W,int K){
  struct N{S s;int k;long par;const char*how;};
  vector<N> q; unordered_map<S,int> seen; 
  q.push_back({canon(start),0,-1,"start"}); seen[q[0].s]=0;
  size_t big=0;
  for(size_t h=0;h<q.size();h++){
    if(q.size()>40000000){printf("too many, at %zu\n",h);break;}
    S s=q[h].s; int k=q[h].k; S x=s.substr(1);
    vector<pair<S,const char*>> nx; bad=false;
    if(s[0]!='O'){ S t=f(0,x,0); if(!bad){ nx.push_back({S(1,s[0])+trim(t),"pay"}); if(k<K){ if(s[0]=='M')nx.push_back({canon("110"+t),"birth"}); else nx.push_back({canon("0101"+t),"one"});} } }
    else { int z=0; while(st(x,2*z,"01")&&2*z<(int)x.size())z++; S r=rest(x,2*z);
      if(z>=2)nx.push_back({canon(f(z-2,r,0)),""});
      else if(st(r,0,"1"))nx.push_back({canon(B(z+1)+"0"+rest(r,1)),""});
      else if(st(r,0,"0010"))nx.push_back({canon(B(z+3)+rest(r,4)),""});
      else if(st(r,0,"001110"))nx.push_back({canon(f(z+1,rest(r,6),0)),""});
      else if(st(r,0,"000"))nx.push_back({canon((z?"110101":"1100101")+rest(r,3)),""});
      else if(z==0&&st(r,0,"001111")){ // short zones: raw
         S t=f(-2,r,0); /* right side 1 1 */ if(!bad) nx.push_back({canon(t),""}); } else { S t=f(-1,r,0); if(!bad) nx.push_back({canon(t),""}); } }
    if(bad){ printf("HALT after %zu states\n",h); vector<long> p; for(long i=h;i>=0;i=q[i].par)p.push_back(i); reverse(p.begin(),p.end());
      for(long i:p)printf("%s %s\n",q[i].how,q[i].s.c_str()); return 0;}
    for(auto&n:nx){ if(n.first.size()>W){big++;continue;} int kk=k+(n.second[0]=='b'||n.second[0]=='o'); auto it=seen.find(n.first); if(it!=seen.end()&&it->second<=kk)continue; seen[n.first]=kk; q.push_back({n.first,kk,(long)h,n.second}); }
  }
  printf("no halt: %zu tapes, %zu left out as too wide, %ld times 001111\n",q.size(),big,raws); return 0;
}

static int nozone(const S&start,size_t W){ struct N{S s;long par;char how;}; vector<N> q; unordered_set<S> seen; q.push_back({"M"+canon(start).substr(1),-1,'s'}); seen.insert(q[0].s); 
 for(size_t h=0;h<q.size();h++){ S s=q[h].s,x=s.substr(1); vector<pair<S,char>> nx; bad=false;
   if(s[0]=='M'){ S t=f(0,x,0); if(bad){ printf("HALT after %zu\n",h); vector<long>p; for(long i=h;i>=0;i=q[i].par)p.push_back(i); reverse(p.begin(),p.end()); for(long i:p)printf("%c %s\n",q[i].how,q[i].s.c_str()); return 0;}
     nx.push_back({"M"+trim(t),'p'}); 
     { S z=canon(t); if(z[0]!='O') nx.push_back({"M"+z.substr(1),'d'}); }
     nx.push_back({"M0101110"+trim(t),'e'}); if(st(t,0,"01")) nx.push_back({"M01011"+trim(t.substr(2)),'o'}); }
   for(auto&n:nx){ if(n.first.size()>W)continue; if(seen.insert(n.first).second)q.push_back({n.first,(long)h,n.second}); }
   if(q.size()>30000000){puts("limit");break;} }
 printf("no halt: %zu tapes, %ld times 001111\n",q.size(),raws); return 0; }

int main(int c,char**v){
  if(c==5&&S(v[1])=="parity")return parity(v[2],atoi(v[3]),atoi(v[4]));
  if(c==4&&S(v[1])=="nozone")return nozone(v[2],atoi(v[3]));
  puts("usage: open_last_block parity START MAXWIDTH MAXRUNOUTS | nozone START MAXWIDTH"); return 1; }
