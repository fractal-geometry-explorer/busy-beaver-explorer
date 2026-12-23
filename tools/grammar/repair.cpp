// repair IN.bin OUT.gram [nprefix]
// Batched Re-Pair with run-length rules on a sequence of int64 tokens.
// Each round: (1) every maximal run a^k (k>=2) becomes the power symbol P(a,k); (2) digrams with count >= max(2, top/2)
// are replaced (most frequent first, skipping any that could overlap one already chosen). Stops when no digram occurs twice.
// OUT.gram (text): "T id key" terminals, "R id a b" pair rules, "P id a k" power rules, then "S" + final sequence ids.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <unordered_map>
#include <algorithm>
#include <cstdint>
using namespace std;
struct H{size_t operator()(uint64_t x)const{x^=x>>33;x*=0xff51afd7ed558ccdULL;x^=x>>33;x*=0xc4ceb9fe1a85ec53ULL;x^=x>>33;return x;}};
int main(int argc,char**argv){
  FILE*f=fopen(argv[1],"rb"); vector<int64_t> raw; {int64_t b[4096]; size_t n; while((n=fread(b,8,4096,f))>0) raw.insert(raw.end(),b,b+n);} fclose(f);
  if(argc>3){size_t np=atoll(argv[3]); if(np<raw.size()) raw.resize(np);}
  unordered_map<uint64_t,int,H> tid; vector<int64_t> tkey; vector<int> s(raw.size());
  for(size_t i=0;i<raw.size();i++){auto it=tid.find(raw[i]); if(it==tid.end()){it=tid.emplace(raw[i],(int)tkey.size()).first; tkey.push_back(raw[i]);} s[i]=it->second;}
  size_t n0=s.size(); int nT=tkey.size();
  struct Rule{char t;int a;int b;}; vector<Rule> rules; // id = nT + index
  unordered_map<uint64_t,int,H> powid, pairid;
  int rounds=0;
  for(;;){
    // collapse runs
    {size_t w=0; for(size_t i=0;i<s.size();){size_t j=i; while(j<s.size()&&s[j]==s[i])j++; size_t k=j-i;
      if(k>=2){uint64_t key=((uint64_t)s[i]<<32)|(uint32_t)k; auto it=powid.find(key); if(it==powid.end()){it=powid.emplace(key,nT+(int)rules.size()).first; rules.push_back({'P',s[i],(int)k});} s[w++]=it->second;}
      else s[w++]=s[i]; i=j;} s.resize(w);}
    unordered_map<uint64_t,int,H> cnt; cnt.reserve(s.size()/2+16);
    for(size_t i=0;i+1<s.size();i++) cnt[((uint64_t)s[i]<<32)|(uint32_t)s[i+1]]++;
    int top=0; for(auto&kv:cnt) if(kv.second>top) top=kv.second;
    if(top<2) break; int thr=max(2,(top+1)/2);
    // select digrams by descending count; a symbol may not be the first half of one and the second half of another,
    // so occurrences of selected digrams never overlap
    {vector<pair<int,uint64_t>> cand; for(auto&kv:cnt) if(kv.second>=thr) cand.push_back({-kv.second,kv.first}); sort(cand.begin(),cand.end());
     unordered_map<int,char> role; for(auto&c:cand){int x=c.second>>32,y=(uint32_t)c.second; auto ix=role.find(x),iy=role.find(y);
       if((ix!=role.end()&&ix->second!='L')||(iy!=role.end()&&iy->second!='R')){cnt[c.second]=0;continue;} role[x]='L'; role[y]='R';}}
    size_t w=0; bool any=false;
    for(size_t i=0;i<s.size();){
      if(i+1<s.size()){uint64_t key=((uint64_t)s[i]<<32)|(uint32_t)s[i+1]; auto c=cnt.find(key);
        if(c->second>=thr){auto it=pairid.find(key); if(it==pairid.end()){it=pairid.emplace(key,nT+(int)rules.size()).first; rules.push_back({'R',s[i],s[i+1]});} s[w++]=it->second; i+=2; any=true; continue;}}
      s[w++]=s[i]; i++;}
    s.resize(w); rounds++; if(!any) break;
  }
  FILE*o=fopen(argv[2],"w");
  for(int i=0;i<nT;i++) fprintf(o,"T %d %lld\n",i,(long long)tkey[i]);
  for(size_t i=0;i<rules.size();i++) fprintf(o,"%c %d %d %d\n",rules[i].t,nT+(int)i,rules[i].a,rules[i].b);
  fprintf(o,"S"); for(int x:s) fprintf(o," %d",x); fprintf(o,"\n"); fclose(o);
  // grammar size = final length + 2 per rule
  printf("%zu %d %zu %zu %zu %d\n",n0,nT,rules.size(),s.size(),s.size()+2*rules.size(),rounds);
}
