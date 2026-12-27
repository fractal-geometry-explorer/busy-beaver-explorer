// repair2 IN.bin OUT.json [nprefix]
// Re-Pair *modulo exponents* on a sequence of int64 turn tokens (see turnseq.c).
// A token whose jump |delta| > BIG becomes its class (dir,state,kind) with the jump as a parameter. Each round every
// maximal run Y^m (m >= 2) becomes the symbol Y* carrying (m, the m parameter rows of the copies), and the digrams of
// skeleton symbols with count >= max(2, top/2) are replaced (most frequent first, no overlapping choices), the parameters of the two halves concatenated.
// Output: JSON {"tokens","symbols":[...],"top":[{"s":sym,"n":tokens,"p":params}]} where params is a list whose
// entries are ints or {"m":m,"rows":[params,...]} ("rows" omitted when the copies carry no parameters).
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <unordered_map>
#include <algorithm>
#include <cstdint>
using namespace std;
struct H{size_t operator()(uint64_t x)const{x^=x>>33;x*=0xff51afd7ed558ccdULL;x^=x>>33;x*=0xc4ceb9fe1a85ec53ULL;x^=x>>33;return x;}};
const long BIG=32;
struct Node{char t;int a,b;long v;}; // L leaf v ; C concat a b ; N run of v rows at pool[a..a+v)
vector<Node> nodes; vector<int> pool;
struct El{int s;int p;long n;};
FILE*o;
void emit(int p,bool&first){ // prints comma-separated entries of param list p
  if(p<0) return; Node&nd=nodes[p];
  if(nd.t=='C'){emit(nd.a,first);emit(nd.b,first);return;}
  if(!first) fputc(',',o); first=false;
  if(nd.t=='L'){fprintf(o,"%ld",nd.v);return;}
  fprintf(o,"{\"m\":%ld,\"rows\":[",nd.v);
  for(long i=0;i<nd.v;i++){if(i)fputc(',',o);fputc('[',o);bool f=true;emit(pool[nd.a+i],f);fputc(']',o);}
  fprintf(o,"]}");
}
int main(int argc,char**argv){
  FILE*f=fopen(argv[1],"rb"); vector<int64_t> raw; {int64_t b[4096]; size_t n; while((n=fread(b,8,4096,f))>0) raw.insert(raw.end(),b,b+n);} fclose(f);
  if(argc>3){size_t np=atoll(argv[3]); if(np<raw.size()) raw.resize(np);}
  struct Sym{char t;long a,b;}; vector<Sym> syms; unordered_map<uint64_t,int,H> tid,powid,pairid;
  vector<El> s(raw.size());
  for(size_t i=0;i<raw.size();i++){
    long delta=(raw[i]>>5)-(1L<<40); int low=raw[i]&31; int64_t key; int p=-1; char t='T';
    if(labs(delta)>BIG){key=low|(1LL<<62); t='J'; p=nodes.size(); nodes.push_back({'L',0,0,delta});} else key=raw[i];
    auto it=tid.find(key); if(it==tid.end()){it=tid.emplace(key,(int)syms.size()).first; syms.push_back({t,(long)low,t=='J'?0:delta});}
    s[i]={it->second,p,1};}
  vector<int64_t>().swap(raw);
  size_t n0=s.size(); int rounds=0;
  for(;;){
    {size_t w=0; for(size_t i=0;i<s.size();){size_t j=i; long L=0; bool anyp=false; while(j<s.size()&&s[j].s==s[i].s){L+=s[j].n; anyp|=s[j].p>=0; j++;} size_t k=j-i;
      if(k>=2){uint64_t key=s[i].s; auto it=powid.find(key); if(it==powid.end()){it=powid.emplace(key,(int)syms.size()).first; syms.push_back({'P',(long)s[i].s,0});}
        int p=nodes.size();
        if(anyp){int a=pool.size(); for(size_t q=i;q<j;q++) pool.push_back(s[q].p); nodes.push_back({'N',a,0,(long)k});}
        else nodes.push_back({'L',0,0,(long)k});
        s[w++]={it->second,p,L};}
      else s[w++]=s[i]; i=j;} s.resize(w);}
    unordered_map<uint64_t,int,H> cnt; cnt.reserve(s.size()/2+16);
    for(size_t i=0;i+1<s.size();i++) cnt[((uint64_t)s[i].s<<32)|(uint32_t)s[i+1].s]++;
    int top=0; for(auto&kv:cnt) if(kv.second>top) top=kv.second;
    if(top<2) break; int thr=max(2,(top+1)/2);
    // select digrams by descending count; a symbol may not be the first half of one and the second half of another,
    // so occurrences of selected digrams never overlap
    {vector<pair<int,uint64_t>> cand; for(auto&kv:cnt) if(kv.second>=thr) cand.push_back({-kv.second,kv.first}); sort(cand.begin(),cand.end());
     unordered_map<int,char> role; for(auto&c:cand){int x=c.second>>32,y=(uint32_t)c.second; auto ix=role.find(x),iy=role.find(y);
       if((ix!=role.end()&&ix->second!='L')||(iy!=role.end()&&iy->second!='R')){cnt[c.second]=0;continue;} role[x]='L'; role[y]='R';}}
    size_t w=0;
    for(size_t i=0;i<s.size();){
      if(i+1<s.size()){uint64_t key=((uint64_t)s[i].s<<32)|(uint32_t)s[i+1].s; auto c=cnt.find(key);
        if(c->second>=thr){auto it=pairid.find(key); if(it==pairid.end()){it=pairid.emplace(key,(int)syms.size()).first; syms.push_back({'R',(long)s[i].s,(long)s[i+1].s});}
          int p; if(s[i].p<0)p=s[i+1].p; else if(s[i+1].p<0)p=s[i].p; else {p=nodes.size(); nodes.push_back({'C',s[i].p,s[i+1].p,0});}
          s[w++]={it->second,p,s[i].n+s[i+1].n}; i+=2; continue;}}
      s[w++]=s[i]; i++;}
    s.resize(w); rounds++;
  }
  o=fopen(argv[2],"w");
  fprintf(o,"{\"tokens\":%zu,\"rounds\":%d,\"symbols\":[",n0,rounds);
  for(size_t i=0;i<syms.size();i++) fprintf(o,"%s[\"%c\",%ld,%ld]",i?",":"",syms[i].t,syms[i].a,syms[i].b);
  fprintf(o,"],\"top\":[");
  for(size_t i=0;i<s.size();i++){fprintf(o,"%s{\"s\":%d,\"n\":%ld,\"p\":[",i?",":"",s[i].s,s[i].n); bool fi=true; emit(s[i].p,fi); fprintf(o,"]}");}
  fprintf(o,"]}\n"); fclose(o);
  size_t leaves=0,runs=0; for(auto&nd:nodes){if(nd.t=='L')leaves++; if(nd.t=='N')runs++;}
  printf("%zu %zu %zu %zu %zu %d\n",n0,syms.size(),s.size(),leaves,runs,rounds);
}
