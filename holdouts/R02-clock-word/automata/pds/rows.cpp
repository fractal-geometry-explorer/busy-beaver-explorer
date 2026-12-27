// Nerode rows of right tapes with respect to "is the rest of the trip safe?".
// Sample reachable configurations (u, s, v) of real trips on random L1 words; rows = right tapes v (and their
// suffixes), columns = (u, s).  Entry (v,(u,s)) = outcome of running the trip from wall u s> v.
// usage: rows NTRIPS NCOLS MAXROWS SEED [maxdigit]     env FOOL=n: fooling sets among n sampled trip configurations instead
#include <bits/stdc++.h>
using namespace std;
static const char*TAB="1LB---1LC1LF1RD1LE1RB1RD0LB0LC1LA0RF";
int W[6][2],D[6][2],S[6][2];
bool inL1(const string&t,size_t from){ // cells t[from..] stripped
  size_t e=t.size(); while(e>from&&t[e-1]==0) e--; if(e==from) return false; if(t[from]!=1) return false;
  vector<int> runs; int c=0; for(size_t i=from;i<e;i++){ if(t[i]) c++; else { if(c==0) return false; runs.push_back(c); c=0; } } runs.push_back(c);
  for(size_t i=0;i+1<runs.size();i++) if(runs[i]%4!=1&&runs[i]%4!=2) return false; return runs.back()%4==2; }
// outcome: 0 exit, 1 good return, 2 halt, 3 wrong return, 4 return outside L1, 5 cap
int run(const string&u,int st,const string&v,long cap,vector<tuple<string,int,string>>*rec=0,mt19937*rng=0,double pr=0){
  string t=u+v; t.resize(t.size()+64,0); long pos=u.size(); long hi=u.size()+v.size();
  for(long n=0;n<cap;n++){
    if(rec&&pr>0&&((*rng)()%1000000)<pr*1000000){ rec->push_back({t.substr(0,pos),st,t.substr(pos,max(hi,pos+1)-pos)}); }
    int b=t[pos]; if(S[st][b]<0) return 2;
    t[pos]=W[st][b]; pos+=D[st][b]; st=S[st][b];
    if(pos<0) return 0;
    if(pos==0&&st==4&&t[0]==1){ for(int i=0;i<6;i++) if(t[i]!=1) return 3; if(t[6]!=0) return 3; return inL1(t,7)?1:4; }
    if(pos+2>=(long)t.size()) t.resize(t.size()*2,0);
    if(pos>hi) hi=pos; }
  return 5; }
int main(int argc,char**argv){
  for(int s=0;s<6;s++)for(int b=0;b<2;b++){const char*t=TAB+(s*2+b)*3; if(t[0]=='-'){S[s][b]=-1;continue;} W[s][b]=t[0]-'0';D[s][b]=t[1]=='R'?1:-1;S[s][b]=t[2]-'A';}
  int NT=atoi(argv[1]),NC=atoi(argv[2]),MR=atoi(argv[3]); mt19937 rng(atoi(argv[4])); int md=argc>5?atoi(argv[5]):3;
  vector<tuple<string,int,string>> rec; long oc[6]={0};
  for(int t=0;t<NT;t++){ string v; int nb=1+rng()%8; for(int i=0;i<nb;i++){ bool last=i==nb-1; bool c=last||rng()%5==0; int m=rng()%2?0:rng()%(md+1); v+=string(4*m+(c?2:1),1); v+=string(1,0);} 
    string u(6,0); string v0=string(1,0)+v; oc[run(u,5,v0,2000000,&rec,&rng,0.02)]++; }
  fprintf(stderr,"trips: exit %ld ret %ld halt %ld wrong %ld out %ld cap %ld; sampled configs %zu\n",oc[0],oc[1],oc[2],oc[3],oc[4],oc[5],rec.size());
  if(getenv("FOOL")){ int n=min((int)rec.size(),atoi(getenv("FOOL"))); shuffle(rec.begin(),rec.end(),rng);
    vector<vector<char>> cross(n,vector<char>(n,0));
    #pragma omp parallel for schedule(dynamic,4)
    for(int i=0;i<n;i++) for(int j=0;j<n;j++) if(i!=j&&get<1>(rec[i])==get<1>(rec[j])){ int o=run(get<0>(rec[i]),get<1>(rec[i]),get<2>(rec[j]),300000); cross[i][j]=(o==2)?1:(o==4)?2:0; }
    for(int lvl=1;lvl<=2;lvl++) for(int s=0;s<6;s++){ vector<int> idx; for(int i=0;i<n;i++) if(get<1>(rec[i])==s) idx.push_back(i); if(idx.empty()) continue;
      auto cf=[&](int i,int j){ return (cross[i][j]&&cross[i][j]<=lvl)||(cross[j][i]&&cross[j][i]<=lvl); };
      size_t best=0; for(int rep=0;rep<300;rep++){ shuffle(idx.begin(),idx.end(),rng); vector<int> cl; for(int i:idx){ bool ok=true; for(int j:cl) if(!cf(i,j)){ok=false;break;} if(ok) cl.push_back(i);} best=max(best,cl.size()); }
      long conf=0; for(int i:idx) for(int j:idx) if(i<j&&cf(i,j)) conf++;
      printf("%s state %c: %zu samples, %ld conflicting pairs, largest clique found %zu\n",lvl==1?"halt only":"halt or return outside L1",'A'+s,idx.size(),conf,best); }
    return 0; }
  auto strip=[](string v){ while(!v.empty()&&v.back()==0) v.pop_back(); return v; };
  // columns
  shuffle(rec.begin(),rec.end(),rng); set<pair<string,int>> cs; vector<pair<string,int>> cols;
  for(auto&r:rec){ pair<string,int> k={get<0>(r),get<1>(r)}; if(cs.insert(k).second) cols.push_back(k); if((int)cols.size()>=NC) break; }
  // rows: sampled v and all suffixes
  set<string> rs; vector<string> rows; for(auto&r:rec){ string v=strip(get<2>(r)); for(size_t i=0;i<=v.size();i++){ string sfx=v.substr(i); if(rs.insert(sfx).second) rows.push_back(sfx);} if((int)rows.size()>=MR) break; }
  fprintf(stderr,"rows %zu cols %zu\n",rows.size(),cols.size());
  map<string,int> cls; vector<int> rc(rows.size()); vector<string> sig(rows.size()); long capc=0;
  #pragma omp parallel for schedule(dynamic,64)
  for(size_t i=0;i<rows.size();i++){ string s; for(auto&c:cols){ int o=run(c.first,c.second,rows[i],300000); s+=char('0'+o);} sig[i]=s; }
  for(size_t i=0;i<rows.size();i++){ for(char ch:sig[i]) if(ch=='5') capc++; }
  for(int mode=0;mode<2;mode++){ cls.clear(); for(size_t i=0;i<rows.size();i++){ string s=sig[i]; if(mode==1) for(char&ch:s) ch=(ch!='2')?'+':'-'; cls.emplace(s,cls.size()); }
    printf("%s: %zu distinct rows among %zu right tapes, %zu columns (cap hits %ld)\n",mode?"halt or not":"full outcome",cls.size(),rows.size(),cols.size(),capc); }
  // growth of the number of classes with the number of columns (safe/unsafe)
  for(size_t nc=8;nc<=cols.size();nc*=2){ set<string> c2; for(size_t i=0;i<rows.size();i++){ string s=sig[i].substr(0,nc); for(char&ch:s) ch=(ch!='2')?'+':'-'; c2.insert(s);} printf("  first %zu columns: %zu classes\n",nc,c2.size()); }
  for(size_t nr=rows.size()/16;nr<=rows.size();nr*=2){ set<string> c2; for(size_t i=0;i<nr;i++){ string s=sig[i]; for(char&ch:s) ch=(ch!='2')?'+':'-'; c2.insert(s);} printf("  first %zu rows: %zu classes\n",nr,c2.size()); }
}
