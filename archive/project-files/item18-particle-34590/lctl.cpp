// lctl: letter-window closed tape language search (C++ port of tctl.py, scalable).
// letters: 0,1 cells; 2 = H (blank beyond); 3+c-1 = run of c copies of w (c<T), 3+T-1 = run >= T.
// usage: lctl MACHINE KR T [KL] [maxrounds]
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64;
int TB[6][2][3]; bool HALT[6][2];
const int H=2;
struct Side{
  int K,T,w0,w1;
  u64 get(u64 W,int i)const{return (W>>(4*i))&15;}
  u64 set(u64 W,int i,u64 v)const{return (W&~(15ULL<<(4*i)))|(v<<(4*i));}
  bool isrun(u64 a)const{return a>=3;}
  u64 canon(u64 W)const{ for(int i=0;i<K;i++) if(get(W,i)==H){ for(int j=i+1;j<K;j++) W=set(W,j,H); break;} return W;}
  u64 blank()const{u64 W=0;for(int i=0;i<K;i++)W=set(W,i,H);return W;}
  u64 push(int x,u64 W2)const{
    // returns window of x . stream(W2)
    u64 out=0; int n=0; u64 a[20];
    if(get(W2,0)==H){ if(x==0){a[0]=H;n=1;} else {a[0]=1;a[1]=H;n=2;} }
    else if(x==w0 && get(W2,0)==(u64)w1){
      if(K>1 && isrun(get(W2,1))){ int c=get(W2,1)-2; c=min(c+1,T); a[n++]=2+c; for(int i=2;i<K;i++)a[n++]=get(W2,i);}
      else { a[n++]=3; for(int i=1;i<K;i++)a[n++]=get(W2,i);}
    } else { a[n++]=x; for(int i=0;i<K;i++)a[n++]=get(W2,i);}
    if(n>K)n=K;
    for(int i=0;i<n;i++)out=set(out,i,a[i]);
    for(int i=n;i<K;i++)out=set(out,i,H);
    return canon(out);
  }
};
struct Auto{
  const Side*S; vector<u64> win; unordered_map<u64,int> idx;
  vector<vector<pair<int,int>>> pops; vector<vector<int>> preds[2]; int acc;
  void build(const Side&s,const vector<u64>&w){
    S=&s; win=w; idx.clear(); for(size_t i=0;i<w.size();i++)idx[w[i]]=i;
    int n=w.size(); pops.assign(n,{}); preds[0].assign(n,{}); preds[1].assign(n,{});
    for(int b=0;b<n;b++)for(int x=0;x<2;x++){u64 p=s.push(x,w[b]); auto it=idx.find(p); if(it!=idx.end()){int a=it->second; pops[a].push_back({x,b}); preds[x][b].push_back(a);} }
    acc=idx[s.blank()]; pops[acc].push_back({0,acc}); preds[0][acc].push_back(acc);
  }
};
string show(const Side&s,u64 W){string r;for(int i=0;i<s.K;i++){u64 a=s.get(W,i); if(a==H){r+="#";break;} if(a<2)r+=char('0'+a); else {int c=a-2; r+= c>=s.T? "w+":"w"+to_string(c);} r+=" ";}return r;}
int main(int argc,char**argv){
  string M=argv[1]; int KR=atoi(argv[2]),T=atoi(argv[3]); int KL=argc>4?atoi(argv[4]):KR; int maxr=argc>5?atoi(argv[5]):100000;
  for(int i=0;i<6;i++)for(int r=0;r<2;r++){string t=M.substr(7*i+3*r,3); if(t[2]=='-'){HALT[i][r]=1;} else {HALT[i][r]=0;TB[i][r][0]=t[0]-'0';TB[i][r][1]=t[1]=='R'?1:-1;TB[i][r][2]=t[2]-'A';}}
  Side SL{KL,T,0,1},SR{KR,T,1,0};
  if(T+2>15||KL>16||KR>16){fprintf(stderr,"too big\n");return 1;}
  set<u64> WL{SL.blank()},WR{SR.blank()};
  Auto AL,AR; vector<array<int,3>> S;
  for(int rnd=0;rnd<maxr;rnd++){
    AL.build(SL,vector<u64>(WL.begin(),WL.end())); AR.build(SR,vector<u64>(WR.begin(),WR.end()));
    unordered_map<u64,u64> par; unordered_set<u64> seen; deque<array<int,3>> todo; S.clear();
    auto key=[&](int s,int l,int r){return ((u64)s<<58)|((u64)l<<29)|(u64)r;};
    array<int,3> st0={0,AL.acc,AR.acc}; seen.insert(key(0,AL.acc,AR.acc)); todo.push_back(st0);
    set<u64> needL,needR; long halts=0; u64 fh=0;
    while(!todo.empty()){
      auto c=todo.front();todo.pop_front(); S.push_back(c);
      int st=c[0],ql=c[1],qr=c[2];
      for(auto [x,qr2]:AR.pops[qr]){
        if(HALT[st][x]){ if(!halts) fh=key(st,ql,qr); halts++;continue;}
        int w=TB[st][x][0],d=TB[st][x][1],s2=TB[st][x][2];
        vector<array<int,3>> outs;
        if(d==1){u64 p=SL.push(w,AL.win[ql]); auto it=AL.idx.find(p); if(it==AL.idx.end()){needL.insert(p);continue;} outs.push_back({s2,it->second,qr2});}
        else{u64 p1=SR.push(w,AR.win[qr2]); auto it=AR.idx.find(p1); if(it==AR.idx.end()){needR.insert(p1);continue;}
          for(auto [y,ql2]:AL.pops[ql]){u64 p0=SR.push(y,p1); auto i2=AR.idx.find(p0); if(i2==AR.idx.end()){needR.insert(p0);continue;} outs.push_back({s2,ql2,i2->second});}}
        for(auto&n:outs){u64 k=key(n[0],n[1],n[2]); if(!seen.count(k)){seen.insert(k);par[k]=key(st,ql,qr);todo.push_back(n);}}
      }
    }
    fprintf(stderr,"round %d WL %zu WR %zu S %zu need %zu halts %ld\n",rnd,WL.size(),WR.size(),S.size(),needL.size()+needR.size(),halts);
    if(needL.empty()&&needR.empty()){
      printf("CLOSED KR %d KL %d T %d WL %zu WR %zu S %zu halting %ld\n",KR,KL,T,WL.size(),WR.size(),S.size(),halts);
      int shown=0;
      for(auto&c:S){for(auto [x,qr2]:AR.pops[c[2]]) if(HALT[c[0]][x]&&shown<15){shown++; printf("  halt %c %d L: %s R: %s\n",'A'+c[0],x,show(SL,AL.win[c[1]]).c_str(),show(SR,AR.win[c[2]]).c_str());}}
      if(halts && getenv("TRACE")){ u64 k=fh; vector<u64> path; while(true){path.push_back(k); auto it=par.find(k); if(it==par.end())break; k=it->second;} int lim=atoi(getenv("TRACE")); printf("trace length %zu\n",path.size()); for(int i=min((int)path.size()-1,lim);i>=0;i--){u64 kk=path[i]; int a=kk>>58,b=(kk>>29)&((1<<29)-1),c=kk&((1<<29)-1); printf("T %c  L: %s | R: %s\n",'A'+a,show(SL,AL.win[b]).c_str(),show(SR,AR.win[c]).c_str());} }
      return halts?2:0;
    }
    for(u64 p:needL)WL.insert(p); for(u64 p:needR)WR.insert(p);
  }
  printf("NO CLOSURE\n"); return 3;
}
