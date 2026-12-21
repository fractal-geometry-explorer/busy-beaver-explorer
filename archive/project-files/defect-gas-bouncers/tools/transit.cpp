// Decompose a run into travel stretches and transits; catalogue transits exactly.
// usage: transit M N K TRset TLset out.tsv
#include <bits/stdc++.h>
using namespace std;
int W[6][2],D[6][2],S[6][2],H[6][2];
int TR[6][2],TL[6][2];
int main(int argc,char**argv){
  string m=argv[1]; long long N=atoll(argv[2]); int K=atoi(argv[3]);
  for(int i=0;i<6;i++)for(int r=0;r<2;r++){const char*t=m.c_str()+7*i+3*r; if(t[2]=='-'){H[i][r]=1;continue;} H[i][r]=0;W[i][r]=t[0]-'0';D[i][r]=t[1]=='R'?1:-1;S[i][r]=t[2]-'A';}
  auto pr=[&](const char*s,int T[6][2]){for(const char*c=s;*c;){T[c[0]-'A'][c[1]-'0']=1; c+=2; if(*c==',')c++;}};
  memset(TR,0,sizeof TR);memset(TL,0,sizeof TL); pr(argv[4],TR); pr(argv[5],TL);
  int L=1<<25; vector<unsigned char> tp(L,0); long p=L/2,lo=p,hi=p; int st=0;
  int run=0,rdir=0; bool trav=false, intr=false;
  long p0=0,a=0,b=0; int s0=0; long long t0=0; vector<pair<long,unsigned char>> wl;
  struct V{string val; long long cnt,first,last; long side;};
  unordered_map<string,V> cat; long long ntr=0,bad=0;
  for(long long n=0;n<N;n++){
    int r=tp[p];
    if(H[st][r]){ printf("HALT at %lld\n",n); break;}
    int d=D[st][r]; bool ts=(d==1?TR[st][r]:TL[st][r]);
    long pp=p; int ps=st; unsigned char old=tp[p];
    tp[p]=W[st][r];
    if(ts && d==rdir) run++; else if(ts){run=1;rdir=d;} else {run=0;rdir=0;}
    p+=d; st=S[st][r]; if(p<lo)lo=p; if(p>hi)hi=p;
    bool nt=run>=K;
    if(intr){ wl.push_back({pp,old}); a=min(a,p); b=max(b,p);}
    if(trav && !nt){ intr=true; p0=pp; s0=ps; t0=n; a=min(pp,p); b=max(pp,p); wl.clear(); wl.push_back({pp,old}); }
    if(!trav && nt && intr){
      intr=false; ntr++;
      string after(tp.begin()+a,tp.begin()+b+1);
      string before=after; for(int i=wl.size()-1;i>=0;i--) before[wl[i].first-a]=wl[i].second;
      for(auto&c:before)c+='0'; for(auto&c:after)c+='0';
      string key=string(1,'A'+s0)+" "+to_string(p0-a)+" "+before;
      string val=string(1,'A'+st)+" "+to_string(p-a)+" "+after+" "+to_string(n+1-t0);
      long side = (a-lo < hi-b)? -(a-lo) : (hi-b); // distance to nearest end, sign: neg=left end
      auto it=cat.find(key);
      if(it==cat.end()) cat[key]={val,1,t0,t0,side};
      else { if(it->second.val!=val) bad++; it->second.cnt++; it->second.last=t0; if(llabs(side)<llabs(it->second.side)) it->second.side=side;}
    }
    trav=nt;
  }
  FILE*f=fopen(argv[6],"w");
  for(auto&kv:cat) fprintf(f,"%lld\t%lld\t%lld\t%ld\t%s\t%s\n",kv.second.cnt,kv.second.first,kv.second.last,kv.second.side,kv.first.c_str(),kv.second.val.c_str());
  fclose(f);
  printf("transits %lld distinct %zu nondet %lld span %ld\n",ntr,cat.size(),bad,hi-lo);
}
