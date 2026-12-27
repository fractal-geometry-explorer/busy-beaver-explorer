// edgecps.cpp: the closed set of edgecps.py (edge zone kept exact, n-gram closed position set elsewhere, never
// visited cells a third symbol '_'), compiled.  Edge on the left; pass R to mirror the machine.
// usage: edgecps MACHINE SIDE(L|R) Z n [limit=20000000] [from=0]
//   from > 0: start from the real configuration at the first step >= from where the head is more than Z+n cells
//   from the edge (the steps before it are a plain run without a halt).
// prints the sizes and the halting configurations left in the closure; none means the machine never halts.
#include <bits/stdc++.h>
using namespace std;
int W[6][2],D[6][2],S[6][2],H[6][2];
int Z,N; size_t LIMIT=20000000;
unordered_set<string> C,LG,RG,ZS,HALT; unordered_map<string,vector<string>> ZSby;
vector<string> todo;
// config strings: zone "Z" u "[" s c v "|" R ; bulk "B" L "[" s c R   (s as letter)
inline void add(const string&k){ if(C.insert(k).second) todo.push_back(k); }
inline int val(char c){return c=='1';}
void ext(const string&R, vector<string>&out){ out.clear(); for(char z: {'0','1','_'}){ if(R.back()=='_'&&z!='_')continue; string nR=R.substr(1)+z; if(RG.count(nR))out.push_back(nR);} }
int main(int argc,char**argv){
  string m=argv[1]; bool mir=argv[2][0]=='R'; Z=atoi(argv[3]); N=atoi(argv[4]); if(argc>5)LIMIT=atoll(argv[5]); long long from=argc>6?(long long)atof(argv[6]):0;
  for(int i=0;i<6;i++)for(int r=0;r<2;r++){const char*t=m.c_str()+7*i+3*r; if(t[2]=='-'){H[i][r]=1;continue;} H[i][r]=0;W[i][r]=t[0]-'0';D[i][r]=(t[1]=='R'?1:-1)*(mir?-1:1);S[i][r]=t[2]-'A';}
  string blank(N,'_'); RG.insert(blank);
  if(from==0){ add(string("Z[")+'A'+'_'+"|"+blank); }
  else {
    long L=1L<<24; vector<char> tp(L,0); long p=L/2,lo=p,hi=p; int st=0; long long k=0;
    while(!(k>=from && p-lo>Z+N)){ int r=tp[p]; if(H[st][r]){printf("halts at step %lld\n",k);return 1;} tp[p]=W[st][r]; int d=D[st][r]; st=S[st][r]; p+=d; k++; if(p<lo)lo=p; if(p>hi)hi=p; }
    auto g=[&](long x)->char{ return (x>=lo&&x<=hi)?('0'+tp[x]):'_'; };
    auto win=[&](long a,int len){ string s; for(int i=0;i<len;i++)s+=g(a+i); return s; };
    for(long a=lo+Z-N;a<=p-N;a++)LG.insert(win(a,N));
    for(long a=p+1;a<=hi+N+2;a++)RG.insert(win(a,N));
    string zw=win(lo,Z); ZS.insert(zw); ZSby[zw.substr(Z-N)].push_back(zw);
    add(string("B")+win(p-N,N)+"["+char('A'+st)+g(p)+win(p+1,N));
    printf("seeded with the real configuration at step %lld (tape %ld cells)\n",k,hi-lo+1);
  }
  vector<string> ex; int rounds=0;
  while(true){ rounds++; size_t a=LG.size(),b=RG.size(),c=ZS.size();
    todo.assign(C.begin(),C.end());
    while(!todo.empty()){ string cfg=move(todo.back()); todo.pop_back();
      size_t br=cfg.find('['); int s=cfg[br+1]-'A'; char c0=cfg[br+2]; int r=val(c0);
      if(H[s][r]){HALT.insert(cfg);continue;}
      char w='0'+W[s][r]; int d=D[s][r]; char ns='A'+S[s][r];
      if(cfg[0]=='Z'){ string u=cfg.substr(1,br-1); size_t bar=cfg.find('|',br); string v=cfg.substr(br+3,bar-br-3); string R=cfg.substr(bar+1);
        if(d==1){ string nu=u+w;
          if(!v.empty()) add("Z"+nu+"["+ns+v[0]+v.substr(1)+"|"+R);
          else if((int)nu.size()>=Z){ if(ZS.insert(nu).second) ZSby[nu.substr(nu.size()-N)].push_back(nu); ext(R,ex); for(auto&nR:ex) add("B"+nu.substr(nu.size()-N)+"["+ns+R[0]+nR); }
          else { ext(R,ex); for(auto&nR:ex) add("Z"+nu+"["+ns+R[0]+"|"+nR); }
        } else { string nv=string(1,w)+v; char nc; string nu; if(!u.empty()){nc=u.back();nu=u.substr(0,u.size()-1);} else {nc='_';}
          if((int)(nu.size()+1+nv.size())>Z){ RG.insert(R); R=string(1,nv.back())+R.substr(0,R.size()-1); nv.pop_back(); }
          add("Z"+nu+"["+ns+nc+nv+"|"+R); }
      } else { string L=cfg.substr(1,br-1); string R=cfg.substr(br+3);
        if(d==1){ LG.insert(L); string nL=L.substr(1)+w; ext(R,ex); for(auto&nR:ex) add("B"+nL+"["+ns+R[0]+nR); }
        else { RG.insert(R); string nR=string(1,w)+R.substr(0,R.size()-1);
          for(char z: {'0','1'}){ string nL=string(1,z)+L.substr(0,L.size()-1); if(LG.count(nL)) add("B"+nL+"["+ns+L.back()+nR); }
          auto it=ZSby.find(L); if(it!=ZSby.end()) for(auto&zw:it->second) add("Z"+zw.substr(0,zw.size()-1)+"["+ns+zw.back()+"|"+nR); }
      }
      if(C.size()>LIMIT){ printf("limit reached: no result (%zu configurations, %zu zone words)\n",C.size(),ZS.size()); return 2; }
    }
    fprintf(stderr,"round %d: %zu configs, %zu left grams, %zu right grams, %zu zone words, %zu halting\n",rounds,C.size(),LG.size(),RG.size(),ZS.size(),HALT.size());
    if(a==LG.size()&&b==RG.size()&&c==ZS.size())break;
  }
  printf("%zu configurations, %zu left %d-grams, %zu right %d-grams, %zu zone words of %d cells, %zu halting\n",C.size(),LG.size(),N,RG.size(),N,ZS.size(),Z,HALT.size());
  int k=0; for(auto&h:HALT){ if(k++<12)printf("  halting: %s\n",h.c_str()); }
  if(HALT.empty()) printf("CLOSED WITHOUT A HALT: the machine never halts from blank tape (if this program is right)\n");
}
