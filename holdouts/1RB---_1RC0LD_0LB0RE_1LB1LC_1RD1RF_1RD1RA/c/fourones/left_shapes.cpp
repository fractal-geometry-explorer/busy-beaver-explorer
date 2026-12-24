// left_shapes: direct runs from blank tape (BLANK=1, one run) or from B at the left end of random tapes
// 0 0 (10)^x [0 10 (110)^y (10)^z]{0..NS} 0 10 (110)^c 1 with exponents in 0..PM-1. Prints the distinct left-end
// shapes after step 100 (tape right of the head when B reads a 0 left of every 1, in words a = 10, b = 110, runs of
// a word longer than 3 cut to 3) with counts and an example; halts and totals on stderr. Feed to grammar.py check.
// usage: left_shapes TAPES STEPS_PER_TAPE PM NS SEED [BLANK]
#include <bits/stdc++.h>
using namespace std;
int W[6][2]={{1,-1},{1,0},{0,0},{1,1},{1,1},{1,1}}, Mv[6][2]={{1,0},{1,-1},{-1,1},{-1,-1},{1,1},{1,1}}, S[6][2]={{1,-1},{2,3},{1,4},{1,2},{3,5},{3,0}};
int main(int argc,char**argv){ int NT=atoi(argv[1]); long long maxs=atoll(argv[2]); int PM=atoi(argv[3]); int NS=atoi(argv[4]); mt19937 rng(atoi(argv[5])); int blank=argc>6?atoi(argv[6]):0;
  long long halts=0,events=0; unordered_map<string,long long> shapes; unordered_map<string,string> ex;
  for(int it=0;it<NT;it++){ string r="00",desc; int nseg=rng()%(NS+1); int x=rng()%PM; for(int k=0;k<x;k++) r+="10"; desc="x="+to_string(x);
    for(int sg=0;sg<nseg;sg++){ int y=rng()%PM, z=rng()%PM; r+="010"; for(int k=0;k<y;k++) r+="110"; for(int k=0;k<z;k++) r+="10"; desc+=" ("+to_string(y)+","+to_string(z)+")"; }
    int c=rng()%PM; r+="010"; for(int k=0;k<c;k++) r+="110"; r+="1"; desc+=" c="+to_string(c);
    int L=1<<17; vector<char> t(L,0); int p=L/2,lo=p,hi=p+r.size(); int s=1; if(blank){ s=0; desc="blank"; hi=p; } else for(size_t k=0;k<r.size();k++) t[p+k]=r[k]-'0';
    int lm=p; // leftmost 1 (lazy)
    for(long long st=0;st<maxs;st++){ int rd=t[p]; if(s==0&&rd==1){ halts++; printf("HALT %s after %lld\n",desc.c_str(),st); break; }
      if(s==1&&rd==0&&st>=100){ while(lm<hi&&!t[lm])lm++; while(lm>lo&&t[lm-1])lm--; int q0=lo; // recompute exactly: leftmost one
         if(p<lm){ bool left0=true; for(int q=lo;q<p&&left0;q++) if(t[q]) left0=false; if(left0){ int q=lo; while(q<=hi&&!t[q])q++; if(p<q){ events++;
           string o; int e=hi; while(e>p&&!t[e])e--; int qq=p+1; char last=0; int cnt=0;
           while(qq<=e){ char tk; if(t[qq]&&t[qq+1]&&!t[qq+2]){tk='b';qq+=3;} else if(t[qq]&&!t[qq+1]&&qq+1<=e){tk='a';qq+=2;} else {tk=t[qq]?'1':'0'; qq++;}
              if(tk==last) cnt++; else {last=tk;cnt=1;} if(cnt<=3||tk=='0'||tk=='1') o+=tk; }
           auto itx=shapes.find(o); if(itx==shapes.end()){ shapes[o]=1; ex[o]=desc+" step "+to_string(st); } else itx->second++; } } } }
      t[p]=W[s][rd]; p+=Mv[s][rd]; s=S[s][rd]; if(p<lo)lo=p; if(p>hi)hi=p; if(p<8||p>L-8) break; } }
  fprintf(stderr,"halts %lld, events %lld, shapes %zu\n",halts,events,shapes.size());
  for(auto&e:shapes) printf("%lld %s [%s]\n",e.second,e.first.c_str(),ex[e.first].c_str()); }
