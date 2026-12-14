// Decoupling test for a right-side FAR DFA: every ~EVERY steps the right part (head cell to right end) is replaced by a random
// word of the grammar H (A S)* A in the same DFA class (env HS, SS). FAR is sound only if no such run halts.
// usage: reswap TABLE.dfa RUNS STEPS EVERY
// repeated class-mate replacement of the right part; detect out-of-grammar (sink) and halts
#include <bits/stdc++.h>
using namespace std;
int W[6][2]={{1,0},{0,0},{1,1},{0,-1},{1,0},{1,1}};
int M[6][2]={{1,1},{-1,1},{-1,-1},{-1,0},{-1,-1},{1,-1}};
int N[6][2]={{1,1},{2,0},{4,3},{4,-1},{5,2},{0,1}};
vector<array<int,2>> T; int SINK=-1;
mt19937_64 rng(11);
vector<string> HS, SS;
int cls(const vector<char>& t,long a,long b){ int r=0; for(long i=b;i>=a;i--) r=T[r][t[i]]; return r; }
int clsS(const string& w){ int r=0; for(int i=(int)w.size()-1;i>=0;i--) r=T[r][w[i]-'0']; return r; }
string randw(int maxsep,int maxa){ string w=HS[rng()%HS.size()]; int ns=rng()%(maxsep+1); for(int j=0;j<ns;j++){ int a=1+rng()%maxa; for(int q=0;q<a;q++) w+="10"; w+=SS[rng()%SS.size()]; } int a=1+rng()%maxa; for(int q=0;q<a;q++) w+="10"; return w; }
int main(int argc,char**argv){
  FILE*f=fopen(argv[1],"r"); char m[100]; int mir,n; if(fscanf(f,"%s %d %d",m,&mir,&n)!=3) return 1; T.resize(n);
  for(int i=0;i<n;i++) if(fscanf(f,"%d %d",&T[i][0],&T[i][1])!=2) return 1;
  // sink: state with both transitions to itself and not 0
  for(int i=1;i<n;i++) if(T[i][0]==i&&T[i][1]==i) SINK=i;
  { auto split=[](string x){ vector<string> v; string cur; for(char c:x){ if(c=='|'){v.push_back(cur);cur="";} else cur+=c;} v.push_back(cur); return v; }; HS=split(getenv("HS")); SS=split(getenv("SS")); }
  FILE*fs=fopen("/tmp/i24/sinkwords.txt","w");
  int runs=atoi(argv[2]); long long steps=atoll(argv[3]); int every=atoi(argv[4]);
  int bad=0,halts=0;
  for(int run=0;run<runs;run++){
    long SZ=1<<20; vector<char> t(SZ,0); long p=SZ/2,hi=p; int s=0; string log;
    for(long long i=0;i<steps;i++){
      if(p>hi) hi=p;
      if(rng()%every==0){ int c=cls(t,p,hi); 
        for(int tries=0;tries<3000;tries++){ string w=randw(4,6); if(clsS(w)!=c) continue;
          { string before; for(long j=max(0L,p-40);j<=hi&&j<p+80;j++){ if(j==p) before+="["; before+=char(48+t[j]); if(j==p) before+="]"; } log=string("step ")+to_string(i)+" state "+char(65+s)+" before "+before+" new right "+w; }
          for(long j=p;j<=hi;j++) t[j]=0; for(size_t j=0;j<w.size();j++) t[p+j]=w[j]-'0'; hi=p+(long)w.size()-1; break; } }
      int c=cls(t,p,hi); if(c==SINK){ bad++; { string out; long q=p; while(q<=hi){ long k=0,z=q; while(z+1<=hi&&t[z]==1&&t[z+1]==0){k++;z+=2;} if(k>=1){out+="A";q=z;continue;} out+=char(48+t[q]); q++; } fprintf(fs,"%s\n",out.c_str()); } if(bad<=5){ printf("SINK run %d step %lld state %c: ",run,i,'A'+s); for(long j=max(0L,p-30);j<=hi&&j<p+60;j++){ if(j==p) printf("[");printf("%d",t[j]); if(j==p) printf("]");} printf("\n"); } break; }
      int r=t[p]; if(N[s][r]<0){ halts++; printf("HALT run %d step %lld; last swap: %s\n",run,i,log.c_str()); break; }
      t[p]=W[s][r]; p+=M[s][r]; s=N[s][r]; if(p<5||p>SZ-5) break;
    }
  }
  printf("runs %d sink %d halts %d\n",runs,bad,halts); fclose(fs);
}
