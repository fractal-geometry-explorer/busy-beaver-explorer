// Learn the transitions of a DFA that the real run uses on its left half (read from the far left), then write the
// DFA with every unused transition sent to a new dead state (self-loops).  The left half changes only at the head,
// so the DFA state after each left cell is kept in an array.
// usage: learn MACHINE DFAIN STEPS MIRROR(0/1) > DFAOUT
#include <bits/stdc++.h>
using namespace std;
int main(int argc,char**argv){
  char*m=argv[1]; FILE*F=fopen(argv[2],"r"); int n; if(fscanf(F,"%d",&n)!=1) return 2; vector<array<int,2>> D(n);
  for(int i=0;i<n;i++) if(fscanf(F,"%d %d",&D[i][0],&D[i][1])!=2) return 2; fclose(F);
  long N=atol(argv[3]); int mir=atoi(argv[4]);
  int W[6][2],Dd[6][2],S[6][2];
  for(int f=0;f<6;f++)for(int b=0;b<2;b++){char*s=m+7*f+3*b; if(s[0]=='-'){S[f][b]=-1;continue;} W[f][b]=s[0]-'0'; Dd[f][b]=(s[1]=='R'?1:-1)*(mir?-1:1); S[f][b]=s[2]-'A';}
  const int SZ=1<<24; vector<unsigned char> tp(SZ,0); vector<int> ls(SZ,0); // ls[p] = DFA state after cells < p
  int pos=SZ/2, st=0; vector<array<char,2>> used(n,{0,0}); used[0][0]=1;
  // cells left of pos: all 0 (state 0 loops) -> ls[pos]=0
  ls[pos]=0;
  for(long t=0;t<N;t++){
    int b=tp[pos]; if(S[st][b]<0){fprintf(stderr,"halt at %ld\n",t);break;}
    tp[pos]=W[st][b]; int d=Dd[st][b]; st=S[st][b];
    if(d==1){ int q=ls[pos]; int c=tp[pos]; used[q][c]=1; ls[pos+1]=D[q][c]; pos++; }
    else { pos--; }
    if(pos<2||pos>SZ-3){fprintf(stderr,"tape end at %ld\n",t);break;}
  }
  int cnt=0; for(int i=0;i<n;i++) for(int c=0;c<2;c++) cnt+=used[i][c];
  fprintf(stderr,"used transitions %d of %d\n",cnt,2*n);
  printf("%d\n",n+1); for(int i=0;i<n;i++) printf("%d %d\n",used[i][0]?D[i][0]:n, used[i][1]?D[i][1]:n); printf("%d %d\n",n,n);
}
