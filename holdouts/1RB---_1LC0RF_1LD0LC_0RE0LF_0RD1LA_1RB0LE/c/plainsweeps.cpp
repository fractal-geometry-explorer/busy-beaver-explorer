// plain simulation from C>0 (01101)^12 W: first sweep whose end is not  000 (01101)^(12+s) W' ; prints that sweep and W before it
#include <bits/stdc++.h>
using namespace std; typedef long long ll;
const char*M="1RB---_1LC0RF_1LD0LC_0RE0LF_0RD1LA_1RB0LE";
int main(int c,char**v){int Wr[6][2],D[6][2],S[6][2];for(int s=0;s<6;s++)for(int r=0;r<2;r++){const char*p=M+s*7+r*3;if(p[0]=='-')S[s][r]=-1;else{Wr[s][r]=p[0]-'0';D[s][r]=p[1]=='R'?1:-1;S[s][r]=p[2]-'A';}}
 ifstream f(v[1]);string W;f>>W;ll N=atof(v[2]);int G=1<<23;string s=string(G,'0')+"0";for(int i=0;i<12;i++)s+="01101";ll w0=s.size();s+=W;vector<char>t(s.size()+G);for(size_t i=0;i<s.size();i++)t[i]=s[i]-'0';
 ll h=G,lo=G,mx=s.size()-1,last=0,sw=0;int q=2;string P=W;
 for(ll k=0;k<N;k++){int r=t[h];if(S[q][r]<0){printf("HALT at %lld sweep %lld\n",k,sw);return 0;}t[h]=Wr[q][r];h+=D[q][r];q=S[q][r];if(h>mx)mx=h;
  if(h<lo){lo=h;if(k-last>50){ // sweep end expected: state C, tape from lo: 0 0 0 (01101)...
    bool ok=q==2&&lo==G-2-5*sw;if(ok)for(ll i=0;i<5*(12+sw)&&ok;i++)ok=t[lo+3+i]==("01101"[i%5]-'0');
    if(!ok){printf("%lld %s\n",sw,P.c_str());fprintf(stderr,"steps %lld\n",k);return 0;}
    {P.resize(mx-w0+1);for(ll i=w0;i<=mx;i++)P[i-w0]='0'+t[i];}
    sw++;} last=k;}
  else if(k-last>2000000000LL){printf("%lld %s\n",sw,P.c_str());return 0;}}
 printf("no end by sweep %lld\n",sw);}
