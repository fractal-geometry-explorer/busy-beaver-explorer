#include <stdio.h>
#include <stdlib.h>
#include <string.h>
// stdin: token lines (as runtok). For each: run until R left records in state C or N steps; print "ID i" then compressed tape per record, "HALT" if halts
#define SZ (1<<22)
static unsigned char tape[SZ];
int main(int argc,char**argv){
  const char*M="1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_0RD1LB";
  int W[6][2],D[6][2],S[6][2];
  for(int i=0;i<6;i++)for(int r=0;r<2;r++){const char*t=M+7*i+3*r; if(t[2]=='-'){S[i][r]=-1;continue;} W[i][r]=t[0]-'0';D[i][r]=t[1]=='R'?1:-1;S[i][r]=t[2]-'A';}
  long long N=atof(argv[1]); int R=atoi(argv[2]); static char line[1<<20]; int ln=0;
  while(fgets(line,sizeof line,stdin)){
    int p0=SZ/2,q=p0; int cur=0;
    char*tok=strtok(line," \n");
    while(tok){ if(tok[0]=='I'||tok[0]=='O'){int b=tok[0]=='I';int l=atoi(tok+1);for(int i=0;i<l;i++)tape[q++]=b;cur=!b;}
      else{int k=atoi(tok);for(int i=0;i<k;i++){tape[q++]=cur;cur=!cur;}}
      tok=strtok(NULL," \n");}
    int hi=q-1, lo=p0; int p=p0,s=2; long long n; int rec=0; printf("ID %d\n",ln++);
    for(n=0;n<N&&rec<R;n++){int r=tape[p]; if(S[s][r]<0){printf("HALT %lld\n",n);break;} tape[p]=W[s][r];p+=D[s][r];s=S[s][r]; if(p>hi)hi=p;
      if(p<lo){lo=p; if(s==2){ rec++; int k=0,i=lo; while(i<=hi){int j=i;while(j<=hi&&tape[j]==tape[i])j++;int l=j-i; if(l==1)k++; else{ if(k){printf("%d ",k);k=0;} printf("%c%d ",tape[i]?'I':'O',l);} i=j;} if(k)printf("%d",k); printf("\n"); } }
      if(p<10||p>SZ-10)break;}
    memset(tape+lo-2,0,hi-lo+6);
  }
}
