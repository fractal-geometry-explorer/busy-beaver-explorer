// Helpers for py/countdown.py: the mirror machine 1RB---_1LC0RF_1LD0LC_0RE0LF_0RD1LA_1RB0LE run on one side of a boundary.
// Cells are bytes 0/1 in a buffer; cell 0 of the caller's string sits at offset OFF.
#define OFF 4096
static const int T[6][2][3]={{{1,1,1},{0,0,-1}},{{1,-1,2},{0,1,5}},{{1,-1,3},{0,-1,2}},{{0,1,4},{0,-1,5}},{{0,1,3},{1,-1,0}},{{1,1,1},{0,-1,4}}};

// Wall side: cells 0..L-1 (room up to cap). n ticks; in tick t the head enters cell 0 in state drive[t%dl] and the tick
// ends when it leaves to the left, which must be in state C. Returns 0, or t+1 for the first tick that fails, with
// *bad = the other exit state (0..5), -1 halt, -2 too long, -3 out of room. *hi = rightmost cell visited (at least L-1).
long wall_ticks(unsigned char*tape,long L,long cap,const char*drive,int dl,long n,int*bad,long*hi){
  long top=OFF+L-1;
  for(long t=0;t<n;t++){ long h=OFF,steps=0; int st=drive[t%dl]-'A';
    while(1){ const int*a=T[st][tape[h]]; if(a[2]<0){*bad=-1;*hi=top-OFF;return t+1;}
      tape[h]=a[0]; h+=a[1]; st=a[2]; if(h<OFF)break; if(h>top)top=h;
      if(h>=OFF+cap){*bad=-3;*hi=top-OFF;return t+1;} if(++steps>200000000){*bad=-2;*hi=top-OFF;return t+1;} }
    if(st!=2){*bad=st;*hi=top-OFF;return t+1;} }
  *hi=top-OFF; return 0;
}
// Block side: cells 0..L-1. n ticks; in each the head enters the last cell in state C and the tick ends when it leaves
// to the right, which must be in state expect[(t0+t)%el]. Returns 0 or t+1 as above (-3: ran off the left end).
long block_ticks(unsigned char*tape,long L,const char*expect,int el,long t0,long n,int*bad){
  for(long t=0;t<n;t++){ long h=OFF+L-1,steps=0; int st=2;
    while(1){ const int*a=T[st][tape[h]]; if(a[2]<0){*bad=-1;return t+1;}
      tape[h]=a[0]; h+=a[1]; st=a[2]; if(h>=OFF+L)break; if(h<OFF){*bad=-3;return t+1;} if(++steps>200000000){*bad=-2;return t+1;} }
    if(st!=expect[(t0+t)%el]-'A'){*bad=st;return t+1;} }
  return 0;
}
// Whole machine from head cell h0 in state st0 until the k-th leftward crossing of boundary Y (cell Y to cell Y-1), or
// maxsteps. Logs the states of rightward crossings in ent and of leftward crossings in ext (cap entries each).
// Returns the state after the last crossing, -1 halt (then *steps = step count), -2 maxsteps reached, -3 out of room.
long run_cross(unsigned char*tape,long L,long room,long h0,int st0,long Y,long k,long long maxsteps,long*hi,long long*steps,
               char*ent,char*ext,long cap,long*hend,int*stend){
  long h=OFF+h0,top=OFF+L-1,ne=0,nx=0; long long s=0; int st=st0; long r=-2;
  while(s<maxsteps){ const int*a=T[st][tape[h]]; if(a[2]<0){r=-1;break;}
    long hp=h; tape[h]=a[0]; h+=a[1]; st=a[2]; s++; if(h>top)top=h;
    if(h<8||h>=OFF+L+room){r=-3;break;}
    if(hp==OFF+Y-1&&h==OFF+Y){ if(ne<cap)ent[ne++]='A'+st; }
    if(hp==OFF+Y&&h==OFF+Y-1){ if(nx<cap)ext[nx++]='A'+st; if(--k==0){r=st;break;} } }
  ent[ne]=0; ext[nx]=0; *hi=top-OFF; *steps=s; *hend=h-OFF; *stend=st; return r;
}
