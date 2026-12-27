// lit.h: the list program `astep` of lean/End.lean, written out literally from the Lean definitions
// (sx, par, rswL, endS, fromSweep, coreP, coreO, astep), on byte vectors, lists nearest letter first as in Lean.
// Independent of startlist.cpp / jump.cpp except for the checkpoint file layout (loadState).
#pragma once
#include <bits/stdc++.h>
namespace lit {
typedef std::vector<uint8_t> L;            // a Lean `List Bool`, head first
struct AS { int kind;                       // 0 = T w p s r, 1 = T2 N O p s r, 2 = EO W Z p
  L w, O, s; bool p=0, r=0, hasZ=0; };      // w is w / N / W;  O is O / Z's list (hasZ: Z = some O)
struct Sw { L W; bool e; bool has; L rest; };   // the triple (W, e, Option rest) of rswL

static L sx(bool q, const L&ws){ L o(ws.size()); for(size_t i=0;i<ws.size();i++){ q = q != (bool)ws[i]; o[i]=q; } return o; }
static bool par(bool q, const L&ws){ for(uint8_t a:ws) q = q != (bool)a; return q; }
// rswL e W xs.  W is built by consing, so the result is (reverse of the pushed values) ++ W0.
static Sw rswL(bool e, const L&W0, const L&xs){ L acc; size_t i=0; Sw o; o.has=false;
  for(; i<xs.size(); i++){ bool x=xs[i]; if(e && !x){ o.has=true; break; } e = e != x; acc.push_back(e); }
  o.W.assign(acc.rbegin(),acc.rend()); o.W.insert(o.W.end(),W0.begin(),W0.end()); o.e=e;
  if(o.has) o.rest.assign(xs.begin()+i+1,xs.end()); return o; }
static L rev(const L&a){ return L(a.rbegin(),a.rend()); }
static L cat(const L&a,const L&b){ L o(a); o.insert(o.end(),b.begin(),b.end()); return o; }
static L cons(bool x,const L&a){ L o; o.reserve(a.size()+1); o.push_back(x); o.insert(o.end(),a.begin(),a.end()); return o; }

// endS W e r Z p
static bool endS(const L&W,bool e,bool r,bool hasZ,const L&O,bool p,AS&out,std::string&why){
  if(!e && !r && !hasZ){ out=AS{1,L(),W,L(),p,true,false}; return true; }        // T2 [] W p [] true
  if(!e && !r && hasZ){ why="F reaches the blank end inside a crossing (endS false false (some _))"; return false; }
  if(e && r){ out=AS{2,W,O,L(),p,false,hasZ}; return true; }                       // EO W Z p
  if(!hasZ){ out=AS{0,cons(false,W),L(),L(),p,true,false}; return true; }          // T (false :: W) p [] true
  out=AS{1,cons(false,W),O,L(),p,true,false}; return true; }                       // T2 (false :: W) O p [] true
// fromSweep Z p r x
static bool fromSweep(bool hasZ,const L&O,bool p,bool r,const Sw&x,AS&out,std::string&why){
  if(x.has){ if(!hasZ) out=AS{0,x.W,L(),x.rest,p,r,false}; else out=AS{1,x.W,O,x.rest,p,r,false}; return true; }
  return endS(x.W,x.e,r,hasZ,O,p,out,why); }
// coreP w p t r
static bool coreP(const L&w,bool p,const L&t,bool r,AS&out,std::string&why){
  return fromSweep(false,L(),p != par(true,w),r,rswL(false,L{0},cat(rev(sx(true,w)),t)),out,why); }
// coreO N O p t r
static bool coreO(L N,const L&O0,bool p,const L&t,bool r,AS&out,std::string&why){
  size_t z=0; while(z<O0.size() && !O0[z]){ N.push_back(0); z++; }                 // false :: O  =>  coreO (N ++ [false]) O
  if(z==O0.size()){ if(p){ N.push_back(0); return coreP(N,false,t,r,out,why); } return coreP(N,true,t,r,out,why); }
  L O(O0.begin()+z,O0.end());                                                     // true :: O'
  if(par(true,N)){ L O2(O); O2[0]=0; return fromSweep(true,O2,p,r,rswL(false,L(),cat(rev(sx(true,N)),t)),out,why); }
  Sw f=rswL(false,L{0},rev(sx(false,O)));
  if(f.has || f.e){ char b[200]; snprintf(b,200,"even bounce blocked by its far part: rswL over the far part %s (far part %zu letters, %zu letters left unswept)",
      f.has?"stops at an E reading a":"ends in state E", O.size(), f.has?f.rest.size()+1:(size_t)0); why=b; return false; }
  return fromSweep(true,f.W,p != par(false,O),r,rswL(false,L(),cat(rev(sx(true,N)),t)),out,why); }
// astep
static bool astep(const AS&a,AS&out,std::string&why){
  if(a.kind==0) return coreP(a.w,a.p,cons(true,a.s),a.r,out,why);
  if(a.kind==1) return coreO(a.w,a.O,a.p,cons(true,a.s),a.r,out,why);
  if(!a.hasZ) return coreP(a.w,a.p,L(),false,out,why);
  return coreO(a.w,a.O,a.p,L(),false,out,why); }

// The tape of `cfg a` (End.lean): cells left of the head nearest first, cells from the head on; the state is A.
static void lt2(L&o,bool x){ if(x){ o.push_back(0); o.push_back(1); } else { o.push_back(1); o.push_back(1); } }
static void cfg(const AS&a,L&Lt,L&Rt){ Lt.clear(); Rt.clear();
  for(uint8_t x:a.w) lt2(Lt,x);                                   // zl2 w ...
  if(a.kind==1 || (a.kind==2 && a.hasZ)){ Lt.push_back(1); for(uint8_t x:a.O) lt2(Lt,x); }   // cons true (zl2 O ...)
  if(a.p) Lt.push_back(1);                                        // pre p
  if(a.kind==2){ Rt.push_back(1); return; }                       // cons true blank
  lt2(Rt,false); for(uint8_t x:a.s) lt2(Rt,x); if(a.r) Rt.push_back(1); }   // app (lt2 false) (zl2 s (rt r))

// Checkpoint layout of startlist.cpp `save`: 9 eight-byte counters (the first is the list step), 4 ints k p r zk,
// then w, O, s, each as a length and 64-bit words, stored far end first (so reversed here).
static bool loadState(const char*fn,AS&a,long long&listStep){ FILE*f=fopen(fn,"rb"); if(!f) return false; long long c[9]; int h[4];
  if(fread(c,8,9,f)!=9 || fread(h,4,4,f)!=4){ fclose(f); return false; } listStep=c[0];
  auto rd=[&](L&v){ uint64_t n; if(fread(&n,8,1,f)!=1) return false; v.resize(n); std::vector<uint64_t> w((n+63)/64);
    if(!w.empty() && fread(w.data(),8,w.size(),f)!=w.size()) return false; for(uint64_t i=0;i<n;i++) v[n-1-i]=(w[i>>6]>>(i&63))&1; return true; };
  bool ok=rd(a.w)&&rd(a.O)&&rd(a.s); fclose(f); if(!ok) return false;
  a.kind=h[0]; a.p=h[1]; a.r=h[2]; a.hasZ=(a.kind==2 && h[3]);
  if(a.kind==0) a.O.clear(); if(a.kind==2){ a.s.clear(); a.r=0; if(!a.hasZ) a.O.clear(); } return true; }
}
