// octl8: closed tape language search with head-outward automata (Lean TM.CTL direction).
// usage: octl8 MACHINE K ; env ETAIL (exact far-end cells, default 16), SMAX (switches per side, 4), STOT (total, 4), TRACE=n, MAXCFG
// left/right state = exact prefix (<= K cells nearest the head) + region. Region: BLANK, exact tail T(w), or a lattice
// segment D(phi,last,s,e,t,m): events (equal adjacent cells) only in pairs at phases 0,1 (mod 6) (m = event seen at phase 0),
// e=0: no events at all; s = exact number of segment switches left before the tail t.
#include <bits/stdc++.h>
using namespace std;
static bool PAR = !getenv("NOPAR");
int K, ETAIL = 16, SMAX = 4, STOT = 4, GC = 24, TG = 12, FMAX = 1, SD = 16;
struct TMx { int w[8][2], d[8][2], s[8][2]; } M;
void parse(const string& m) { int q = 0; size_t p = 0; while (p < m.size()) { for (int b = 0; b < 2; b++) { string t = m.substr(p + 3 * b, 3); if (t[2] == '-' || t[0] == '-') M.s[q][b] = -1; else { M.w[q][b] = t[0] - '0'; M.d[q][b] = t[1] == 'R' ? 1 : -1; M.s[q][b] = t[2] - 'A'; } } p += 7; q++; } }
static inline int md6(int x) { return ((x % 6) + 6) % 6; }
static inline bool chk(int phi, int m, bool ev) { phi = md6(phi); return phi == 0 ? true : phi == 1 ? (ev == (bool)m) : !ev; }
static inline int mnext(int phi, bool ev) { return md6(phi) == 0 ? (int)ev : 0; }
struct Reg { int type, phi, last, s, e, t, m; string tail; int g = 0; int f = 0; int pr = 0; bool operator<(const Reg& o) const { return tie(type, phi, last, s, e, t, m, tail, g, f, pr) < tie(o.type, o.phi, o.last, o.s, o.e, o.t, o.m, o.tail, o.g, o.f, o.pr); } };
struct St { uint64_t u; int len; int reg; bool operator==(const St& o) const { return u == o.u && len == o.len && reg == o.reg; } };
struct StH { size_t operator()(const St& s) const { return s.u * 1000003ULL ^ (s.len * 7919ULL) ^ (s.reg * 104729ULL); } };
static int bit(const St& s, int i) { return (s.u >> i) & 1; }
vector<int> dirtyStates[2];
struct Side {
  int side; vector<Reg> regs; map<Reg, int> regId;
  vector<St> st; unordered_map<St, int, StH> id; vector<vector<pair<int,int>>> out; vector<vector<int>> rev; vector<char> gen, live;
  int reg(Reg r) { if (r.type == 2) { r.phi = md6(r.phi); if (!r.e) { r.phi = 0; r.m = 0; r.g = GC; r.pr = 0; } if (r.g > GC) r.g = GC; } auto it = regId.find(r); if (it != regId.end()) return it->second; int i = regs.size(); regs.push_back(r); regId[r] = i; return i; }
  int CF = 0, CP = 0;
  int D(int phi, int last, int s, int e, int t, int m, int g = 1 << 20) { Reg r{2, phi, last, s, e, t, m, ""}; r.g = g; r.f = CF; r.pr = CP; return reg(r); }
  int T(const string& w) { if (w.empty()) return 0; return reg(Reg{1, 0, 0, 0, 0, 0, 0, w}); }
  int get(St s) { auto it = id.find(s); if (it != id.end()) return it->second; int i = st.size(); st.push_back(s); id[s] = i; out.push_back({}); rev.push_back({}); gen.push_back(0); live.push_back(s.len == 0 && s.reg == 0); genEdges(i); return i; }
  void setLive(int a) { vector<int> stk{a}; live[a] = 1; while (!stk.empty()) { int b = stk.back(); stk.pop_back(); for (int p : rev[b]) { dirtyStates[side].push_back(p); if (!live[p]) { live[p] = 1; stk.push_back(p); } } } }
  void addEdge(int a, int x, int b) { for (auto& p : out[a]) if (p.first == x && p.second == b) return; out[a].push_back({x, b}); rev[b].push_back(a); if (live[b]) { dirtyStates[side].push_back(a); if (!live[a]) setLive(a); } }
  int R(int r) { return get(St{0, 0, r}); }
  void genEdges(int a) {
    if (gen[a]) return; gen[a] = 1; St s = st[a];
    if (s.len > 0) { addEdge(a, bit(s, 0), get(St{s.u >> 1, s.len - 1, s.reg})); return; }
    Reg g = regs[s.reg];
    if (g.type == 0) return;
    if (g.type == 1) { addEdge(a, g.tail[0] - '0', R(T(g.tail.substr(1)))); return; }

    for (int x = 0; x < 2; x++) { bool ev = (x == g.last); CF = g.f; CP = 0;
      bool closed = !PAR || g.pr == 0;
      if (closed && ev && g.f >= 1 && g.s >= 1 && g.m == 0 && (side == 1 || (g.s == 1 && !getenv("NOFL")))) { CF = g.f - 1; for (int p = 0; p < 6; p++) { CP = 0; addEdge(a, x, R(D(p, x, g.s - 1, 0, g.t, 0))); for (int h = 0; h <= GC; h++) for (CP = 0; CP < 2; CP++) addEdge(a, x, R(D(p, x, g.s - 1, 1, g.t, 0, h))); } CF = g.f; CP = 0; }
      if (!g.e) { CP = 0; if (!ev) addEdge(a, x, R(D(0, x, g.s, 0, g.t, 0))); }
      else if (chk(g.phi, g.m, ev) && (ev ? g.g == 0 : g.g > 0)) { int mn = mnext(g.phi, ev);
        vector<int> gs; if (ev) { if (mn) gs.push_back(0); else for (int h = 0; h <= GC; h++) gs.push_back(h); } else { if (g.g < GC) gs.push_back(g.g - 1); else { gs.push_back(GC); gs.push_back(GC - 1); } }
        CP = PAR ? (g.pr ^ mn) : 0;
        for (int h : gs) addEdge(a, x, R(D(g.phi + 1, x, g.s, 1, g.t, mn, h)));
        CP = 0; if (!mn && closed) addEdge(a, x, R(D(0, x, g.s, 0, g.t, 0))); }
      if (closed && g.s >= 1 && (g.e ? (chk(g.phi, g.m, ev) && mnext(g.phi, ev) == 0 && (ev ? g.g == 0 : g.g > 0)) : !ev)) { CP = 0; addEdge(a, x, R(D(0, x, g.s - 1, 0, g.t, 0)));
        for (int p = 0; p < 6; p++) for (int h = max(TG, 1); h <= GC; h++) for (CP = 0; CP < (PAR ? 2 : 1); CP++) addEdge(a, x, R(D(p, x, g.s - 1, 1, g.t, 0, h))); CP = 0; }
    }
  }
  vector<pair<int,int>> pops(int a) { vector<pair<int,int>> v; for (auto& p : out[a]) if (live[p.second]) v.push_back(p); if (st[a].len == 0 && st[a].reg == 0) v.push_back({0, a}); return v; }
  // candidates R' (last = y) with an edge R' -u-> R (tail edges are added by the caller); second = switches added
  void absorbC(int y, int u, int r, vector<pair<int,int>>& o) {

    o.clear(); bool ev = (y == u); Reg g = regs[r]; CF = g.type == 2 ? g.f : 0; CP = 0;
    if (g.type != 2) {
      if (r == 0 && u == 0) { o.push_back({0, 0}); return; }
      string t = g.type == 1 ? g.tail : string(); if ((int)t.size() < ETAIL) { o.push_back({T(string(1, '0' + u) + t), 0}); return; }
      if (!ev) o.push_back({D(0, y, 0, 0, r, 0), 0});
      for (int p = 0; p < 6; p++) for (int m = 0; m < 2; m++) if ((m == 0 || md6(p) == 1) && chk(p, m, ev)) { CP = PAR ? mnext(p, ev) : 0; o.push_back({D(p, y, 0, 1, r, m, ev ? 0 : GC), 0}); }
      CP = 0; return; }
    int gg = ev ? 0 : min(g.g + 1, GC);
    if (!g.e) { if (!ev) o.push_back({D(0, y, g.s, 0, g.t, 0), 0});
      for (int p = 0; p < 6; p++) for (int m = 0; m < 2; m++) if ((m == 0 || md6(p) == 1) && chk(p, m, ev) && mnext(p, ev) == 0) o.push_back({D(p, y, g.s, 1, g.t, m, gg), 0}); }
    else { int p = g.phi - 1; for (int m = 0; m < 2; m++) if ((m == 0 || md6(p) == 1) && chk(p, m, ev) && mnext(p, ev) == g.m) { CP = PAR ? (g.pr ^ mnext(p, ev)) : 0; o.push_back({D(p, y, g.s, 1, g.t, m, gg), 0}); } CP = 0; }
    if (g.s + 1 <= SMAX && !(ev && g.e && g.phi == 0 && g.g == 0) && (!g.e || g.g >= TG)) { if (!ev) o.push_back({D(0, y, g.s + 1, 0, g.t, 0), 1});
      for (int p = 0; p < 6; p++) for (int m = 0; m < 2; m++) if ((m == 0 || md6(p) == 1) && chk(p, m, ev) && mnext(p, ev) == 0) o.push_back({D(p, y, g.s + 1, 1, g.t, m, gg), 1}); }
    if (ev && g.s + 1 <= SMAX && g.f + 1 <= FMAX && (side == 1 || (g.s == 0 && !getenv("NOFL")))) { CF = g.f + 1; o.push_back({D(0, y, g.s + 1, 0, g.t, 0), 2}); for (int p = 0; p < 6; p++) o.push_back({D(p, y, g.s + 1, 1, g.t, 0, 0), 2}); CF = g.f; }
  }
  bool isTailSide(int r) { return regs[r].type != 2; }
  int score(const St& l, int i, int r, int depth) {
    map<int,int> fr; fr[r] = 0; vector<pair<int,int>> c;
    for (int k = 0; k < depth && i >= 1; k++, i--) { map<int,int> nf; for (auto [r1, c1] : fr) { absorbC(bit(l, i - 1), bit(l, i), r1, c); for (auto [r2, kk] : c) { int v = c1 + kk; auto it = nf.find(r2); if (it == nf.end() || it->second > v) nf[r2] = v; } }
      if (nf.empty()) return 100; fr.swap(nf); }
    int best = 1 << 30; for (auto [r1, c1] : fr) best = min(best, c1); return best; }
  int push(int a, int w) {
    St l = st[a];
    if (l.len < K) return get(St{(l.u << 1) | (uint64_t)w, l.len + 1, l.reg});
    int L = l.len; vector<pair<int,int>> c; absorbC(bit(l, L - 2), bit(l, L - 1), l.reg, c); if (c.empty()) { static int nn = 0; if (nn++ < 3) fprintf(stderr, "absorb fail side %d %s\n", side, show(a).c_str()); return -1; }
    int best = -1, bc = 1 << 30; for (auto [r, k] : c) { int v = k * 4 + score(l, L - 2, r, SD) * 4 + (regs[r].type == 2 && regs[r].e ? 1 : 0); if (v < bc) { bc = v; best = r; } }
    int ra = R(best), rb = R(l.reg); addEdge(ra, bit(l, L - 1), rb);
    St mid{l.u & ((1ULL << (L - 1)) - 1), L - 1, best};
    int b = get(St{(mid.u << 1) | (uint64_t)w, L, best}); addEdge(b, w, a); return b;
  }
  string show(int a) { St s = st[a]; string o; for (int i = 0; i < s.len; i++) o += char('0' + bit(s, i)); o += "|"; Reg g = regs[s.reg];
    if (g.type == 0) o += "B"; else if (g.type == 1) o += "T[" + g.tail + "]"; else o += "D(" + to_string(g.phi) + ",l" + to_string(g.last) + ",s" + to_string(g.s) + ",e" + to_string(g.e) + ",m" + to_string(g.m) + ",g" + to_string(g.g) + ",f" + to_string(g.f) + ",t" + to_string(g.t) + ",p" + to_string(g.pr) + ")"; return o; }
  int sOf(int a) { Reg g = regs[st[a].reg]; return g.type == 2 ? g.s : 0; }
  int fOf(int a) { Reg g = regs[st[a].reg]; return g.type == 2 ? g.f : 0; }
};
Side SL, SR;
struct Cfg { int q, l, r; };
unordered_map<uint64_t, int> cid; vector<Cfg> cfgs; vector<long long> par; vector<vector<int>> byS[2];
deque<int> work; vector<char> inq; long long nhalt = 0; int firstHalt = -1; bool overflow = false;
void addCfg(int q, int l, int r, int from) {
  if (l < 0 || r < 0 || SL.sOf(l) + SR.sOf(r) > STOT || SL.fOf(l) + SR.fOf(r) > FMAX) { if (!overflow && l >= 0 && r >= 0) fprintf(stderr, "STOT: %s | %s\n", SL.show(l).c_str(), SR.show(r).c_str()); if (!overflow && (l < 0 || r < 0)) fprintf(stderr, "push failed\n"); overflow = true; if (firstHalt < 0) firstHalt = from; return; }
  uint64_t k = ((uint64_t)q << 56) | ((uint64_t)l << 28) | (uint64_t)r; if (cid.count(k)) return; int i = cfgs.size(); cid[k] = i; cfgs.push_back({q, l, r}); par.push_back(from); inq.push_back(1); work.push_back(i);
  if ((int)byS[0].size() <= l) byS[0].resize(l + 1); if ((int)byS[1].size() <= r) byS[1].resize(r + 1); byS[0][l].push_back(i); byS[1][r].push_back(i);
}
void process(int ci) {
  Cfg c = cfgs[ci];
  for (auto [x, r2] : SR.pops(c.r)) {
    int q2 = M.s[c.q][x]; if (q2 < 0) { nhalt++; if (firstHalt < 0) firstHalt = ci; continue; }
    int w = M.w[c.q][x];
    if (M.d[c.q][x] > 0) addCfg(q2, SL.push(c.l, w), r2, ci);
    else for (auto [y, l2] : SL.pops(c.l)) { int p1 = SR.push(r2, w); if (p1 < 0) { addCfg(q2, -1, -1, ci); continue; } addCfg(q2, l2, SR.push(p1, y), ci); }
  }
}
int main(int argc, char** argv) {
  parse(argv[1]); K = atoi(argv[2]);
  if (getenv("ETAIL")) ETAIL = atoi(getenv("ETAIL")); if (getenv("SMAX")) SMAX = atoi(getenv("SMAX")); if (getenv("STOT")) STOT = atoi(getenv("STOT")); if (getenv("GC")) GC = atoi(getenv("GC")); if (getenv("TG")) TG = atoi(getenv("TG")); if (getenv("FMAX")) FMAX = atoi(getenv("FMAX")); if (getenv("SD")) SD = atoi(getenv("SD"));
  long long MAXC = getenv("MAXCFG") ? atoll(getenv("MAXCFG")) : 30000000;
  SL.side = 0; SR.side = 1; SL.reg(Reg{0,0,0,0,0,0,0,""}); SR.reg(Reg{0,0,0,0,0,0,0,""});
  addCfg(0, SL.get(St{0, 0, 0}), SR.get(St{0, 0, 0}), -1);
  long long it = 0;
  while (!work.empty()) { int ci = work.front(); work.pop_front(); inq[ci] = 0; process(ci); it++;
    if ((long long)cfgs.size() > MAXC) { printf("TOOBIG\n"); return 0; }
    if (it % 2000000 == 0) fprintf(stderr, "it %lld cfgs %zu L %zu R %zu halts %lld\n", it, cfgs.size(), SL.st.size(), SR.st.size(), nhalt);
    for (int sd = 0; sd < 2; sd++) { auto v = move(dirtyStates[sd]); dirtyStates[sd].clear(); for (int a : v) if (a < (int)byS[sd].size()) for (int cj : byS[sd][a]) if (!inq[cj]) { inq[cj] = 1; work.push_back(cj); } }
    if ((nhalt || overflow) && !getenv("ALL")) break;
  }
  printf("%s cfgs %zu L %zu R %zu regsL %zu regsR %zu halts %lld overflow %d\n", nhalt || overflow ? "FAIL" : "CLOSED", cfgs.size(), SL.st.size(), SR.st.size(), SL.regs.size(), SR.regs.size(), nhalt, (int)overflow);
  if (firstHalt >= 0 && getenv("TRACE")) { vector<int> ch; for (long long k = firstHalt; k >= 0; k = par[k]) ch.push_back(k); reverse(ch.begin(), ch.end()); int n = 0, N = atoi(getenv("TRACE"));
    for (int k : ch) { if (n++ < (int)ch.size() - N) continue; Cfg c = cfgs[k]; printf("%c  L=%s  R=%s\n", 'A' + c.q, SL.show(c.l).c_str(), SR.show(c.r).c_str()); } }
}
