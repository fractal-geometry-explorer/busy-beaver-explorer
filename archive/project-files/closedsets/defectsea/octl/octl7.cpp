// octl2: head-outward NFA closed tape language search (see NOTES). usage: octl2 MACHINE K SMAX [AMASK] ; env ETAIL, TRACE, ALL
#include <bits/stdc++.h>
using namespace std;
int K, SMAXS[2], AMASK = 3, ETAIL = 16, NORM0 = 0, ZCS[2], G = 12;
struct TMx { int w[8][2], d[8][2], s[8][2]; int n; } M;
void parse(const string& m) { int q = 0; size_t p = 0; while (p < m.size()) { for (int b = 0; b < 2; b++) { string t = m.substr(p + 3 * b, 3); if (t[2] == '-' || t[0] == '-') M.s[q][b] = -1; else { M.w[q][b] = t[0] - '0'; M.d[q][b] = t[1] == 'R' ? 1 : -1; M.s[q][b] = t[2] - 'A'; } } p += 7; q++; } M.n = q; }
bool inA(int phi) { return (AMASK >> (((phi % 6) + 6) % 6)) & 1; }
struct Reg { int type, phi, last, s, e, t; string tail; int d = -1; int g = 0; bool operator<(const Reg& o) const { return tie(type, phi, last, s, e, t, tail, d, g) < tie(o.type, o.phi, o.last, o.s, o.e, o.t, o.tail, o.d, o.g); } };
struct St { uint64_t u; int len; int reg; bool operator==(const St& o) const { return u == o.u && len == o.len && reg == o.reg; } };
struct StH { size_t operator()(const St& s) const { return s.u * 1000003ULL ^ (s.len * 7919ULL) ^ (s.reg * 104729ULL); } };
static int bit(const St& s, int i) { return (s.u >> i) & 1; }
vector<int> dirtyStates[2];
struct Side {
  int SMAX, ZC, G;
  int side; vector<Reg> regs; map<Reg, int> regId; map<int,int> phi0;
  int Z(int d, int last, int t, int phi = 1000) { Reg r{2, 0, last, 0, 0, t, ""}; r.d = d; if (d <= ZC) { r.e = 1; r.phi = phi == 1000 ? phi0.at(t) - d : phi; } return reg(r); }
  vector<St> st; unordered_map<St, int, StH> id; vector<vector<pair<int,int>>> out; vector<vector<int>> rev; vector<char> gen, live;
  int reg(Reg r) { if (r.type == 2) { r.phi = ((r.phi % 6) + 6) % 6; if (!r.e && (r.s > 0 || NORM0 || r.d > ZC)) r.phi = 0; } auto it = regId.find(r); if (it != regId.end()) return it->second; int i = regs.size(); regs.push_back(r); regId[r] = i; return i; }
  int D(int phi, int last, int s, int e, int t, int g = -1) { Reg r{2, phi, last, s, e, t, ""}; r.g = e ? (g < 0 ? G : g) : G; return reg(r); }
  int T(const string& w) { if (w.empty()) return 0; return reg(Reg{1, 0, 0, 0, 0, 0, w}); }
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
    if (g.d >= 0) { for (int x = 0; x < 2; x++) { bool ev = (x == g.last);
        if (g.d > ZC) { if (!ev) { addEdge(a, x, R(Z(ZC + 1, x, g.t))); addEdge(a, x, R(Z(ZC, x, g.t))); } }
        else if (!ev || inA(g.phi)) { if (g.d > 0) addEdge(a, x, R(Z(g.d - 1, x, g.t, g.phi + 1))); else addEdge(a, x, R(g.t)); } }
      return; }
    for (int x = 0; x < 2; x++) { bool ev = (x == g.last);
      if (ev) { if (g.e && inA(g.phi) && g.g == 0) { for (int h = 0; h <= G; h++) addEdge(a, x, R(D(g.phi + 1, x, g.s, 1, g.t, h))); addEdge(a, x, R(D(g.phi + 1, x, g.s, 0, g.t))); } }
      else if (g.g > 0) { if (!g.e) addEdge(a, x, R(D(g.phi + 1, x, g.s, 0, g.t)));
        else { if (g.g < G) addEdge(a, x, R(D(g.phi + 1, x, g.s, 1, g.t, g.g - 1))); else { addEdge(a, x, R(D(g.phi + 1, x, g.s, 1, g.t, G))); addEdge(a, x, R(D(g.phi + 1, x, g.s, 1, g.t, G - 1))); addEdge(a, x, R(D(g.phi + 1, x, g.s, 0, g.t))); } } }
      if (g.s >= 1) for (int p = 0; p < 6; p++) { addEdge(a, x, R(D(p, x, g.s - 1, 1, g.t, G))); addEdge(a, x, R(D(p, x, g.s - 1, 0, g.t))); }
      if (ETAIL == 0 && g.s == 0 && x == 1 && (!ev || (g.e && inA(g.phi) && g.g == 0))) addEdge(a, x, R(0));
    }
  }
  vector<pair<int,int>> pops(int a) { vector<pair<int,int>> v; for (auto& p : out[a]) if (live[p.second]) v.push_back(p); if (st[a].len == 0 && st[a].reg == 0) v.push_back({0, a}); return v; }
  // candidates R' (region ids) with an edge R' -u-> R, R'.last = y; second = cost (switches)
  void absorbC(int y, int u, int r, vector<pair<int,int>>& o) {
    o.clear(); bool ev = (y == u); Reg g = regs[r];
    if (g.type != 2) {
      if (r == 0 && u == 0) { o.push_back({0, 0}); return; }
      if (ETAIL > 0) { string t = g.type == 1 ? g.tail : string(); if ((int)t.size() < ETAIL) { o.push_back({T(string(1, '0' + u) + t), 0}); return; }
        if (ZC > 0) { if (phi0.count(r)) { if (!ev || inA(phi0[r])) o.push_back({Z(0, y, r), 0}); else if (SMAX >= 1) o.push_back({D(0, y, 1, 0, r), 1}); return; }
          for (int p = 0; p < 6; p++) if (!ev || inA(p)) o.push_back({Z(0, y, r, p), 0}); return; }
        for (int p = 0; p < 6; p++) { if (!ev) o.push_back({D(p, y, 0, 0, r), 0}); else if (inA(p)) o.push_back({D(p, y, 0, 1, r, 0), 0}); } return; }
      for (int p = 0; p < 6; p++) { if (!ev) o.push_back({D(p, y, 0, 0, -1), 0}); else if (inA(p)) o.push_back({D(p, y, 0, 1, -1), 0}); } return;
    }
    if (g.d >= 0) { if (g.d > ZC) { if (!ev) o.push_back({r, 0}); }
      else if (g.d == ZC) { if (!ev) o.push_back({Z(ZC + 1, y, g.t), 0}); }
      else if (!ev || inA(g.phi - 1)) o.push_back({Z(g.d + 1, y, g.t, g.phi - 1), 0});
      if (o.empty() && SMAX >= 1) o.push_back({D(0, y, 1, 0, g.t), 1}); return; }
    if (!g.e && (g.s > 0 || NORM0)) { if (!ev) o.push_back({D(0, y, g.s, 0, g.t), 0}); else for (int p = 0; p < 6; p++) if (inA(p)) o.push_back({D(p, y, g.s, 1, g.t, 0), 0}); }
    else { if (!ev) o.push_back({D(g.phi - 1, y, g.s, g.e, g.t, min(g.g + 1, G)), 0}); else if (inA(g.phi - 1) && (g.e || true)) o.push_back({D(g.phi - 1, y, g.s, 1, g.t, 0), 0}); }
    if (o.empty() && g.s + 1 <= SMAX && g.g == G) { if (!ev) o.push_back({D(0, y, g.s + 1, 0, g.t), 1}); else for (int p = 0; p < 6; p++) if (inA(p)) o.push_back({D(p, y, g.s + 1, 1, g.t, 0), 1}); }
  }
  int score(const St& l, int i, int r, int depth) {
    if (i < 1 || depth == 0) return 0; vector<pair<int,int>> c; absorbC(bit(l, i - 1), bit(l, i), r, c); if (c.empty()) return 100;
    int best = 1 << 30; for (auto [r2, k] : c) { best = min(best, k + score(l, i - 1, r2, depth - 1)); if (best == 0) break; } return best; }
  int push(int a, int w) {
    St l = st[a];
    if (l.len < K) return get(St{(l.u << 1) | (uint64_t)w, l.len + 1, l.reg});
    int L = l.len; vector<pair<int,int>> c; absorbC(bit(l, L - 2), bit(l, L - 1), l.reg, c); if (c.empty()) { static int nn = 0; if (nn++ < 3) fprintf(stderr, "overflow side %d state %s y %d u %d regtype %d tl %zu ZC %d\n", side, show(a).c_str(), bit(l,L-2), bit(l,L-1), regs[l.reg].type, regs[l.reg].tail.size(), ZC); return -1; }
    int best = -1, bc = 1 << 30; for (auto [r, k] : c) { int v = k + score(l, L - 2, r, 14); if (v < bc) { bc = v; best = r; } }
    { Reg g = regs[best]; if (g.type == 2 && g.d == 0 && !phi0.count(g.t)) phi0[g.t] = g.phi; }
    int ra = R(best), rb = R(l.reg); addEdge(ra, bit(l, L - 1), rb);
    St mid{l.u & ((1ULL << (L - 1)) - 1), L - 1, best};
    int b = get(St{(mid.u << 1) | (uint64_t)w, L, best}); addEdge(b, w, a); return b;
  }
  string show(int a) { St s = st[a]; string o; for (int i = 0; i < s.len; i++) o += char('0' + bit(s, i)); o += "|"; Reg g = regs[s.reg];
    if (g.type == 0) o += "B"; else if (g.type == 1) o += "T[" + g.tail + "]"; else o += (g.d >= 0 ? "Z" + to_string(g.d) : string()) + "D(" + to_string(g.phi) + "," + to_string(g.last) + "," + to_string(g.s) + "," + to_string(g.e) + ",g" + to_string(g.g) + ",t" + to_string(g.t) + ")"; return o; }
};
Side SL, SR;
struct Cfg { int q, l, r; };
unordered_map<uint64_t, int> cid; vector<Cfg> cfgs; vector<long long> par; vector<vector<int>> byS[2];
deque<int> work; vector<char> inq; long long nhalt = 0; int firstHalt = -1; bool overflow = false;
int STOT = 1000;
int sOf(Side& S, int a) { Reg g = S.regs[S.st[a].reg]; return g.type == 2 ? g.s : 0; }
void addCfg(int q, int l, int r, int from) {
  if (l < 0 || r < 0) { overflow = true; if (firstHalt < 0) firstHalt = from; return; }
  if (sOf(SL, l) + sOf(SR, r) > STOT) { static int nn = 0; if (nn++ < 2) fprintf(stderr, "STOT exceeded: %s | %s\n", SL.show(l).c_str(), SR.show(r).c_str()); overflow = true; if (firstHalt < 0) firstHalt = from; return; }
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
  parse(argv[1]); K = atoi(argv[2]); SMAXS[0] = atoi(argv[3]); SMAXS[1] = argc > 5 ? atoi(argv[5]) : SMAXS[0]; if (argc > 4) AMASK = strtol(argv[4], 0, 2); if (getenv("ETAIL")) ETAIL = atoi(getenv("ETAIL")); NORM0 = getenv("NORM0") != 0; STOT = getenv("STOT") ? atoi(getenv("STOT")) : 1000; int GL = getenv("G") ? atoi(getenv("G")) : 12; int GR = getenv("GR") ? atoi(getenv("GR")) : GL; ZCS[0] = getenv("ZCL") ? atoi(getenv("ZCL")) : 0; ZCS[1] = getenv("ZCR") ? atoi(getenv("ZCR")) : 0;
  long long MAXC = getenv("MAXCFG") ? atoll(getenv("MAXCFG")) : 30000000;
  SL.side = 0; SR.side = 1; SL.SMAX = SMAXS[0]; SR.SMAX = SMAXS[1]; SL.ZC = ZCS[0]; SR.ZC = ZCS[1]; SL.G = GL; SR.G = GR; SL.reg(Reg{0,0,0,0,0,0,""}); SR.reg(Reg{0,0,0,0,0,0,""});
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
    for (int k : ch) { if (n++ < (int)ch.size() - N) continue; Cfg c = cfgs[k]; string ls = SL.show(c.l); printf("%c  L=%s  R=%s\n", 'A' + c.q, ls.c_str(), SR.show(c.r).c_str()); } }
}
