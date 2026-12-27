// Trips of 1RB1RA_1LC0RE_1LE0LD_0LB1LB_1RA0LF_1LD---, very many at a time, exact.
//
//   g++ -O2 -std=c++17 -o trips trips.cpp -lgmpxx -lgmp
//   python3 ../py/trip.py edges edges.txt; python3 ../py/trip.py start A state.txt
//   ./trips edges.txt state.txt log.txt SECONDS [STOP_AT_TRIP]
//
// One trip (py/trip.py) is a finite transducer on the tape. The tape is held as runs w^n.
//  - trip_once: one trip on the run-length tape.
//  - engine: between long runs ("domains") stand short walls. A trip acts on a wall by a
//    finite automaton whose input is how the trip crosses the domain to its right (one of
//    two ways) and whose output is how it crosses the domain to its left. Words of
//    crossings are hash-consed, so 2^j trips are composed in one step; a jump is taken
//    only if no domain can get short inside it.
// The state file is updated in place (step count unused, trips, runs). Output: STUCK if a
// trip leaves the known transducer (a halt, or an edge never collected; look at that tape
// with py/trip.py), FOREVER if a jump could be repeated without end (a proof of no halt).
#include <bits/stdc++.h>
#include <gmpxx.h>
using namespace std;
typedef mpz_class Z;
typedef unsigned char u8;
int NS, FIN;
vector<int> LEN;
vector<pair<int, char>> Pred[300][2];  // [q][b] -> (p,w)
vector<int> Suc[300][2];
map<int, pair<string, int>> PRE;
typedef bitset<300> BS;
struct H {
  size_t operator()(const BS& b) const { return hash<BS>()(b); }
};
vector<BS> sets;
unordered_map<BS, int, H> sid;
vector<array<int, 2>> nxt;
int mk(const BS& b) {
  auto it = sid.find(b);
  if (it != sid.end()) return it->second;
  int i = sets.size();
  sid[b] = i;
  sets.push_back(b);
  nxt.push_back({-2, -2});
  return i;
}
inline int step(int S, int b) {
  int r = nxt[S][b];
  if (r != -2) return r;
  BS o;
  for (int p = 0; p < NS; p++)
    if (sets[S][p])
      for (int q : Suc[p][b]) o[q] = 1;
  int k = o.none() ? -1 : mk(o);
  nxt[S][b] = k;
  return k;
}
struct It {
  string w;
  Z n;
};
struct Stuck {
  int k;
};
// Runs the word w from the state set S; turn = cells read when the trip can turn back.
int fword(int S, const string& w, int& turn) {
  turn = -1;
  for (size_t j = 0; j < w.size(); j++) {
    S = step(S, w[j] - '0');
    if (S < 0) return -1;
    if (sets[S][FIN]) {
      turn = j + 1;
      return S;
    }
  }
  return S;
}
// Reads w backwards from state q: the one consistent path, its output and step count.
int bword(int S, const char* w, int L, int q, string& out, long& cost) {
  static vector<int> st;
  st.resize(L + 1);
  st[0] = S;
  for (int j = 0; j < L; j++) st[j + 1] = step(st[j], w[j] - '0');
  out.assign(L, '0');
  cost = 0;
  for (int j = L - 1; j >= 0; j--) {
    int c = 0, pp = -1;
    char ww = 0;
    for (auto& x : Pred[q][w[j] - '0'])
      if (sets[st[j]][x.first]) {
        c++;
        pp = x.first;
        ww = x.second;
      }
    if (c != 1) {
      fprintf(stderr, "ambig %d\n", c);
      exit(1);
    }
    cost += LEN[q];
    q = pp;
    out[j] = ww;
  }
  return q;
}
struct Seq {
  bool cyc;
  int S;
  long h, p;
  Z c;
};
struct RR {
  vector<It> t;
  Z cost;
  int k;
  vector<long> per;
};
RR trip_once(const vector<It>& tape) {
  vector<It> it = tape;
  it.push_back({"0", 64});
  int S;
  {
    BS b;
    for (auto& x : PRE) b[x.first] = 1;
    S = mk(b);
  }
  vector<vector<Seq>> tr;
  int dk = -1, dj = 0, dS = 0;
  Z di;
  for (size_t k = 0; k < it.size() && dk < 0; k++) {
    auto& w = it[k].w;
    const Z& n = it[k].n;
    Z i = 0;
    vector<pair<int, Z>> hist;
    vector<Seq> sq;
    while (i < n) {
      int j;
      int S2 = fword(S, w, j);
      if (S2 < 0) throw Stuck{(int)k};
      if (j >= 0) {
        dk = k;
        di = i;
        dj = j;
        dS = S;
        break;
      }
      int f = -1;
      for (size_t a = 0; a < hist.size(); a++)
        if (hist[a].first == S) f = a;
      if (f >= 0 && n - i > 1) {
        long p = hist.size() - f;
        Z c = (n - i) / p;
        if (c >= 1) {
          sq.push_back({true, 0, f, p, c});
          i += c * p;
          hist.clear();
          if (i >= n) break;
          S2 = fword(S, w, j);
        }
      } else
        hist.push_back({S, i});
      sq.push_back({false, S, 0, 0, 0});
      i += 1;
      S = S2;
    }
    tr.push_back(sq);
  }
  if (dk < 0) throw Stuck{-1};
  RR r;
  r.k = dk;
  vector<It> out;
  string o;
  long c;
  Z cost = 0;
  int q = bword(dS, it[dk].w.data(), dj, FIN, o, c);
  cost += c;
  out.push_back({o, 1});
  vector<long> per;
  for (int kk = dk; kk >= 0; kk--) {
    auto& w = it[kk].w;
    auto& sq = tr[kk];
    long P = 1;
    for (int x = sq.size() - 1; x >= 0; x--) {
      auto& t = sq[x];
      if (!t.cyc) {
        q = bword(t.S, w.data(), w.size(), q, o, c);
        cost += c;
        out.push_back({o, 1});
      } else {
        long p = t.p;
        vector<pair<int, Z>> seen;
        vector<pair<string, long>> rec;
        Z rr = 0;
        while (rr < t.c) {
          int f = -1;
          for (size_t a = 0; a < seen.size(); a++)
            if (seen[a].first == q) f = a;
          if (f >= 0) {
            long pp = seen.size() - f;
            Z m = (t.c - rr) / pp;
            if (m >= 1) {
              string W;
              long cc = 0;
              size_t base = rec.size() - pp;
              for (long z = pp - 1; z >= 0; z--) {
                W += rec[base + z].first;
                cc += rec[base + z].second;
              }
              out.push_back({W, m});
              cost += m * cc;
              rr += m * pp;
              P = max(P, pp * p);
              seen.clear();
              continue;
            }
          } else
            seen.push_back({q, rr});
          string oo;
          long cs = 0;
          for (int y = x - 1; y >= x - p; y--) {
            q = bword(sq[y].S, w.data(), w.size(), q, o, c);
            oo = o + oo;
            cs += c;
          }
          rec.push_back({oo, cs});
          out.push_back({oo, 1});
          cost += cs;
          rr += 1;
        }
      }
    }
    per.push_back(P);
  }
  auto pr = PRE.at(q);
  out.push_back({pr.first, 1});
  cost += pr.second;
  reverse(out.begin(), out.end());
  reverse(per.begin(), per.end());
  auto& w = it[dk].w;
  if (dj < (int)w.size()) out.push_back({w.substr(dj), 1});
  if (it[dk].n - di - 1 > 0) out.push_back({w, it[dk].n - di - 1});
  for (size_t k = dk + 1; k < it.size(); k++) out.push_back(it[k]);
  r.t = out;
  r.cost = cost;
  r.per = per;
  return r;
}
void prim(string& w, Z& n) {
  size_t L = w.size();
  for (size_t p : {1, 2, 3, 4, 6, 8, 12, 16}) {
    if (p >= L) break;
    if (L % p) continue;
    bool ok = true;
    for (size_t i = p; i < L && ok; i++) ok = w[i] == w[i - p];
    if (ok) {
      n *= (L / p);
      w.resize(p);
      return;
    }
  }
}
const int MINLEN = 32;
inline void rotr(string& w) {
  char c = w.back();
  w.pop_back();
  w.insert(w.begin(), c);
}
string rep(const string& w, long n) {
  string s;
  s.reserve(w.size() * n);
  while (n--) s += w;
  return s;
}
// Canonical run-length form: runs of at least MINLEN cells, extended to the left.
vector<It> norm(vector<It> t) {
  vector<It> r;
  for (auto& x : t) {
    if (x.n == 0 || x.w.empty()) continue;
    prim(x.w, x.n);
    if (x.n < 4 || x.n * x.w.size() < 64) {
      string s = rep(x.w, x.n.get_si());
      if (!r.empty() && r.back().n == 1)
        r.back().w += s;
      else
        r.push_back({s, 1});
    } else
      r.push_back(x);
  }
  vector<It> r2;
  for (auto& x : r) {
    if (x.n == 1) {
      const string& w = x.w;
      size_t i = 0, L = w.size();
      string lit;
      while (i < L) {
        int bp = 0;
        size_t bn = 0;
        for (int p : {1, 2, 3, 4, 8}) {
          if (i + MINLEN > L) break;
          bool ok = true;
          for (size_t a = i + p; a < i + MINLEN && ok; a++) ok = w[a] == w[a - p];
          if (ok) {
            size_t j = i + MINLEN;
            while (j < L && w[j] == w[j - p]) j++;
            bp = p;
            bn = (j - i) / p;
            break;
          }
        }
        if (bp) {
          if (!lit.empty()) {
            r2.push_back({lit, 1});
            lit.clear();
          }
          r2.push_back({w.substr(i, bp), (unsigned long)bn});
          i += bp * bn;
        } else
          lit += w[i++];
      }
      if (!lit.empty()) r2.push_back({lit, 1});
    } else
      r2.push_back(x);
  }
  r = r2;
  bool ch = true;
  while (ch) {
    ch = false;
    vector<It> out;
    for (size_t i = 0; i < r.size(); i++) {
      string w = r[i].w;
      Z n = r[i].n;
      if (n == 1) {
        if (!out.empty() && out.back().n == 1)
          out.back().w += w;
        else if (!out.empty()) {
          const string W = out.back().w;
          size_t k = 0;
          while (w.compare(k, W.size(), W) == 0 && k + W.size() <= w.size()) {
            k += W.size();
            out.back().n += 1;
            ch = true;
          }
          w = w.substr(k);
          if (!w.empty()) out.push_back({w, 1});
        } else
          out.push_back({w, 1});
      } else if (!out.empty() && out.back().n == 1) {
        string& l = out.back().w;
        long c = 0, L = w.size();
        while (!l.empty() && l.back() == w.back()) {
          rotr(w);
          l.pop_back();
          c++;
        }
        if (c) {
          Z tot = n * L + c;
          n = tot / L;
          Z m = tot % L;
          string tail = w.substr(0, m.get_si());
          if (l.empty()) out.pop_back();
          ch = true;
          out.push_back({w, n});
          if (!tail.empty()) out.push_back({tail, 1});
        } else
          out.push_back({w, n});
      } else if (!out.empty()) {
        string W = out.back().w;
        long L = w.size(), X = W.size() * L * 3;
        if (W == w) {
          out.back().n += n;
          ch = true;
        } else {
          long c = 0;
          while (c < X && W[(X - 1 - c) % W.size()] == w.back()) {
            rotr(w);
            c++;
          }
          if (c == X) {
            if ((long)W.size() != L) {
              fprintf(stderr, "conj\n");
              exit(1);
            }
            out.back().n += n;
            ch = true;
          } else if (c) {
            ch = true;
            long u = (c + W.size() - 1) / W.size();
            if (out.back().n < u) {
              fprintf(stderr, "short\n");
              exit(1);
            }
            out.back().n -= u;
            string lit = rep(W, u);
            lit.resize(lit.size() - c);
            if (out.back().n == 0) out.pop_back();
            if (!lit.empty()) out.push_back({lit, 1});
            Z tot = n * L + c;
            Z m = tot % L;
            out.push_back({w, tot / L});
            if (m != 0) out.push_back({w.substr(0, m.get_si()), 1});
          } else
            out.push_back({w, n});
        }
      } else
        out.push_back({w, n});
    }
    r = out;
  }
  vector<It> o;
  for (auto& x : r) {
    if (x.n > 1 && x.n * x.w.size() < MINLEN) {
      x.w = rep(x.w, x.n.get_si());
      x.n = 1;
    }
    if (!o.empty() && o.back().n == 1 && x.n == 1)
      o.back().w += x.w;
    else
      o.push_back(x);
  }
  while (!o.empty() && o.back().w.find('1') == string::npos) o.pop_back();
  if (!o.empty() && o.back().n == 1) {
    auto& w = o.back().w;
    w.resize(w.find_last_of('1') + 1);
  }
  return o;
}
string nm(const Z& n) {
  string s = n.get_str();
  return s.size() <= 12 ? s : s.substr(0, 4) + "e" + to_string(s.size() - 4);
}
string show(const vector<It>& t) {
  string s;
  for (auto& x : t) {
    if (x.n == 1)
      s += x.w;
    else
      s += " (" + x.w + ")^" + nm(x.n) + " ";
  }
  return s;
}
void save(const char* f, const Z& k, const Z& R, const vector<It>& t) {
  string g = string(f) + ".tmp";
  {
    ofstream o(g);
    o << k << " " << R << " " << t.size() << "\n";
    for (auto& x : t) o << x.w << " " << x.n << "\n";
  }
  rename(g.c_str(), f);
}

// ---- wall engine ----
const int PADC = 32;  // pad cells on each side of a wall
const long ORB = 1 << 15, MINC = 72, ENTER = 120;
struct Sig {
  int q[2];
};  // the two crossing states of a domain word (at a cut)
map<string, Sig> SG;
bool sigs(const string& u, Sig& s) {
  auto it = SG.find(u);
  if (it != SG.end()) {
    s = it->second;
    return s.q[0] >= 0;
  }
  // states q with a path q -> q reading u
  vector<int> v;
  for (int q = 0; q < NS; q++) {
    BS c;
    c[q] = 1;
    for (char b : u) {
      BS o;
      for (int p = 0; p < NS; p++)
        if (c[p])
          for (int r : Suc[p][b - '0']) o[r] = 1;
      c = o;
    }
    if (c[q] && q != FIN) v.push_back(q);
  }
  s.q[0] = s.q[1] = -1;
  if (u == "1") {
    if (v.size() == 1)
      s.q[0] = v[0];
    else
      v.clear();
  } else if (v.size() == 2) {
    s.q[0] = v[0];
    s.q[1] = v[1];
    string o;
    long c;
    BS b;
    b[v[0]] = 1;
    bword(mk(b), u.data(), 8, v[0], o, c);
    if (o != u.substr(3) + u.substr(0, 3)) swap(s.q[0], s.q[1]);
    b.reset();
    b[s.q[0]] = 1;
    bword(mk(b), u.data(), 8, s.q[0], o, c);
    if (o != u.substr(3) + u.substr(0, 3)) {
      fprintf(stderr, "sig\n");
      exit(1);
    }
  }
  SG[u] = s;
  return s.q[0] >= 0;
}
struct Key {
  int kind;
  string u, mid, v;
  bool operator<(const Key& o) const { return tie(kind, u, mid, v) < tie(o.kind, o.u, o.mid, o.v); }
};  // kind 0 left end,1 middle,2 right end
struct Tr {
  int st;
  int qin, nk;
  int dx, dy;
};  // st: -2 unknown, -1 impossible, 1 ok
struct KI {
  Key k;
  int turn;
  Tr r[2];
};  // turn: -1 not computed, 0 passes, 1 turns (r[0]), 2 bad
deque<KI> KS;
map<Key, int> KM;
int kid(const Key& k) {
  auto it = KM.find(k);
  if (it != KM.end()) return it->second;
  KI x;
  x.k = k;
  x.turn = -1;
  x.r[0].st = x.r[1].st = -2;
  KS.push_back(x);
  return KM[k] = KS.size() - 1;
}
bool runpath(const string& s, int S, int end, int target, string& out,
             int& q0) {  // S initial set id; path to state target at position end
  long c;
  string o;
  q0 = bword(S, s.data(), end, target, o, c);
  out = o;
  return true;
}
bool reach(const string& s, int S, int& endS, int& turn) {
  turn = -1;
  endS = S;
  for (size_t j = 0; j < s.size(); j++) {
    endS = step(endS, s[j] - '0');
    if (endS < 0) return false;
    if (sets[endS][FIN]) {
      turn = j + 1;
      return true;
    }
  }
  return true;
}
bool splitw(int kind, const string& o, int lu, int lv, Tr& t) {  // o: whole output segment -> key
  int L = o.size(), x = 0, y = 0;
  string u, v;
  if (kind != 0) {
    u = o.substr(0, lu);
    while ((x + 1) * lu <= L && o.compare(x * lu, lu, u) == 0) x++;
    if (x * lu >= L) return false;
  }
  if (kind != 2) {
    v = o.substr(L - lv);
    while ((y + 1) * lv <= L - x * lu && o.compare(L - (y + 1) * lv, lv, v) == 0) y++;
  }
  string mid = o.substr(x * lu, L - x * lu - y * lv);
  if (kind == 2) {
    size_t p = mid.find_last_of('1');
    mid.resize(p == string::npos ? 0 : p + 1);
  }
  if (kind == 1 && mid.empty() && u == v) return false;
  if (mid.size() > 600) return false;
  t.dx = kind ? x - PADC / lu : 0;
  t.dy = kind != 2 ? y - PADC / lv : 0;
  t.nk = kid({kind, u, mid, v});
  return true;
}
void compute(int id) {
  KI& K = KS[id];
  Key k = K.k;
  K.turn = 2;
  int lu = k.u.size(), lv = k.v.size();
  Sig su, sv;
  string s;
  vector<pair<int, int>> starts;  // (state set id, qtype)
  BS b;
  if (k.kind == 0) {
    for (auto& x : PRE) b[x.first] = 1;
  } else {
    if (!sigs(k.u, su)) return;
    b[su.q[0]] = 1;
    if (su.q[1] >= 0) b[su.q[1]] = 1;
    s = rep(k.u, PADC / lu);
  }
  int S = mk(b);
  s += k.mid;
  if (k.kind != 2) {
    if (!sigs(k.v, sv)) return;
    s += rep(k.v, PADC / lv);
  } else
    s += string(64, '0');
  int E, T;
  if (!reach(s, S, E, T)) {
    return;
  }
  auto fin = [&](int target, int end, Tr& t) {
    string o;
    int q0;
    runpath(s, S, end, target, o, q0);
    string w = o + s.substr(end);
    t.qin = 0;
    if (k.kind == 0)
      w = PRE.at(q0).first + w;
    else
      t.qin = (q0 == su.q[0]) ? 0 : 1;
    t.st = splitw(k.kind, w, lu, lv, t) ? 1 : -1;
  };
  if (T >= 0) {
    Tr t;
    fin(FIN, T, t);
    KS[id].r[0] = t;
    KS[id].turn = t.st == 1 ? 1 : 2;
    return;
  }
  if (k.kind == 2) return;
  Tr t2[2];
  for (int a = 0; a < 2; a++) {
    t2[a].st = -1;
    if (sv.q[a] >= 0 && sets[E][sv.q[a]]) fin(sv.q[a], s.size(), t2[a]);
  }
  KS[id].r[0] = t2[0];
  KS[id].r[1] = t2[1];
  KS[id].turn = 0;
}

// hash-consed emission words
struct Nd {
  int l, r;
  Z len;
};
vector<Nd> ND = {{0, 0, 1}, {1, 1, 1}};
unordered_map<unsigned long, int> NM;
int cons(int l, int r) {
  unsigned long k = ((unsigned long)l << 32) | (unsigned)r;
  auto it = NM.find(k);
  if (it != NM.end()) return it->second;
  ND.push_back({l, r, ND[l].len + ND[r].len});
  return NM[k] = ND.size() - 1;
}
struct Rs {
  int k, o;
  Z dx, dy, mx, my;
};  // new key (-1 fail), emitted word, sums, prefix minima
Rs comb(const Rs& a, const Rs& b, int k) {
  Rs r;
  r.k = k;
  r.o = cons(a.o, b.o);
  r.dx = a.dx + b.dx;
  r.dy = a.dy + b.dy;
  r.mx = a.dx + b.mx;
  if (a.mx < r.mx) r.mx = a.mx;
  r.my = a.dy + b.my;
  if (a.my < r.my) r.my = a.my;
  return r;
}
unordered_map<unsigned long, Rs> MW, ML;
inline KI& get(int k) {
  if (KS[k].turn == -1) compute(k);
  return KS[k];
}
const long AONE = 5;  // cells a wall moves over a run of 1s
Rs one(const Tr& t, const Key& K, int qout) {
  Rs r;
  r.k = t.nk;
  r.o = t.qin;
  long lx = K.u.size(), ly = K.v.size();
  r.dx = t.dx * lx - (lx == 8 ? (t.qin ? 1 : 5) : lx == 1 ? AONE : 0);
  r.dy = t.dy * ly + (qout < 0 ? 0 : ly == 8 ? (qout ? 1 : 5) : ly == 1 ? AONE : 0);
  r.mx = r.dx < 0 ? r.dx : Z(0);
  r.my = r.dy < 0 ? r.dy : Z(0);
  return r;
}
const Rs BAD = {-1, 0, 0, 0, 0, 0};
// wall in state k consumes the emission word n of everything to its right
Rs walk(int k, int n) {
  unsigned long c = ((unsigned long)k << 32) | (unsigned)n;
  auto it = MW.find(c);
  if (it != MW.end()) return it->second;
  Rs r = BAD;
  if (n < 2) {
    bool f = true;
    int kk = k;
    for (int g = 0; g < 300; g++) {
      KI& K = get(kk);
      if (K.turn == 2) break;
      Tr t = K.turn == 1 ? K.r[0] : K.r[n];
      if (t.st != 1) break;
      Rs q = one(t, K.k, K.turn == 0 ? n : -1);
      r = f ? q : comb(r, q, q.k);
      f = false;
      kk = t.nk;
      if (K.turn == 0) {
        r.k = kk;
        MW[c] = r;
        return r;
      }
    }
    r = BAD;
  } else {
    int l = ND[n].l, rr = ND[n].r;
    Rs a = walk(k, l);
    if (a.k >= 0) {
      Rs b = walk(a.k, rr);
      if (b.k >= 0) r = comb(a, b, b.k);
    }
  }
  return MW[c] = r;
}
Rs last(int k, int j) {
  unsigned long c = ((unsigned long)k << 32) | (unsigned)j;
  auto it = ML.find(c);
  if (it != ML.end()) return it->second;
  Rs r = BAD;
  if (j == 0) {
    KI& K = get(k);
    if (K.turn == 1) r = one(K.r[0], K.k, -1);
  } else {
    Rs a = last(k, j - 1);
    if (a.k >= 0) {
      Rs b = last(a.k, j - 1);
      if (b.k >= 0) r = comb(a, b, b.k);
    }
  }
  return ML[c] = r;
}
bool never(int k) {
  unordered_set<int> s;
  for (int g = 0; g < 300; g++) {
    if (!s.insert(k).second) return true;
    KI& K = get(k);
    if (K.turn != 1) return false;
    k = K.r[0].nk;
  }
  return false;
}
// Follows the walls from the tape for as many trips as the domains allow.
struct Eng {
  bool ok = false;
  Z n = 0;
  vector<It> t;
  string why;
  long jumps = 0;
};
int JL = 0;
long clears = 0;
Eng engine(const vector<It>& tape, const Z& maxn) {
  Eng R;
  struct Dom {
    Z n;
    int l;
  };
  vector<Dom> D;
  vector<string> lit(1), wd;
  for (auto& x : tape) {
    int l = x.w.size();
    bool dom = x.n > 1 && (x.w == "1" || l == 8) && x.n * l >= ENTER;
    Sig s;
    if (dom && sigs(x.w, s)) {
      D.push_back({x.n, l});
      wd.push_back(x.w);
      lit.push_back("");
    } else {
      if (x.n * l > 600) {
        R.why = "mid run";
        return R;
      }
      lit.back() += rep(x.w, x.n.get_si());
    }
  }
  int m = D.size();
  if (!m) {
    R.why = "no dom";
    return R;
  }
  if (MW.size() + ML.size() > 3000000 || KS.size() > 1000000) {
    MW.clear();
    ML.clear();
    NM.clear();
    ND.resize(2);
    KS.clear();
    KM.clear();
    clears++;
  }
  vector<int> K(m + 1);
  K[0] = kid({0, "", lit[0], wd[0]});
  for (int i = 1; i < m; i++) K[i] = kid({1, wd[i - 1], lit[i], wd[i]});
  K[m] = kid({2, wd[m - 1], lit[m], ""});
  int jcap = 200;
  for (auto& d : D) jcap = max<int>(jcap, 200 + 4 * mpz_sizeinbase(d.n.get_mpz_t(), 2));
  int j = JL;
  vector<Rs> r(m + 1);
  bool top = true;
  int i0 = -1;
  while (true) {  // choose the turning wall
    int e = m;
    for (int i = 1; i <= m; i++)
      if (never(K[i])) {
        e = i;
        break;
      }
    if (e != i0) {
      i0 = e;
      top = true;
    }
    if (top) {
      j = j + 3;
      top = false;
    }
    bool ok = true;
    r[e] = last(K[e], j);
    if (r[e].k < 0) ok = false;
    for (int i = e - 1; ok && i >= 0; i--) {
      r[i] = walk(K[i], r[i + 1].o);
      if (r[i].k < 0) ok = false;
    }
    if (ok)
      for (int i = 0; i < e && ok; i++) {
        if (D[i].n * D[i].l + (r[i].my + r[i + 1].mx) < MINC) ok = false;
      }
    if (ok && maxn >= 0 && R.n + ND[r[0].o].len > maxn) ok = false;
    if (!ok) {
      if (j == 0) break;
      j--;
      continue;
    }
    if (j >= jcap) {
      R.why = "FOREVER";
      return R;
    }
    R.n += ND[r[0].o].len;
    R.jumps++;
    for (int i = 0; i <= e; i++) {
      K[i] = r[i].k;
      if (i < e) D[i].n += (r[i].dy + r[i + 1].dx) / D[i].l;
      if (i == e && e < m) D[i].n += r[i].dy / D[i].l;
    }
    JL = j;
    j = j + 1;
    if (R.jumps > 200000) break;
  }
  if (R.n < 1) {
    R.why = "short";
    return R;
  }
  for (int i = 0; i <= m; i++) {
    const Key& Q = KS[K[i]].k;
    if (!Q.mid.empty()) R.t.push_back({Q.mid, 1});
    if (i < m) {
      if (Q.v != KS[K[i + 1]].k.u) {
        fprintf(stderr, "phase mismatch\n");
        exit(1);
      }
      R.t.push_back({Q.v, D[i].n});
    }
  }
  R.ok = true;
  return R;
}
int main(int c, char** v) {
  ifstream e(v[1]);
  e >> NS >> FIN;
  LEN.resize(NS);
  for (auto& x : LEN) e >> x;
  int m;
  e >> m;
  while (m--) {
    int p, b, q, w;
    e >> p >> b >> q >> w;
    Suc[p][b].push_back(q);
    Pred[q][b].push_back({p, (char)('0' + w)});
  }
  e >> m;
  while (m--) {
    int i, s;
    string p;
    e >> i >> p >> s;
    PRE[i] = {p, s};
  }
  ifstream f(v[2]);
  Z k, R;
  int n;
  f >> k >> R >> n;
  vector<It> t(n);
  for (auto& x : t) f >> x.w >> x.n;
  ofstream log(v[3], ios::app);
  double lim = atof(v[4]);
  Z stopR = -1;
  if (c > 5) stopR = Z(v[5]);
  auto T0 = chrono::steady_clock::now();
  long it = 0, ph = 0, gen = 0, cj = 0;
  size_t mi = 0;
  map<string, long> why;
  size_t dg = 0;
  double tl = 0;
  for (;; it++) {
    double el = chrono::duration<double>(chrono::steady_clock::now() - T0).count();
    if (el > lim) break;
    if (stopR >= 0 && R >= stopR) break;
    if (el - tl > 60) {
      tl = el;
      save(v[2], k, R, t);
    }
    {
      Eng E = engine(t, stopR < 0 ? Z(-1) : Z(stopR - R));
      if (E.why == "FOREVER") {
        printf("FOREVER after rounds %s\n", nm(R).c_str());
        save(v[2], k, R, t);
        puts(show(t).c_str());
        return 3;
      }
      if (E.ok) {
        t = norm(E.t);
        R += E.n;
        ph++;
        cj += E.jumps;
        size_t d = R.get_str().size();
        if (d != dg) {
          dg = d;
          log << "event " << ph << " single " << gen << " R" << nm(R) << " items " << t.size()
              << " | " << show(t) << endl;
        }
      } else
        why[E.why]++;
    }
    if (stopR >= 0 && R >= stopR) break;
    RR r;
    try {
      r = trip_once(t);
    } catch (Stuck s) {
      printf("STUCK item %d rounds %s\n", s.k, nm(R).c_str());
      save(v[2], k, R, t);
      puts(show(t).c_str());
      return 2;
    }
    t = norm(r.t);
    mi = max(mi, t.size());
    R += 1;
    gen++;
  }
  save(v[2], k, R, t);
  printf(
      "events %ld chunks %ld single %ld items %zu max %zu walls %zu nodes %zu clears %ld rounds "
      "10^%zu |",
      ph, cj, gen, t.size(), mi, KS.size(), ND.size(), clears, R.get_str().size() - 1);
  for (auto& x : why) printf(" %s:%ld", x.first.c_str(), x.second);
  puts("");
  if (stopR >= 0) puts(show(t).c_str());
}
