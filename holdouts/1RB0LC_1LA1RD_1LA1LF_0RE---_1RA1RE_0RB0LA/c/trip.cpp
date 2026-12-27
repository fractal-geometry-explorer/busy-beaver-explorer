// trip.cpp : the rules of py/trip_rules.py for one trip of the head, against the run of X(0, M, b).  Used by that script.
//
//   ./trip B FIRST LAST        arrivals FIRST to LAST at the left end
//
// The tape is cut into pieces: tokens t_(3j+2) and the walls U, N_w, G_w, H, J_w.  At each arrival the pieces from the first token
// behind the left end up to the first cells that are no piece are changed by the rules; all but the first 16 and the last one of
// the result must be found at the same places at the next arrival.  Printed: the arrivals tested and foretold wrongly, the rows of
// touching walls and those with a form of lean/Touching.lean, how many visits from the left end there were before the next
// arrival, and why the rules did not apply to the others.
#define NO_MAIN
#include "returns.cpp"
#include <deque>
#include <map>

struct Node {
  char kind;                          // T, U, N, G, H or J
  int n;
  Node *next;
  Node *after = nullptr, *turned = nullptr;   // results of trip() and front()
};
deque<Node> store;
Node *END;
string why;

Node *put(char kind, int n, Node *next) { store.push_back({kind, n, next}); return &store.back(); }
Node *fail(const string &reason) { if (why.empty()) why = reason; return nullptr; }

// does the wall in front of this take from a token at once?  1 yes, 0 no, -1 not known
int takes(Node *s) {
  while (s->kind == 'U') s = s->next;
  return s == END ? -1 : (s->kind == 'T' || s->kind == 'J') && s->n > 0;
}
Node *take(Node *s) { return s->kind == 'U' ? put('U', 0, take(s->next)) : put(s->kind, s->n - 1, s->next); }

// does this start, behind walls U, with an empty token that meets a crash?  1 yes, 0 no, -1 not known
int crashes(Node *s) {
  while (s->kind == 'U') s = s->next;
  if (s == END) return -1;
  if (s->kind != 'N' || s->n) return 0;
  int t = takes(s->next), c = t ? 0 : crashes(s->next);
  return t < 0 || c < 0 ? -1 : !t && !c;
}

Node *front(Node *s);
Node *trip(Node *s);

// the wall a crash starts with, from what the trip makes of the tape behind the empty tokens
Node *crash(Node *v) {
  if (v == END) return fail("end");
  if (v->kind == 'T') return put('G', v->n, v->next);
  if (v->kind == 'U') return put('H', 0, v->next);
  if (v->kind == 'N') return put('J', v->n, v->next);
  return fail(string("a crash into ") + v->kind);
}

Node *trip_new(Node *s) {
  Node *r = s->next, *v;
  if (s->kind == 'H') return put('T', 0, put('T', 0, put('T', 0, r)));
  if (s->kind == 'J') return (v = crash(r)) ? put('T', s->n, put('T', 0, v)) : nullptr;
  if (s->kind == 'G') return put('T', 0, put('T', 0, put('N', s->n, r)));
  if (r == END || takes(r) < 0 || crashes(r) < 0) return fail("end");
  if (s->kind == 'N' && (s->n || takes(r) || crashes(r))) {
    if (!(v = front(r))) return nullptr;
    return put('T', 0, put('T', s->n, v));
  }
  if (s->kind == 'N') {
    if (!(v = trip(r))) return nullptr;
    if (v == END || v->next == END) return fail("end");
    if (v->kind != 'T' || v->n || v->next->kind != 'T') return fail("a crash behind N_0");
    int b = v->next->n;
    if (!(v = crash(v->next->next))) return nullptr;
    for (int k = 0; k < b; k++) if (!(v = front(v))) return nullptr;
    return put('T', b + 1, v);
  }
  if (r->kind == 'N' && crashes(r)) {
    if (!(v = trip(r->next))) return nullptr;
    if (v == END || v->next == END) return fail("end");
    if (v->kind != 'T' || v->n || v->next->kind != 'T') return fail("a crash behind U N_0");
    return put('T', 1, put('T', 0, put('N', v->next->n, v->next->next)));
  }
  if (!(v = trip(r))) return nullptr;
  if (v == END || v->next == END) return fail("end");
  if (v->kind != 'T' || v->next->kind != 'T') return fail("a crash behind U");
  Node *w = front(v->next->next);
  return w ? put('T', v->n, put('T', v->next->n + 1, w)) : nullptr;
}

Node *trip(Node *s) {
  if (s->after) return s->after;
  vector<Node *> tokens;
  while (s != END && s->kind == 'T' && !s->after) tokens.push_back(s), s = s->next;
  Node *v = s->after ? s->after : trip_new(s);
  if (!v) return nullptr;
  s->after = v;
  for (size_t i = tokens.size(); i-- > 0;) v = tokens[i]->after = put('T', tokens[i]->n, v);
  return v;
}

Node *front_new(Node *s) {
  if (s == END) return fail("end");
  int t = takes(s), c = crashes(s);
  if (t < 0 || c < 0) return fail("end");
  if (t) return put('U', 0, take(s));
  Node *v;
  if (s->kind == 'U' && c) return (v = front(s->next)) ? put('U', 0, v) : nullptr;
  if (s->kind == 'N' && s->n == 0) {
    if (!(v = front(s->next))) return nullptr;
    return v->kind == 'N' ? put('G', v->n, v->next) : put('N', 0, v);
  }
  if (!(v = trip(s))) return nullptr;
  if (v == END || v->next == END) return fail("end");
  if (v->kind != 'T' || v->n || v->next->kind != 'T') return fail("a crash at the turning point");
  return put('N', v->next->n, v->next->next);
}
Node *front(Node *s) {
  if (!s->turned) s->turned = front_new(s);
  return s->turned;
}

typedef vector<pair<char, int>> List;

// the end of the pairs 10 from p on
size_t tens(const string &t, size_t p) {
  while (p + 1 < t.size() && t[p] == '1' && t[p + 1] == '0') p += 2;
  return p;
}
const int SHIFT = 6;                  // a trip moves the tape by so many cells to the left
const int TRIPS = 3;                  // at most so many visits from the left end between two arrivals
const size_t LEFT = 16;               // the first pieces are not compared: the left end acts on them

int cells(pair<char, int> x) {
  const string kinds = "TUNGHJ";
  const int size[] = {5, 6, 4, 8, 9, 7};
  return size[kinds.find(x.first)] + 6 * x.second;
}

// the pieces from the first token behind the left end on, and where that token starts
List cut(const string &t, size_t &begin, size_t from = 25) {
  List out;
  size_t i = t.find("00", from);
  if (i == string::npos) return out;
  begin = from = ++i;
  while (i < t.size()) {
    size_t k = i;                     // the first pair of equal cells
    while (k + 1 < t.size() && t[k] != t[k + 1]) k++;
    size_t len = k + 1 - i;
    if (k + 1 >= t.size() || t[i] != '0') break;
    if (t[k] == '0') {
      if (len % 6 == 5) { out.push_back({'T', (int)len / 6}); i = k + 1; continue; }
      if (len != 3 || t[k + 1] != '0') break;
      size_t p = tens(t, k + 2);      // N_w: 0100 (10)^(3w)
      if ((p - k - 2) % 6 || p >= t.size() || t[p] != '0') break;
      out.push_back({'N', (int)(p - k - 2) / 6});
      i = p;
      continue;
    }
    if (len != 4 || t.compare(k + 1, 2, "10")) break;
    size_t p = tens(t, k + 3), w = p - k - 3;
    if (!t.compare(k + 3, 3, "110")) out.push_back({'H', 0}), i = k + 6;                     // H: 010110110
    else if (w % 6 == 2 && t[p] == '0') out.push_back({'G', (int)w / 6}), i = p;            // G_w: 01011010 (10)^(3w)
    else if (w) break;
    else {
      size_t e = k + 3;               // U: 010110, J_w: 010110 (01)^(3w) 0
      while (e + 1 < t.size() && t[e] == '0' && t[e + 1] == '1') e += 2;
      size_t n = e - k - 3;
      i = k + 3;
      if (n % 6 == 0 && e + 1 < t.size() && t[e] == '0' && t[e + 1] == '0') out.push_back({'J', (int)n / 6}), i = e + 1;
      else out.push_back({'U', 0});
    }
  }
  if (out.empty() || out[0].first != 'T') return cut(t, begin, from);
  while (out.back().first != 'T') out.pop_back();           // it may belong to the right end
  return out;
}

string tape() {
  string s;
  for (Item &x : l) s += char('0' + x.form);
  for (size_t i = r.size(); i-- > 0;) {
    if (r[i].form < 2) { s += char('0' + r[i].form); continue; }
    string w;
    for (int c : word(r[i].form, r[i].j)) w += char('0' + c);
    for (ll k = 0; k < r[i].n; k++) s += w;
  }
  return s;
}

// is `want`, which starts at p, a part of `now`, which starts at p2, apart from its first pieces?
bool found_in(const List &want, ll p, const List &now, ll p2) {
  size_t a = 0, b = 0;
  while ((p != p2 || a < LEFT) && a < want.size() && b < now.size())
    if (p <= p2) p += cells(want[a++]); else p2 += cells(now[b++]);
  size_t n = min(want.size() - a, now.size() - b);
  return n && n + 40 > want.size() - a && equal(want.begin() + a, want.begin() + a + n, now.begin() + b);
}

// walls that touch, and the token behind them: is it a row of lean/Touching.lean?  N_w with w > 0, at most one N_0, then U
bool proved(const List &row, size_t a, size_t b) {
  while (a < b && row[a].first == 'N' && row[a].second) a++;
  bool zero = a < b && row[a] == make_pair('N', 0);
  a += zero;
  while (a < b && row[a].first == 'U') a++;
  return a == b && (!zero || row[b].second > 0);
}

int main(int argc, char **argv) {
  read_table();
  start(atoll(argv[1]));
  ll first = atoll(argv[2]), last = atoll(argv[3]), tested = 0, wrong = 0, rows = 0, known = 0;
  map<string, ll> open;
  map<int, ll> seen;
  vector<List> want;                  // the tape after 0, 1, 2, ... trips
  ll origin = 0, place = 0;           // cells added on the left; where the first piece of `want` must be, from the start
  bool away = true;
  for (ll arrivals = 0; arrivals < last;) {
    origin += facing_left && l.empty();
    if (!move()) { printf("halted\n"); return 1; }
    if (!arrival(away) || ++arrivals < first) continue;
    size_t begin = 0;
    List now = cut(tape(), begin);
    ll here = (ll)begin - origin;
    int visits = 0;                   // from the left end since the last arrival
    while (visits < (int)want.size() && !found_in(want[visits], place - SHIFT * visits, now, here)) visits++;
    if (!want.empty()) {
      if (visits < (int)want.size()) seen[visits]++;
      else if ((int)want.size() <= TRIPS) open["too few trips could be followed"]++;
      else { if (!wrong) fprintf(stderr, "wrong before arrival %lld\n", arrivals); wrong++; }
      want.clear();
    }
    place = here;
    store.clear();
    store.push_back({'E', 0, nullptr});
    END = &store.back();
    END->after = END;
    Node *s = END;
    for (size_t i = now.size(); i-- > 0;) s = put(now[i].first, now[i].second, s);
    for (size_t i = 0, k; i < now.size(); i = k + 1) {
      for (k = i; now[k].first != 'T';) k++;
      if (k > i + 1) rows++, known += proved(now, i, k);
    }
    tested++;
    why.clear();
    if (!trip(s)) open[why]++;
    for (int k = 0; k <= TRIPS && s; k++, s = trip(s)) {
      want.push_back({});
      for (Node *v = s; v != END; v = v->next) want.back().push_back({v->kind, v->n});
      if (!want.back().empty()) want.back().pop_back();     // the right end acts on the last token
    }
    if (want.size() == 1) want.clear();
  }
  printf("tested %lld, wrong %lld; rows of touching walls %lld, proved %lld", tested, wrong, rows, known);
  for (auto &x : seen) printf("; %d visits: %lld", x.first, x.second);
  for (auto &x : open) printf("; %s: %lld", x.first.c_str(), x.second);
  puts("");
}
