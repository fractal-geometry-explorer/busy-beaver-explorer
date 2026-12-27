// far_walk.cpp : the runs from blank tape far out, group by group, and every odd piece in them (see py/far_walk.py).
//   g++ -O2 -std=c++17 -o far_walk far_walk.cpp;  ./far_walk A 1000000       so many tokens taken in the run of state A;  steps  as third word: print them
//   ./far_walk tape FILE 4000       from the tokens in the file and number 0, until 4000 tokens 1 in a row met the number 0: print the tokens on the tape then,
//                                 or in capitals why it does not come to this;
//                                 ends  as fourth word: print the right end too, after each visit to it
// The tape is a list of groups of walls with settled tokens between them, as in py/groups.py: a group owes the rest of the tape the visits that it has
// passed on, and these are done when the tokens behind the group run out.  Here a group is a word of cells, and one visit to a word is done by
// the machine itself and then looked up.  If the head has to see more, the word is taken with one token more.  A word that is cut off is always
// followed by 010, so that nothing depends on how a word is read; the names of the pieces are only used to tell which words are odd.
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <deque>
#include <numeric>
#include <string>
#include <unordered_map>
#include <vector>
using std::string;

const int WRITE[6][2] = {{1, 0}, {1, 1}, {1, 1}, {0, 0}, {1, 1}, {0, 0}}, MOVE[6][2] = {{1, -1}, {-1, 1}, {-1, -1}, {1, 0}, {1, 1}, {1, -1}},
          NEXT[6][2] = {{1, 2}, {0, 3}, {0, 5}, {4, 0}, {0, 4}, {1, 0}};
const string WALL = "0100101010", LEFT_BY_IT = "0101001010101010";      // the wall that is put in front of a word to send one, and what it leaves
const size_t BLANK = 400, MANY = 3000000;                               // blank cells shown behind the end; words that are remembered

long taken = 0;

[[noreturn]] void stop(const char* why, const string& word) {
    printf("%s after %ld tokens at the word %s\n", why, taken, word.c_str());
    exit(1);
}

// one visit to a word: false if the head has to see more.  through: how often the head visited the rest
bool visit(string& word, bool at_end, int& through) {
    string t = "011" + word + (at_end ? string(BLANK, '0') : "");
    long p = 3, end = t.size();
    int q = 0;
    through = 0;
    while (p >= 0) {
        long edge = through ? end - 3 : end;
        if (!at_end && !q && p >= 3 && p == edge && !t.compare(p - 3, 3, "011") && (!through || !t.compare(p, 3, "010"))) {
            end = p - 3, p -= 4, through++;
            continue;
        }
        if (p >= end) {
            if (at_end) stop("more blank tape needed", word);
            return false;
        }
        int x = t[p] - '0';
        if (q == 3 && x) stop("HALT", word);
        t[p] = '0' + WRITE[q][x], p += MOVE[q][x], q = NEXT[q][x];
    }
    if (q) {
        if (at_end) stop("not back", word);
        return false;
    }
    if (through && t.compare(end - 3, 3, "010")) return false;
    word = "010" + t.substr(0, through ? end - 3 : end);
    if (at_end) word.erase(word.find_last_of('1') + 1);
    return true;
}

// can the cells be read as tokens and walls U, N, G, H, J?
bool readable(const string& t) {
    size_t n = t.size();
    std::vector<char> ok(n + 1, 0);
    ok[n] = 1;
    auto at = [&](size_t i, const char* s) { return !t.compare(i, strlen(s), s); };
    for (long i = n - 1; i >= 0; i--) {
        size_t j = i;
        for (int k = 1; at(j, "01"); k++) {
            j += 2;
            if (k % 3 == 2 && at(j, "0") && ok[j + 1]) ok[i] = 1;
        }
        if (at(i, "010110110") && ok[i + 9]) ok[i] = 1;
        if (at(i, "010110")) {
            j = i + 6;
            if (ok[j]) ok[i] = 1;
            for (int k = 0;; k++, j += 2) {
                if (k % 3 == 0 && at(j, "0") && ok[j + 1]) ok[i] = 1;
                if (!at(j, "01")) break;
            }
        }
        for (const char* head : {"0100", "01011010"}) if (at(i, head)) {
            j = i + strlen(head);
            for (int k = 0;; k++, j += 2) {
                if (k % 3 == 0 && ok[j]) ok[i] = 1;
                if (!at(j, "10")) break;
            }
        }
    }
    return ok[0];
}

// the largest n with 010 (110)^n in the cells; behind a wall and one token n = 4 halts the machine (lean/LongToken.lean)
int pile(const string& t) {
    int most = 0;
    for (size_t i = t.find("010110"); i != string::npos; i = t.find("010110", i + 1)) {
        int n = 1;
        while (!t.compare(i + 3 + 3 * n, 3, "110")) n++;
        most = std::max(most, n);
    }
    return most;
}

// the settled tokens at the left end of a word are cut off; what stays is empty or starts with 010
std::vector<int> cut_left(string& t) {
    std::vector<int> tokens;
    size_t i = 0;
    while (true) {
        size_t j = i;
        while (!t.compare(j, 2, "01")) j += 2;
        size_t k = (j - i) / 2;
        if (k % 3 != 2 || t.compare(j, 1, "0") || (j + 1 < t.size() && t.compare(j + 1, 3, "010"))) break;
        tokens.push_back(k / 3);
        i = j + 1;
    }
    t.erase(0, i);
    return tokens;
}

std::vector<int> cut_right(string& t) {
    std::vector<int> tokens;
    while (!t.empty() && t.back() == '0') {
        size_t i = t.size() - 1;
        while (i >= 2 && !t.compare(i - 2, 2, "01")) i -= 2;
        size_t k = (t.size() - 1 - i) / 2;
        if (k % 3 != 2 || (i && t[i - 1] != '0')) break;
        tokens.insert(tokens.begin(), k / 3);
        t.erase(i);
    }
    return tokens;
}

string cells(int x) {
    string t;
    for (int i = 0; i < 3 * x + 2; i++) t += "01";
    return t + "0";
}

struct Word;
struct Answer {
    int state = 0;                      // 0 not asked yet, 1 more tokens needed, 2 known
    int through = 0;
    std::vector<int> left, behind;
    Word* walls = nullptr;
};
struct Word {
    string cells;
    bool odd;
    int pile;
    Answer visit, front, at_end, front_at_end;
    std::vector<std::pair<int, Word*>> longer;
};
std::unordered_map<string, Word*> words;

Word* word(const string& t) {
    Word*& w = words[t];
    if (!w) w = new Word{t, !readable(t), pile(t), {}, {}, {}, {}, {}};
    return w;
}

const Answer& ask(Word* w, bool front, bool at_end) {
    Answer& a = at_end ? front ? w->front_at_end : w->at_end : front ? w->front : w->visit;
    if (a.state) return a;
    string t = (front ? WALL : "") + w->cells;
    a.state = 1;
    if (!visit(t, at_end, a.through)) return a;
    if (front) {
        if (t.compare(0, LEFT_BY_IT.size(), LEFT_BY_IT)) {
            if (at_end) stop("no wall is left", w->cells);
            return a;
        }
        t.erase(0, LEFT_BY_IT.size());
    }
    a.left = cut_left(t);
    if (!at_end) a.behind = cut_right(t);
    a.walls = word(t);
    a.state = 2;
    return a;
}

Word* longer(Word* w, int x) {
    for (auto& [y, v] : w->longer) if (x == y) return v;
    Word* v = word(w->cells + cells(x));
    w->longer.push_back({x, v});
    return v;
}

struct Event {
    long taken, visits;
    string first, then;
};
struct Group {
    Word* walls;
    std::deque<int> tokens;
    long owed = 0;
    bool end = false;
    long event = -1;
    Group *before = nullptr, *next = nullptr;
};
std::vector<Event> events;
Group* first;
Word* none;
long groups = 1, visits = 0, joined = 0, ended = 0, longest = 0, piles[9] = {0};

void drop(Group* g) {
    g->before->next = g->next;
    if (g->next) g->next->before = g->before;
    delete g;
    groups--;
}

void send_visits(Group* g, long times);

// more tokens behind the group, or one group less
void more(Group* g) {
    Group* h = g->next;
    if (g->owed && h) {
        long owed = g->owed;
        g->owed = 0;
        send_visits(h, owed);
    } else if (g->owed) {
        g->tokens.insert(g->tokens.end(), g->owed, 1);
        g->owed = 0;
    } else if (h) {
        g->walls = word(g->walls->cells + h->walls->cells);
        g->tokens = std::move(h->tokens);
        g->owed = h->owed, g->end = h->end;
        if (g->event < 0) g->event = h->event;
        else if (h->event >= 0) events[h->event].then = "together with another odd piece";
        drop(h);
        joined++;
    } else {
        g->walls = word(g->walls->cells + "0101");      // the last token is an empty one, and the tape behind it blank
        g->end = true;
        ended++;
    }
}

// what a visit makes of the group
const Answer& seen(Group* g, bool front) {
    while (!g->end) {
        Word* w = g->walls;
        size_t k = 0;
        while (true) {
            const Answer& a = ask(w, front, false);
            if (a.state == 2) {
                g->tokens.erase(g->tokens.begin(), g->tokens.begin() + k);
                g->tokens.insert(g->tokens.begin(), a.behind.begin(), a.behind.end());
                g->owed += a.through;
                g->walls = a.walls;
                return a;
            }
            if (k == g->tokens.size()) break;
            w = longer(w, g->tokens[k++]);
        }
        if (k && !g->owed) {                            // the tokens belong to the word now
            g->walls = w;
            g->tokens.clear();
        }
        more(g);
    }
    const Answer& a = ask(g->walls, front, true);
    g->walls = a.walls;
    return a;
}

bool show_ends = false;

void watch(Group* g) {
    if (show_ends && g->end) printf("end %s\n", g->walls->cells.c_str());
    longest = std::max(longest, (long)g->walls->cells.size());
    piles[std::min(g->walls->pile, 8)]++;
    if (!g->end && g->walls->odd) {
        if (g->event < 0) {
            g->event = events.size();
            events.push_back({taken, 0, g->walls->cells, "still there"});
        }
        events[g->event].visits++;
    } else if (g->event >= 0) {
        events[g->event].then = g->end ? "at the right end" : g->walls == none ? "gone" : g->walls->cells;
        g->event = -1;
    }
}

void send_visits(Group* g, long times) {
    while (times) {
        const Answer& a = seen(g, false);
        times--, visits++;
        g->before->tokens.insert(g->before->tokens.end(), a.left.begin(), a.left.end());
        watch(g);
        if (g->end ? g->walls->cells == "0101" : g->walls == none) {
            Group* before = g->before;
            before->tokens.insert(before->tokens.end(), g->tokens.begin(), g->tokens.end());
            before->owed = g->owed + times;
            drop(g);
            break;
        }
    }
}

int take() {
    first->owed++;
    while (first->tokens.empty()) more(first);
    int x = first->tokens.front();
    first->tokens.pop_front();
    return x;
}

// so many walls together into the tokens at the left end
void send(int many) {
    Group* g = first;
    first = new Group{none, {}};
    first->next = g, g->before = first;
    groups++;
    while (many--) {
        const Answer& a = seen(g, true);
        if (a.left.empty()) continue;
        if (many) {                                     // the next wall meets these first
            string t;
            for (int x : a.left) t += cells(x);
            g->walls = word(t + g->walls->cells);
        } else {
            first->tokens.insert(first->tokens.end(), a.left.begin(), a.left.end());
        }
    }
    watch(g);
}

// forget the words that no group holds
void forget() {
    std::vector<std::pair<Group*, string>> held;
    for (Group* g = first; g; g = g->next) held.push_back({g, g->walls->cells});
    for (auto& [t, w] : words) delete w;
    words.clear();
    none = word("");
    for (auto& [g, t] : held) g->walls = word(t);
}

// all visits that are still owed are done, and the tokens on the tape are printed
void print_tape() {
    for (Group* g = first; g; g = g->next) {
        while (g->owed && g->next) {                    // the next group may be gone after this, and leave its own visits
            long owed = g->owed;
            g->owed = 0;
            send_visits(g->next, owed);
        }
        g->tokens.insert(g->tokens.end(), g->owed, 1);
        g->owed = 0;
        if (g->walls != none) stop(g->end ? "RIGHT END of another form" : "WALLS left", g->walls->cells);
    }
    for (Group* g = first; g; g = g->next)
        for (int x : g->tokens) printf("%d ", x);
    puts("");
}

int from_file(const char* name, long rest) {
    FILE* f = fopen(name, "r");
    if (!f) return 1;
    for (int x; fscanf(f, "%d", &x) == 1;) first->tokens.push_back(x);
    fclose(f);
    for (long j = 0, met = 0, before = 0, same = 0; met < rest; taken++) {
        int z = take();
        same = j && j == before && z == 1 ? same + 1 : 0;       // the left end goes through the stretch with another number than 0
        before = j;
        if (same > rest / 6) stop("LEFT END with another number", none->cells);
        met = !j && z == 1 ? met + 1 : 0;
        if (j) send(j);
        if (j || z) first->owed += 2, j += z - 1;
        else j = take();
        if (words.size() > MANY) forget();
    }
    print_tape();
    return 0;
}

int main(int argc, char** argv) {
    long n = argc > 2 ? atol(argv[2]) : 100000, largest = 0;
    bool from_a = argc < 2 || argv[1][0] == 'A', steps = argc > 3;
    none = word("");
    if (argc > 3 && !strcmp(argv[1], "tape")) {
        first = new Group{none, {}};
        show_ends = argc > 4;
        return from_file(argv[2], atol(argv[3]));
    }
    first = new Group{none, from_a ? std::deque<int>{0, 1} : std::deque<int>{0}};
    for (int j = 0; taken < n; taken++) {
        int z = take();
        if (steps) printf("%d %d\n", j, z);
        if (j) send(j);
        if (j || z) first->owed += 2, j += z - 1;
        else j = take();
        largest = std::max(largest, (long)j);
        if (words.size() > MANY) forget();
        if (!steps && (taken + 1) % (n / 10 ? n / 10 : 1) == 0) {
            fprintf(stderr, "%ld tokens taken, %ld groups, %ld visits to groups, %zu odd pieces\n", taken + 1, groups, visits, events.size());
        }
    }
    if (steps) return 0;
    printf("%ld tokens taken, %ld visits to groups, %ld groups now, joined %ld times, at the right end %ld times; largest number %ld, longest word %ld cells; 010 (110)^3 seen %ld times, more than three %ld times\n",
           taken, visits, groups, joined, ended, largest, longest, piles[3],
           std::accumulate(piles + 4, piles + 9, 0L));
    for (auto& e : events) printf("%ld %ld %s %s\n", e.taken, e.visits, e.first.c_str(), e.then.empty() ? "gone" : e.then.c_str());
}
