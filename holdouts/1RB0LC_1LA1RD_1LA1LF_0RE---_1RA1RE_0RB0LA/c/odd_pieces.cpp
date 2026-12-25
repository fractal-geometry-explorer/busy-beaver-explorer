// odd_pieces.cpp : one wall in front of random tokens until the machine halts (see py/odd_pieces.py).
//   g++ -O2 -o odd_pieces odd_pieces.cpp;  ./odd_pieces 60000 2      so many rows, random seed; about half a minute
// The word of the wall is worked out by itself, as in py/meeting_words.py: when the head leaves it on the right as at the start of a visit, it
// comes back the same way.  If it leaves in another way, the visit is done again with one token more.  Settled tokens at the left are dropped.
// Each row goes on for 60 visits, until the wall is gone, or until the machine halts.  Counted: how often an odd piece comes up (the word can not
// be read as tokens and walls U, N, G, H, J), halts, and visits that do not come back within 8000 cells.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <random>
#include <vector>
using Word = std::vector<unsigned char>;

const int WRITE[6][2] = {{1, 0}, {1, 1}, {1, 1}, {0, 0}, {1, 1}, {0, 0}}, MOVE[6][2] = {{1, -1}, {-1, 1}, {-1, -1}, {1, 0}, {1, 1}, {1, -1}},
          NEXT[6][2] = {{1, 2}, {0, 3}, {0, 5}, {4, 0}, {0, 4}, {1, 0}};
const int TOKENS[8] = {0, 0, 0, 0, 1, 2, 3, 3};     // many empty ones and many of size 3, as in the row that halts
const int VISITS = 60;
const size_t LONG = 8000;
enum Result { MORE, BACK, HALT };

Result visit(Word& word) {
    Word t = {0, 1, 1};
    t.insert(t.end(), word.begin(), word.end());
    long p = 3, end = t.size();
    int q = 0;
    bool seen = false;                              // the rest has been visited: its first 010 still lies in the word
    while (true) {
        if (p < 0) {
            if (q) return MORE;
            if (seen) {
                if (end < 3 || t[end - 3] || !t[end - 2] || t[end - 1]) return MORE;
                end -= 3;
            }
            word.assign({0, 1, 0});
            word.insert(word.end(), t.begin(), t.begin() + end);
            return BACK;
        }
        if (q == 0 && p >= 3 && p == (seen ? end - 3 : end) && !t[p - 3] && t[p - 2] && t[p - 1] && (!seen || (!t[p] && t[p + 1] && !t[p + 2]))) {
            end = p - 3;
            p -= 4;
            seen = true;
            continue;
        }
        if (p >= end) return MORE;
        int x = t[p];
        if (q == 3 && x) return HALT;
        t[p] = WRITE[q][x];
        p += MOVE[q][x];
        q = NEXT[q][x];
    }
}

void drop_tokens(Word& t) {
    size_t i = 0;
    while (true) {
        size_t j = i, k = 0;
        while (j + 1 < t.size() && !t[j] && t[j + 1]) j += 2, k++;
        if (k % 3 != 2 || j >= t.size() || t[j] || (j + 1 < t.size() && t[j + 1])) break;
        i = j + 1;
    }
    t.erase(t.begin(), t.begin() + i);
}

bool readable(const Word& t) {
    size_t n = t.size();
    std::vector<char> ok(n + 1, 0);                 // ok[i]: the cells from i on are pieces
    ok[n] = 1;
    auto at = [&](size_t i, const char* s) {
        for (; *s; s++, i++) if (i >= n || t[i] != *s - '0') return false;
        return true;
    };
    for (long i = n - 1; i >= 0; i--) {
        size_t j = i;
        for (int k = 1; at(j, "01"); k++) {
            j += 2;
            if (k % 3 == 2 && at(j, "0") && ok[j + 1]) ok[i] = 1;
        }
        if (at(i, "010110")) {
            j = i + 6;
            if (ok[j]) ok[i] = 1;
            for (int k = 0;; k++, j += 2) {
                if (k % 3 == 0 && at(j, "0") && ok[j + 1]) ok[i] = 1;
                if (!at(j, "01")) break;
            }
        }
        if (at(i, "010110110") && ok[i + 9]) ok[i] = 1;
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

int main(int argc, char** argv) {
    long rows = argc > 1 ? atol(argv[1]) : 60000, odd = 0, halts = 0, away = 0, gone = 0;
    std::mt19937_64 random(argc > 2 ? atoi(argv[2]) : 2);
    for (long row = 0; row < rows; row++) {
        Word word = {0, 1, 0, 1, 1, 0};
        std::vector<int> tokens;
        bool was = false, over = false;
        for (int i = 0; i < VISITS && !over; i++) {
            Result result;
            while (true) {
                Word next = word;
                result = visit(next);
                if (result == BACK) word = next;
                if (result != MORE || word.size() > LONG) break;
                int x = TOKENS[random() % 8];
                tokens.push_back(x);
                for (int j = 0; j < 3 * x + 2; j++) word.push_back(0), word.push_back(1);
                word.push_back(0);
            }
            if (result != BACK) {
                over = true;
                (result == HALT ? halts : away)++;
                if (result == HALT) {
                    printf("halts at visit %d:", i + 1);
                    for (int x : tokens) printf(" %d", x);
                    puts(was ? "" : "   (no odd piece before)");
                }
                break;
            }
            bool now = !readable(word);
            odd += now && !was;
            was = now;
            drop_tokens(word);
            if (word.empty()) gone++, over = true;
        }
    }
    printf("%ld rows: %ld odd pieces, %ld halts, %ld heads not back; the wall gone %ld times\n", rows, odd, halts, away, gone);
}
