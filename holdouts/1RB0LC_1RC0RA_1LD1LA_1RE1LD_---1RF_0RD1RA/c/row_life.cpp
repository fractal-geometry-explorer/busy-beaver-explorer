// How late can a word break the clock on its right, and which clock readings break the law of two pairs?
//
//   g++ -O2 -std=c++17 row_life.cpp -o row_life && ulimit -s unlimited
//   ./row_life life CELLS             all words of up to CELLS cells: the most ticks before the full row that ends them
//   ./row_life readings F MUL DIGITS  all full rows of F cells, all readings t < MUL * 2^(F/4), whatever word gave them:
//                                     does the law hold for clocks of 3 to DIGITS digits with 3 ones left over?
//
// F is the number of cells of the full row, so 2^(F/4) is the size of clock that the row itself could hold.
#define main round_map_main
#include "round_map.cpp"
#undef main

int cells(const Word &w) { return accumulate(w.begin(), w.end(), (int)w.size() - 1); }

int life(int max_cells) {
    max_asks = LONG_MAX, work_limit = LONG_MAX;
    unordered_map<Word, pair<long, Word>, WordHash> known;  // word -> ticks left, final row
    map<int, tuple<long, Word, Word>> most;                 // cells of the final row -> ticks, first word, row
    for (int n = 1; n <= max_cells; n++) {
        for (long bits = 1; bits < 1L << n; bits += 2) {
            if (!(bits >> (n - 1) & 1)) continue;
            Word first(1, 0);
            bool two_zeros = false;
            for (int i = n - 1; i >= 0; i--) {
                if (bits >> i & 1) first.back()++;
                else if (first.back()) first.push_back(0);
                else two_zeros = true;
            }
            if (two_zeros) continue;
            vector<pair<Word, bool>> path;
            Word w = first;
            while (!known.count(w)) {
                Exit e = trip(A, w);
                if (e.first >= D) { known[w] = {0, w}; break; }
                path.push_back({w, e.first == B});
                w = e.second;
            }
            auto [ticks, row] = known[w];
            for (int i = path.size() - 1; i >= 0; i--) ticks += path[i].second, known[path[i].first] = {ticks, row};
            auto it = most.find(cells(row));
            if (it == most.end() || ticks > get<0>(it->second)) most[cells(row)] = {ticks, first, row};
            trim_memo();
            if (known.size() > 3000000) known.clear();
        }
    }
    double highest = 0;
    for (auto &[f, m] : most) {
        double ratio = get<0>(m) / pow(2, f / 4.0);
        highest = max(highest, ratio);
        printf("row of %d cells: at most %ld ticks (%.2f * 2^(F/4)), from %sto %s\n", f, get<0>(m), ratio,
               show(get<1>(m)).c_str(), show(get<2>(m)).c_str());
    }
    printf("largest ratio %.2f\n", highest);
    return 0;
}

void rows_of(int left, Word &row, vector<Word> &out) {
    bool odd_place = row.size() % 2 == 0;
    for (int b = odd_place ? 1 : 2; b <= left && (odd_place || b <= 3); b += odd_place ? 2 : 1) {
        row.push_back(b);
        if (b == left && odd_place) out.push_back(row);
        if (b < left) rows_of(left - b - 1, row, out);
        row.pop_back();
    }
}

int readings(int f, double mul, int digits) {
    max_asks = 20000;
    vector<Word> rows;
    Word none;
    rows_of(f, none, rows);
    long checked = 0, bad = 0, unfinished = 0, smallest = LONG_MAX;
    Word where;
    const long end = min(mul * pow(2, f / 4.0), pow(2, digits));
    for (auto &row : rows) {
        for (long t = 0; t < end; t++) {
            work = 0, depth = 0;
            try {
                Exit e = trip(A, row);
                int s = e.first;
                Word w = e.second;
                for (int cell : {1, 0, 1, 0}) read_cell(s, w, cell);
                for (int i = 0; i < digits; i++) {
                    for (int j = 0; j < 4; j++) read_cell(s, w, j < 3 || !(t >> i & 1));
                    if (i < 2 || t >> (i + 1)) continue;  // the clock needs more digits for t ticks
                    int s2 = s;
                    Word v = w;
                    for (int j = 0; j < 3; j++) read_cell(s2, v, 1);
                    bool ok = true;
                    for (int k = 1; k <= 3; k++) {
                        read_cell(s2, v, 1), read_cell(s2, v, 0);
                        ok &= k == 1 ? s2 == B || s2 == C : s2 == B && v.back() == 1;
                    }
                    checked++;
                    if (!ok && ++bad && t < smallest) smallest = t, where = row;
                }
            } catch (TooLong &) {
                unfinished++;
            }
            trim_memo();
        }
    }
    printf("%d cells, %zu rows, t < %ld: %ld clocks, %ld break the law, %ld not finished", f, rows.size(), end, checked,
           bad, unfinished);
    if (bad) printf("; smallest t = %ld (%.0f * 2^(F/4)), row %s", smallest, smallest / pow(2, f / 4.0), show(where).c_str());
    puts("");
    return 0;
}

int main(int argc, char **argv) {
    string mode = argc > 1 ? argv[1] : "";
    if (mode == "life" && argc == 3) return life(atoi(argv[2]));
    if (mode == "readings" && argc == 5) return readings(atoi(argv[2]), atof(argv[3]), atoi(argv[4]));
    fprintf(stderr, "usage: see the top of row_life.cpp\n");
    return 2;
}
