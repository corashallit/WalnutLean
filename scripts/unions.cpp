// Compare exact set graphs with a basis closed under preimage up to unions.
// Compile with c++ -std=c++17 -O2. Pass systems/walnut/*.ba in C locale order.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <vector>

using namespace std;
using Bits = vector<uint64_t>;
using Edges = map<unsigned, vector<pair<unsigned, unsigned>>>;
constexpr unsigned limit = 1024;

static void put(Bits& s, unsigned i) { s.at(i / 64) |= uint64_t(1) << (i % 64); }
static bool has(const Bits& s, unsigned i) { return (s.at(i / 64) >> (i % 64)) & 1; }

// Count a constructive witness. Take the first available set that adds
// a bit, in discovery order. A failed scan means even the union of *all*
// previously retained subsets of x is too small.
static int witness(const vector<Bits>& basis, const Bits& x) {
    Bits covered(x.size());
    if (covered == x) return 0;
    int cost = 0;
    for (auto& b : basis) {
        bool extra = false, subset = true;
        for (size_t k = 0; k < x.size(); ++k) {
            if (b[k] & ~x[k]) {
                subset = false;
                break;
            }
            if (b[k] & ~covered[k]) extra = true;
        }
        if (!subset || !extra) continue;
        ++cost;
        for (size_t k = 0; k < x.size(); ++k) covered[k] |= b[k];
        if (covered == x) return cost;
    }
    return -1;
}

struct Counts {
    unsigned sets = 1, cut = 0, edges = 0, joins = 0, refs = 0, widest = 0;
};

static Counts explore(const Edges& cols, Bits seed, bool reverse, bool unions) {
    map<Bits, int> seen{{seed, 1}};
    vector<Bits> basis{seed};
    vector<unsigned> depth{0};
    Bits x(seed.size());
    Counts stats;
    for (size_t i = 0; i < basis.size(); ++i) {
        for (auto& col : cols) {
            fill(x.begin(), x.end(), 0);
            for (auto [p, q] : col.second) {
                if (reverse) swap(p, q);
                if (has(basis[i], p)) put(x, q);
            }
            auto it = seen.find(x);
            int width;
            if (it != seen.end()) {
                width = it->second;
            } else {
                width = unions ? witness(basis, x) : -1;
                if (width < 0) {
                    if (++stats.sets > limit) {
                        stats.cut = depth[i]+1;
                        return stats;
                    }
                    width = 1;
                    basis.push_back(x);
                    depth.push_back(depth[i]+1);
                }
                seen.emplace(x, width);
            }
            ++stats.edges;
            stats.joins += width > 1;
            stats.refs += width;
            stats.widest = max(stats.widest, unsigned(width));
        }
    }
    return stats;
}

static void study(const filesystem::path& path) {
    // Separate implementation of the BA reader and both exact traversals.
    ifstream src(path);
    unsigned init, p, q, a, largest = 0, edges = 0;
    Edges cols;
    vector<unsigned> finals;
    string line;
    char extra;
    if (!(src >> init)) throw runtime_error("missing initial state");
    while (src >> line) {
        if (finals.empty() && sscanf(line.c_str(), "%u,%u->%u%c", &a, &p, &q, &extra) == 3) {
            cols[a].emplace_back(p, q);
            ++edges;
            largest = max({largest, p, q});
        } else if (sscanf(line.c_str(), "%u%c", &p, &extra) == 1) {
            finals.push_back(p);
        } else {
            throw runtime_error("unexpected BA data");
        }
    }
    if (finals.empty() || cols.empty()) throw runtime_error("empty finals or alphabet");
    Bits initial(1+largest / 64), terminal(initial);
    put(initial, init);
    for (auto i : finals) put(terminal, i);
    auto f = explore(cols, initial, false, false);
    auto r = explore(cols, terminal, true, false);
    auto u = explore(cols, terminal, true, true);
    cout << path.stem().string() << ',' << largest+1 << ',' << cols.size() << ',' << edges
         << ',' << init << ',' << finals.size() << ',' << limit
         << ',' << f.sets << ',' << f.cut << ',' << r.sets << ',' << r.cut
         << ',' << u.sets << ',' << u.cut << ',' << u.edges << ',' << u.joins
         << ',' << u.refs << ',' << u.widest << endl;
}

int main(int argc, char** argv) {
    cout << "name,states,symbols,edges,initial,accepting,limit,forward,forward_cut,"
            "reverse,reverse_cut,basis,basis_cut,processed,joins,refs,widest\n";
    for (int i = 1; i < argc; ++i) study(argv[i]);
}
