// Independent finite check for the triplet Sombor theorem on labeled graphs.
// g++ -O3 -std=c++17 -Wall -Wextra -Werror tests/exhaustive.cpp -o /tmp/tso-check
// /tmp/tso-check
#ifdef NDEBUG
#error "Assertions are required for these checks"
#endif

#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <limits>
#include <utility>
#include <vector>

namespace {
constexpr int max_n = 7;
constexpr int max_squares = 3 * (max_n - 1) * (max_n - 1);
constexpr std::int64_t scale = 1'000'000'000'000;
using Int = std::int64_t;
using Wide = __int128_t;
using Graph = std::array<unsigned, max_n>;
using Histogram = std::array<int, max_squares + 1>;

// All endpoints are integers in units of 10^-12. Even 48 times the sum
// of all 35 weights fits in Int. The root search uses wider products.
struct Interval {
    Int lo = 0, hi = 0;
    void add(Interval other) {
        lo += other.lo;
        hi += other.hi;
    }
};

Interval root(int x) {
    const Wide square = Wide(x) * scale * scale;
    Int a = 0, b = 11 * scale;
    while (a + 1 < b) {
        const Int mid = (a + b) / 2;
        if (Wide(mid) * mid <= square) a = mid;
        else b = mid;
    }
    assert(Wide(a) * a <= square && square < Wide(b) * b);
    return {a, Wide(a) * a == square ? a : b};
}

std::array<Interval, max_squares + 1> roots;

// Three vertices induce a connected subgraph exactly when at least two
// of their three possible edges occur. Degrees use the whole graph.
Interval score(const Graph& adj, int n, Histogram* counts = nullptr) {
    int sq[max_n]{};
    Interval sum;
    for (int i = 0; i < n; ++i) {
        const int d = __builtin_popcount(adj[i]);
        sq[i] = d * d;
        for (int j = 0; j < i; ++j) {
            const unsigned ij = (adj[i] >> j) & 1u;
            for (int k = 0; k < j; ++k) {
                if (ij + ((adj[i] >> k) & 1u) + ((adj[j] >> k) & 1u) < 2) continue;
                const int x = sq[i] + sq[j] + sq[k];
                sum.add(roots[x]);
                if (counts) ++(*counts)[x];
            }
        }
    }
    return sum;
}

// A set is a clique iff removing its first vertex leaves a clique and
// every remaining vertex is adjacent to the removed one.
int clique_number(const Graph& adj, int n) {
    bool clique[1u << max_n];
    clique[0] = true;
    int largest = 0;
    for (unsigned s = 1; s < (1u << n); ++s) {
        const unsigned rest = s & (s - 1);
        clique[s] = clique[rest] && (adj[__builtin_ctz(s)] & rest) == rest;
        if (clique[s]) largest = std::max(largest, __builtin_popcount(s));
    }
    return largest;
}

// Recover parts directly from nonadjacency. Equal adjacency rows within
// a part force exactly the cross edges. Return zero if no balanced
// complete multipartite description exists.
int balanced_parts(const Graph& adj, int n) {
    const unsigned full = (1u << n) - 1;
    unsigned used = 0;
    int blocks = 0, smallest = n, largest = 0;
    for (int i = 0; i < n; ++i) {
        if ((used >> i) & 1u) continue;
        const unsigned part = full ^ adj[i];
        if (part & used) return 0;
        for (int j = 0; j < n; ++j)
            if (((part >> j) & 1u) && adj[j] != adj[i]) return 0;
        const int size = __builtin_popcount(part);
        smallest = std::min(smallest, size);
        largest = std::max(largest, size);
        used |= part;
        ++blocks;
    }
    assert(used == full);
    return largest <= smallest + 1 ? blocks : 0;
}

int labelings(int n, int r) {
    int fact[max_n + 1] = {1};
    for (int i = 1; i <= n; ++i) fact[i] = fact[i - 1] * i;
    const int a = n / r, b = n % r;
    // Ignore permutations within each part and between equal-sized parts.
    int denom = fact[b] * fact[r - b];
    for (int i = 0; i < r; ++i) denom *= fact[a + (i < b)];
    assert(fact[n] % denom == 0);
    return fact[n] / denom;
}

void decimal(Int x) {
    assert(x >= 0);
    std::cout << x / scale << '.' << std::setfill('0') << std::setw(12)
              << x % scale << std::setfill(' ');
}

struct Check {
    int admissible = 0, winners = 0;
    Histogram histogram{};
    Interval target;
    Interval minimum{std::numeric_limits<Int>::max(), std::numeric_limits<Int>::max()};
};
}  // namespace

int main() {
    for (int x = 0; x <= max_squares; ++x) roots[x] = root(x);
    unsigned total = 0, comparisons = 0;
    for (int n = 3; n <= max_n; ++n) {
        Check checks[max_n + 1];
        for (int r = 2; r <= n; ++r) {
            Graph turan{};
            for (int i = 0; i < n; ++i)
                for (int j = 0; j < n; ++j)
                    if (i % r != j % r) turan[i] |= 1u << j;
            assert(balanced_parts(turan, n) == r && clique_number(turan, n) == r);
            checks[r].target = score(turan, n, &checks[r].histogram);
        }

        std::vector<std::pair<int, int>> edges;
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < i; ++j) edges.emplace_back(i, j);
        const unsigned limit = 1u << edges.size();
        total += limit;
        Graph adj{};
        for (unsigned id = 0; id < limit; ++id) {
            // Binary reflected Gray code visits every edge subset exactly once.
            if (id) {
                const auto [i, j] = edges[__builtin_ctz(id)];
                adj[i] ^= 1u << j;
                adj[j] ^= 1u << i;
            }
            const int omega = clique_number(adj, n);
            const int parts = balanced_parts(adj, n);
            assert(parts == 0 || parts == omega);
            const Interval value = score(adj, n);
            for (int r = std::max(2, omega); r <= n; ++r) {
                Check& c = checks[r];
                ++c.admissible;
                ++comparisons;
                if (parts == r) {
                    // Certify exact equality by matching each radicand's multiplicity.
                    Histogram histogram{};
                    score(adj, n, &histogram);
                    assert(histogram == c.histogram);
                    ++c.winners;
                } else {
                    const Int lo = c.target.lo - value.hi;
                    const Int hi = c.target.hi - value.lo;
                    assert(48 * lo >= roots[3].hi * n * (n - 2));
                    // Minimize each endpoint over all nonisomorphic competitors.
                    c.minimum.lo = std::min(c.minimum.lo, lo);
                    c.minimum.hi = std::min(c.minimum.hi, hi);
                }
            }
        }
        for (int r = 2; r <= n; ++r) {
            const Check& c = checks[r];
            assert(c.winners == labelings(n, r));
            assert(c.admissible > c.winners && c.minimum.lo <= c.minimum.hi);
            std::cout << "n=" << n << " r=" << r << " admissible=" << c.admissible
                      << " winners=" << c.winners << " minimum_gap=[";
            decimal(c.minimum.lo);
            std::cout << ", ";
            decimal(c.minimum.hi);
            std::cout << "]\n";
        }
    }
    std::cout << "Passed for " << total << " labeled graphs and " << comparisons
              << " admissible graph/r pairs.\n";
}
