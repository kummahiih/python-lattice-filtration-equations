// Optional CCXXII replay. C++17, with optional OpenMP over disjoint blocks.
// Each experiment is (twice the lcm, number of remainders, inclusive limit).
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <string>
#include <tuple>
#include <vector>

using Integer = std::int64_t;
using Entry = std::tuple<Integer, Integer, Integer>; // numerator, denominator, cutoff

// Hyperbola count and the first integer strictly beyond the square root.
std::pair<Integer, Integer> edges(Integer n) {
    Integer i = 1, total = -n;
    for (; i*i <= n; ++i) total += 2*(n/i);
    return {total - (i-1)*(i-1), i};
}

void increments(Integer b, Integer top, std::vector<std::int32_t>& delta) {
    delta.resize(top-b);
    // delta[i] = tau(b+i+1) - 1. Count pairs with smaller member d,
    // starting at d*d. The pair (1,n) already contributes one for n>1.
    std::fill(delta.begin(), delta.end(), 1);
    if (b == 0) delta[0] = 0;
    for (Integer d = 2; d*d <= top; ++d) {
        if (d*d > b) --delta[d*d-b-1];
        for (Integer n = std::max(d*d, (b/d+1)*d); n <= top; n += d)
            delta[n-b-1] += 2;
    }
}

void report(std::vector<Entry>& kept) {
    std::sort(kept.begin(), kept.end());
    std::cout << "kept " << kept.size() << '\n';
    for (std::size_t i = 0; i < kept.size(); ++i) {
        const auto [p,d,x] = kept[i];
        for (std::size_t j = i+1; j < kept.size(); ++j) {
            const auto [q,f,y] = kept[j];
            if (q != p || f != d) break;
            std::cout << "  " << p << '/' << d << " at " << x << " and " << y << '\n';
        }
    }
}

void scan(Integer period, Integer width, Integer limit) {
    // At most 20 billion. Products and sums fit signed 64 bits.
    // Even the crude bound 2*sqrt(n) fits a 32-bit increment.
    constexpr Integer block = 1 << 18;
    std::vector<Entry> kept;
    #pragma omp parallel
    {
        std::vector<Entry> local;
        std::vector<std::int32_t> delta(block);
        #pragma omp for schedule(dynamic, 32)
        for (Integer b = 0; b < limit; b += block) {
            const Integer top = std::min(b+block, limit);
            increments(b, top, delta);
            Integer e = edges(b).first;
            const auto [end, cap] = edges(top);
            // Start with the partial period straddling b, if any.
            Integer start = std::max(period, b/period*period);
            for (Integer n = b+1; n <= top; ++n) {
                e += delta[n-b-1];
                if (n >= start+width) start += period;
                if (n < start) continue;
                const Integer k = start/period, g = std::gcd(e,k), d = k/g;
                if (n < 961 || d*period <= 2*(width+1)*cap)
                    local.emplace_back(e/g, d, n);
            }
            if (e != end) std::abort();
        }
        #pragma omp critical
        kept.insert(kept.end(), local.begin(), local.end());
    }
    std::cout << period << " through " << limit << ", ";
    report(kept);
}

// Read (p,d,first,last) from ratio_windows.py or primitive_windows.py. At k divisible by d
// only the five cutoffs starting at 90*k can hit E = p*(k/d).
void windows() {
    constexpr Integer limit = 1000000000000LL;
    struct Window { Integer p, d, first, last; };
    std::vector<Window> intervals;
    Window w;
    while (std::cin >> w.p) {
        if (!(std::cin >> w.d >> w.first >> w.last) ||
            w.d < 1 || w.d > 14 || w.p < 1 || w.p > 100000 ||
            w.first < 1 || w.first > w.last || w.last > limit/90 ||
            w.last-w.first > 30000 || w.first % w.d || w.last % w.d ||
            std::gcd(w.p, w.d) != 1) std::abort();
        intervals.push_back(w);
    }
    if (!std::cin.eof() || intervals.empty()) std::abort();
    std::vector<Entry> kept;
    #pragma omp parallel
    {
        std::vector<Entry> local;
        std::vector<std::int32_t> delta;
        #pragma omp for schedule(dynamic)
        for (std::size_t i = 0; i < intervals.size(); ++i) {
            const auto [p,d,first,last] = intervals[i];
            const Integer b = 90*first-1, top = std::min(limit,90*last+4);
            increments(b, top, delta);
            Integer e = edges(b).first;
            Integer start = 90*first, target = p*(first/d);
            for (Integer n = b+1; n <= top; ++n) {
                e += delta[n-b-1];
                if (n < start) continue;
                if (e == target) local.emplace_back(p,d,n);
                if (n == start+4) {
                    start += 90*d;
                    target += p;
                }
            }
            if (e != edges(top).first) std::abort();
        }
        #pragma omp critical
        kept.insert(kept.end(), local.begin(), local.end());
    }
    std::cout << intervals.size() << " intervals, ";
    report(kept);
}

int main(int argc, char** argv) {
    if (argc == 2 && std::string(argv[1]) == "windows") {
        windows();
        return 0;
    }
    if (argc != 1) return 1;
    scan(30, 3, 463020);
    scan(18, 3, 174151);
    scan(70, 5, 2197233);
    scan(126, 7, 9509347);
    scan(42, 3, 502971799);
    scan(90, 5, 20000000000LL);
    // Every collision at period 630 and width 3 also occurs in the last scan.
}
