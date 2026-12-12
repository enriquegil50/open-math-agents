// Check the two-prefix criterion and find a separate reset for every
// retained scale. Optional second argument --csv lists witness times.
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <unordered_set>
#include <vector>

using U = std::uint32_t;
using Wide = std::uint64_t;

U kept(U x) { return x - x / 9 - x / 15 + x / 45; }

int main(int argc, char **argv) {
    const auto input = argc >= 2 ? std::strtoull(argv[1], nullptr, 10) : 39999997ULL;
    const bool csv = argc == 3 && std::string(argv[2]) == "--csv";
    if (input < 1726 || input > 39999997 || argc > 3 || (argc == 3 && !csv)) {
        std::cerr << "Use pairs [m in 1726..39999997] [--csv]\n";
        return 2;
    }
    const U m = static_cast<U>(input), N = 5 * m + 5, end = N + 7;
    const U q = end / 8640, top = m / 1440;
    std::vector<U> terms(end + 1), freq(end + 1), first_reset(m + 1);
    std::vector<bool> pass(m + 1, true);
    U x = 1, resets = 0, prior = 0, early = 0, late = 0;
    for (U t = 1; t <= end; ++t) {
        if (x == 0 || x > t) return 1;
        terms[t] = x;
        const U k = ++freq[x], ones = freq[1];
        if (t <= m && 5 * Wide(ones) < t) pass[t] = false;
        if (t >= 10 && t <= N && t % 5 == 0 && ones < t / 5)
            pass[t / 5 - 1] = false;
        if (t == m) early = ones;
        if (t == N) late = ones;
        const Wide product = Wide(x) * k;
        if (k == 1) x = terms[x];
        else if (product <= t) x = static_cast<U>(product);
        else {
            if (t > q && x <= m && !first_reset[x]) first_reset[x] = t;
            ++resets;
            x = 1;
        }
        if (t == q) prior = resets;
    }
    U hits = 0, last_fail = 0;
    for (U i = 1; i <= m; ++i) {
        if (pass[i]) ++hits;
        else last_fail = i;
    }
    std::cerr << "m " << m << " A(m) " << early << " N " << N << " A(N) " << late
              << "\npairs passing " << hits << " of " << m << " last failure " << last_fail
              << "\nq " << q << " U " << top << " R(q) " << prior
              << " R(N+7) " << resets << '\n';
    if (5 * Wide(early) < m || late < m + 1) {
        std::cerr << "Hypotheses do not hold for this m\n";
        return 3;
    }
    std::unordered_set<U> used;
    if (csv) std::cout << "s,source,time\n";
    for (U s = q + 1; s <= top; ++s) {
        if (s % 9 == 0 || s % 15 == 0) continue;
        U witness = 0;
        for (U d = 1; d <= 1440; ++d) {
            if (1440 % d != 0) continue;
            const U t = first_reset[d * s];
            if (t && (!witness || t < witness)) witness = t;
        }
        if (!witness || !used.insert(witness).second) return 1;
        const U y = terms[witness];
        if (witness <= q || witness > end || y % s || (1440 * s) % y) return 1;
        if (csv) std::cout << s << ',' << y << ',' << witness << '\n';
    }
    const U guaranteed = top > q ? kept(top) - kept(q) : 0;
    std::cerr << "guaranteed " << guaranteed << " distinct witnesses " << used.size()
              << " actual resets in interval " << resets - prior << '\n';
    return used.size() == guaranteed && guaranteed <= resets - prior ? 0 : 1;
}
