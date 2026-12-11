// Finite experiment for the geometric criterion in Fifth.lean.
// Compile with a C++17 compiler. The default limit uses about 1.5 GiB.
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

using U = std::uint32_t;
using Wide = std::uint64_t;

int main(int argc, char **argv) {
    const auto limit = argc == 2 ? std::strtoull(argv[1], nullptr, 10) : 200000000ULL;
    if (limit < 77760 || limit > 200000000 || argc > 2) {
        std::cerr << "Use a limit between 77760 and 200000000\n";
        return 2;
    }
    const U n = static_cast<U>(limit);
    const U max_m = n / 7776;
    std::vector<U> terms(n + 1), count(n + 1);
    std::vector<bool> passes(max_m + 1, true);
    U x = 1, resets = 0, last_bad = 0, bad = 0;
    U min_num = 1, min_den = 1;
    for (U t = 1; t <= n; ++t) {
        if (x == 0 || x > t) return 1;
        terms[t] = x;
        const U k = ++count[x];
        const U ones = count[1];
        if (5 * Wide(ones) < t) {
            ++bad;
            last_bad = t;
            for (U d = 1; d <= 7776 && t % d == 0; d *= 6) {
                if (t / d <= max_m) passes[t / d] = false;
            }
        }
        if (t >= 1000000 && Wide(ones) * min_den < Wide(min_num) * t) {
            min_num = ones;
            min_den = t;
        }
        const Wide product = Wide(k) * x;
        if (k == 1) x = terms[x];
        else if (product <= t) x = static_cast<U>(product);
        else {
            ++resets;
            x = 1;
        }
        if (t == 1000000 && (ones != 205245 || resets != 146995)) return 1;
        if (t == 1000000 || t == 10000000 || t == 100000000 || t == n)
            std::cout << "t " << t << " ones " << ones << " resets " << resets << '\n';
    }
    U hits = 0, last_miss = 0;
    for (U m = 10; m <= max_m; ++m) {
        if (passes[m]) ++hits;
        else last_miss = m;
    }
    std::cout << "prefixes below one fifth " << bad << " last " << last_bad << '\n';
    if (n >= 1000000)
        std::cout << "minimum from 1000000 " << min_num << "/" << min_den << '\n';
    std::cout << "m in [10," << max_m << "] passing " << hits
              << " of " << max_m - 9 << " last failure " << last_miss << '\n';
}
