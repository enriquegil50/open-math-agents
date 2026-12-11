// Exact modular prefilter for onset25.py. C++17 with GCC/Clang uint128.
// Input: the 26 coefficients of F in descending order, reduced mod U.
// Each output pair is (side, index). Python rechecks the full inequalities.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using u64 = std::uint64_t;
using u128 = __uint128_t;

constexpr u64 m[] = {16777216, 531441, 2401, 169};
constexpr u64 inv[] = {9145801, 482128, 1457, 159};
constexpr u64 U = m[0]*m[1]*m[2]*m[3];
constexpr u128 budget = u128(2)*U*898909/7000;
constexpr u64 cut = 21554390811ULL, start = 300000, chunk = 16384;
static_assert(U < UINT64_MAX/4);
static_assert(u128(cut-1)*(cut-1) <= budget/2 && u128(cut)*cut > budget/2);

using Coeffs = std::array<u64,26>;
using Table = std::array<std::vector<u64>,4>;

Table build(const Coeffs& F, bool reverse) {
    Table data;
    for (int j=0; j<4; ++j) {
        const u64 M = m[j], w = U/M;
        assert(((w%M)*inv[j])%M == 1);
        data[j].assign(M, U);
        Coeffs f = F;
        for (auto& c:f) c %= M;
        for (u64 x=0; x<M; ++x) {
            u64 y=0;
            for (auto c:f) y = (y*x+c)%M;
            auto& entry = data[j][reverse ? y : x];
            assert(entry == U);
            entry = ((reverse ? x : y)*inv[j]%M)*w;
        }
    }
    return data;
}

void scan(const Table& data, bool reverse) {
    const u64 begin = reverse ? 0 : start;
    const u64 end = reverse ? u64((budget/cut+1)/2) : cut;
    // Each bound dominates every exact threshold within the chunk.
    #pragma omp parallel for schedule(static)
    for (u64 i=begin; i<end; i+=chunk) {
        const u128 top = reverse ? budget/(2*i+1) : (budget/i-1)/2;
        const u64 bound = top < U ? u64(top) : U-1;
        const u64 stop = std::min(i+chunk, end);
        std::array<u64,4> pos = {i%m[0],i%m[1],i%m[2],i%m[3]};
        for (u64 x=i; x<stop; ++x) {
            u64 y=0;
            for (int j=0; j<4; ++j) {
                y += data[j][pos[j]];
                if (++pos[j] == m[j]) pos[j]=0;
            }
            if (y>=2*U) y -= 2*U;
            if (y>=U) y -= U;
            if (y <= bound) {
                #pragma omp critical
                std::cout << (reverse ? 'I' : 'D') << ' ' << x << '\n';
            }
        }
    }
}

int main() {
    Coeffs f{};
    for (auto& c:f) {
        if (!(std::cin >> c) || c>=U) return 1;
    }
    scan(build(f,false),false);
    scan(build(f,true),true);
    std::cout << "complete\n";
    return std::cout ? 0 : 1;
}
