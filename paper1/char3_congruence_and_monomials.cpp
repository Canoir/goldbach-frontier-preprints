/*
 * Supplementary Code for Paper 1:
 *   "Universal Mod-p Norm-Discriminant Congruences, 3-adic Rigidity, and
 *    Conditional Squarefree Densities in F_q[T^p]-Cosets"
 *
 * File: char3_congruence_and_monomials.cpp
 * Purpose:
 *   1. Exhaustive S(f_0) mod 9 and 3-adic valuation v_3(S(f_0)) distributions
 *      across all 155,001 cosets of F_3[T] for degrees 2 <= n <= 16 (including
 *      Class-1 high-power 9 | S(f_0) verification for 7 <= n <= 15).
 *   2. Exact polynomial sieve over F_9[T] = (F_3[w]/(w^2 + 1))[T] up to
 *      degree 8 (9^8 = 43,046,721 monic polynomials) evaluating all 73,071
 *      characteristic-3 derivative-constant cosets F_9[T^3] and verifying
 *      universal S(f_0) = 0 (mod 3) alongside exact mod-9 breakdown at n = 5.
 *   3. Exact symbolic multivariate determinant computation of Res_Y(H, B + G)
 *      in F_3[u_0, ..., u_{d-1}] via subset DP over companion matrices for
 *      controlled derivative, single-violation, and general H (d in {2, 3},
 *      M in [2d - 1, 3d]), verifying individual monomial vanishing and the
 *      surviving M = 3d top-variable monomial law.
 *
 * Build:
 *   g++ -O3 -march=native -fopenmp -Wall -Wextra -std=c++17 \
 *       char3_congruence_and_monomials.cpp -o char3_congruence_and_monomials -lm
 */

#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <vector>

namespace {

int64_t ipow(int q, int d) {
    int64_t r = 1;
    for (int i = 0; i < d; ++i) r *= q;
    return r;
}

int64_t gauss_irred_count(int q, int d) {
    auto mobius = [](int n) {
        int mu = 1;
        for (int p = 2; p * p <= n; ++p) {
            if (n % p == 0) {
                n /= p;
                if (n % p == 0) return 0;
                mu = -mu;
            }
        }
        if (n > 1) mu = -mu;
        return mu;
    };
    int64_t s = 0;
    for (int k = 1; k <= d; ++k) {
        if (d % k == 0) s += mobius(d / k) * ipow(q, k);
    }
    assert(s % d == 0);
    return s / d;
}

double nCr(int n, int r) {
    if (r < 0 || r > n) return 0.0;
    if (r > n - r) r = n - r;
    double res = 1.0;
    for (int i = 1; i <= r; ++i) res = res * static_cast<double>(n - r + i) / static_cast<double>(i);
    return res;
}

struct SmallField {
    int q = 3;
    int p = 3;
    int add[9][9] = {};
    int sub[9][9] = {};
    int mul[9][9] = {};
    int inv[9] = {};
    int frob[9] = {};

    explicit SmallField(int q_) : q(q_), p(3) {
        if (q == 3) {
            for (int a = 0; a < 3; ++a) {
                for (int b = 0; b < 3; ++b) {
                    add[a][b] = (a + b) % 3;
                    sub[a][b] = (a - b + 3) % 3;
                    mul[a][b] = (a * b) % 3;
                }
                frob[a] = a;
            }
            inv[0] = 0; inv[1] = 1; inv[2] = 2;
        } else {
            assert(q == 9);
            for (int x = 0; x < 9; ++x) {
                int ax = x % 3, bx = x / 3;
                for (int y = 0; y < 9; ++y) {
                    int ay = y % 3, by = y / 3;
                    add[x][y] = ((ax + ay) % 3) + 3 * ((bx + by) % 3);
                    sub[x][y] = ((ax - ay + 3) % 3) + 3 * ((bx - by + 3) % 3);
                    int re = (ax * ay - bx * by) % 3;
                    if (re < 0) re += 3;
                    int im = (ax * by + bx * ay) % 3;
                    mul[x][y] = re + 3 * im;
                }
            }
            inv[0] = 0;
            for (int x = 1; x < 9; ++x) {
                int found = 0;
                for (int y = 1; y < 9; ++y) {
                    if (mul[x][y] == 1) { inv[x] = y; found = 1; break; }
                }
                assert(found);
            }
            for (int x = 0; x < 9; ++x) {
                frob[x] = mul[mul[x][x]][x];
                int ax = x % 3, bx = x / 3;
                assert(frob[x] == ax + 3 * ((3 - bx) % 3));
            }
        }
    }
};

struct Char3PolySieve {
    SmallField F;
    int q, p, max_d;
    std::vector<int64_t> qpow;
    std::vector<std::vector<uint8_t>> is_irred;
    std::vector<std::vector<int8_t>> mu;
    std::vector<std::vector<uint8_t>> is_square;
    std::vector<std::vector<int>> irreds;

    std::vector<int> decode_monic(int d, int64_t tail) const {
        std::vector<int> c(d + 1, 0);
        c[d] = 1;
        int64_t x = tail;
        for (int i = 0; i < d; ++i) { c[i] = static_cast<int>(x % q); x /= q; }
        return c;
    }

    template <typename Callback>
    void visit_multiples(const std::vector<int>& Pc, int dP, int target_d, Callback&& cb) const {
        int e = target_d - dP;
        std::vector<int> acc(target_d + 1, 0);
        for (int i = 0; i <= dP; ++i) acc[e + i] = Pc[i];
        int64_t tail_id = 0;
        for (int i = 0; i < target_d; ++i) tail_id += acc[i] * qpow[i];

        auto dfs = [&](auto&& self, int j, int64_t cur_id) -> void {
            if (j < 0) { cb(cur_id); return; }
            self(self, j - 1, cur_id);
            int saved[20];
            for (int k = 0; k <= dP; ++k) saved[k] = acc[j + k];
            for (int b = 1; b < q; ++b) {
                int64_t id = cur_id;
                for (int k = 0; k <= dP; ++k) {
                    int idx = j + k;
                    int old_c = saved[k];
                    int new_c = F.add[old_c][F.mul[b][Pc[k]]];
                    acc[idx] = new_c;
                    if (idx < target_d) id += (new_c - old_c) * qpow[idx];
                }
                self(self, j - 1, id);
            }
            for (int k = 0; k <= dP; ++k) acc[j + k] = saved[k];
        };
        dfs(dfs, e - 1, tail_id);
    }

    Char3PolySieve(int q_, int max_d_) : F(q_), q(q_), p(3), max_d(max_d_) {
        qpow.resize(max_d + 2, 1);
        for (int i = 1; i <= max_d + 1; ++i) qpow[i] = qpow[i - 1] * q;

        is_irred.resize(max_d + 1);
        mu.resize(max_d + 1);
        is_square.resize(max_d + 1);
        irreds.resize(max_d + 1);
        std::vector<std::vector<uint8_t>> deg_cov(max_d + 1);

        for (int d = 0; d <= max_d; ++d) {
            size_t sz = static_cast<size_t>(qpow[d]);
            is_irred[d].assign(sz, d >= 1 ? 1 : 0);
            mu[d].assign(sz, 1);
            deg_cov[d].assign(sz, 0);
        }

        int half_d = max_d / 2;
        for (int d = 1; d <= half_d; ++d) {
            for (int tail = 0; tail < qpow[d]; ++tail) {
                if (!is_irred[d][tail]) continue;
                irreds[d].push_back(tail);
                auto Pc = decode_monic(d, tail);
                mu[d][tail] = -1;
                deg_cov[d][tail] = static_cast<uint8_t>(d);

                for (int td = d + 1; td <= max_d; ++td) {
                    visit_multiples(Pc, d, td, [&](int64_t tid) {
                        is_irred[td][tid] = 0;
                        mu[td][tid] = static_cast<int8_t>(-mu[td][tid]);
                        deg_cov[td][tid] = static_cast<uint8_t>(deg_cov[td][tid] + d);
                    });
                }

                int d2 = 2 * d;
                if (d2 <= max_d) {
                    std::vector<int> P2(d2 + 1, 0);
                    for (int i = 0; i <= d; ++i)
                        for (int j = 0; j <= d; ++j)
                            P2[i + j] = F.add[P2[i + j]][F.mul[Pc[i]][Pc[j]]];
                    for (int td = d2; td <= max_d; ++td) {
                        visit_multiples(P2, d2, td, [&](int64_t tid) { mu[td][tid] = 0; });
                    }
                }
            }
        }

        for (int d = half_d + 1; d <= max_d; ++d) {
            for (int64_t tail = 0; tail < qpow[d]; ++tail) {
                if (is_irred[d][tail]) irreds[d].push_back(static_cast<int>(tail));
            }
        }
        for (int d = 1; d <= max_d; ++d) {
            for (int64_t tail = 0; tail < qpow[d]; ++tail) {
                if (mu[d][tail] != 0 && deg_cov[d][tail] < d) mu[d][tail] = static_cast<int8_t>(-mu[d][tail]);
            }
        }

        for (int m = 0; m < max_d; m += 2) {
            is_square[m].assign(static_cast<size_t>(qpow[m]), 0);
            int half_m = m / 2;
            int64_t sq_cnt = 0;
            for (int64_t ht = 0; ht < qpow[half_m]; ++ht) {
                auto hc = decode_monic(half_m, ht);
                std::vector<int> sq(m + 1, 0);
                for (int i = 0; i <= half_m; ++i)
                    for (int j = 0; j <= half_m; ++j)
                        sq[i + j] = F.add[sq[i + j]][F.mul[hc[i]][hc[j]]];
                int64_t st = 0;
                for (int i = 0; i < m; ++i) st += sq[i] * qpow[i];
                if (!is_square[m][st]) { is_square[m][st] = 1; ++sq_cnt; }
            }
            assert(sq_cnt == qpow[half_m]);
        }

        for (int d = 1; d <= max_d; ++d) {
            assert(static_cast<int64_t>(irreds[d].size()) == gauss_irred_count(q, d));
            int64_t sm = 0, sm2 = 0;
            for (int64_t tail = 0; tail < qpow[d]; ++tail) {
                sm += mu[d][tail];
                sm2 += mu[d][tail] * mu[d][tail];
                if (is_irred[d][tail]) assert(mu[d][tail] == -1);
            }
            assert(sm == ((d == 1) ? -q : 0));
            assert(sm2 == ((d == 1) ? q : (qpow[d] - qpow[d - 1])));
        }
    }
};

struct CosetCongruenceRow {
    int q = 0, n = 0, d = 0, M_max = 0;
    int64_t coset_size = 0, total_cosets = 0;
    int64_t c0 = 0, c1 = 0, c2 = 0, gen_sf = 0, c1_sign_viol = 0;
    int64_t non_mult_3 = 0, non_mult_9 = 0;
    int64_t mod9_0 = 0, mod9_3 = 0, mod9_6 = 0;
    int64_t c2_mod9_0 = 0, c2_mod9_3 = 0, c2_mod9_6 = 0;
    int64_t c1_mod9_0 = 0, c1_mod9_3 = 0, c1_mod9_6 = 0;
    int64_t v3_hist[6] = {};
    int min_v3_nonzero = 99;
    double c2_rms = 0.0, pred_c2_rms = 0.0, c2_max = 0.0, gen_rms = 0.0;
    double gen_diag_sf_density = 0.0, gen_offdiag_corr = 0.0;
    double os_bound = 0.0, rand_bound = 0.0;
};

CosetCongruenceRow analyze_char3_cosets(const Char3PolySieve& sv, int n) {
    int q = sv.q;
    int p = sv.p;
    std::vector<int> free_pos, fixed_pos;
    for (int k = 0; k < n; ++k) {
        if (k % p == 0) free_pos.push_back(k);
        else fixed_pos.push_back(k);
    }
    int d = static_cast<int>(free_pos.size());
    int f_dim = static_cast<int>(fixed_pos.size());
    int64_t c_size = sv.qpow[d];
    int64_t n_cosets = sv.qpow[f_dim];
    int M_max = (n % p != 0) ? (n - 1) : (n - 2);

    std::vector<int64_t> free_offsets(static_cast<size_t>(c_size), 0);
    for (int64_t idx = 0; idx < c_size; ++idx) {
        int64_t off = 0, x = idx;
        for (int j = 0; j < d; ++j) {
            off += (x % q) * sv.qpow[free_pos[j]];
            x /= q;
        }
        free_offsets[static_cast<size_t>(idx)] = off;
    }

    int64_t c0 = 0, c1 = 0, c2 = 0, gen = 0, c1_viol = 0, gen_sf_tot = 0;
    int64_t nm3 = 0, nm9 = 0, m9_0 = 0, m9_3 = 0, m9_6 = 0;
    int64_t c2_m9_0 = 0, c2_m9_3 = 0, c2_m9_6 = 0, c1_m9_0 = 0, c1_m9_3 = 0, c1_m9_6 = 0;
    int64_t vh0 = 0, vh1 = 0, vh2 = 0, vh3 = 0, vh4 = 0, vh5 = 0;
    int min_v3 = 99;
    double c2_sq = 0.0, c2_mx = 0.0, g_sq = 0.0;

    #pragma omp parallel for reduction(+:c0,c1,c2,gen,c1_viol,gen_sf_tot,nm3,nm9,m9_0,m9_3,m9_6,c2_m9_0,c2_m9_3,c2_m9_6,c1_m9_0,c1_m9_3,c1_m9_6,vh0,vh1,vh2,vh3,vh4,vh5,c2_sq,g_sq) \
                             reduction(min:min_v3) reduction(max:c2_mx) schedule(static)
    for (int64_t cid = 0; cid < n_cosets; ++cid) {
        int c[20] = {0};
        c[n] = 1;
        int64_t base_id = 0, x = cid;
        for (int j = 0; j < f_dim; ++j) {
            int digit = static_cast<int>(x % q);
            x /= q;
            c[fixed_pos[j]] = digit;
            base_id += digit * sv.qpow[fixed_pos[j]];
        }

        int fp[20];
        int deg_fp = -1;
        for (int k = 1; k <= n; ++k) {
            int coeff = sv.F.mul[k % 3][c[k]];
            fp[k - 1] = coeff;
            if (coeff != 0) deg_fp = k - 1;
        }

        int cls = 0;
        bool is_sf = false;
        if (deg_fp < 0) {
            cls = 0;
        } else if (deg_fp == 0) {
            cls = 1; is_sf = true;
        } else {
            int inv_lc = sv.F.inv[fp[deg_fp]];
            int64_t tail = 0;
            for (int i = 0; i < deg_fp; ++i) tail += sv.F.mul[fp[i]][inv_lc] * sv.qpow[i];
            is_sf = (sv.mu[deg_fp][tail] != 0);
            cls = (deg_fp % 2 == 0 && sv.is_square[deg_fp][static_cast<size_t>(tail)]) ? 1 : 2;
        }

        int64_t s = 0, sf_cnt = 0;
        for (int64_t g = 0; g < c_size; ++g) {
            int8_t mv = sv.mu[n][base_id + free_offsets[static_cast<size_t>(g)]];
            s += mv;
            if (mv != 0) ++sf_cnt;
        }

        int r3 = static_cast<int>(((s % 3) + 3) % 3);
        int r9 = static_cast<int>(((s % 9) + 9) % 9);
        if (r3 != 0) ++nm3;
        if (r9 != 0) ++nm9;
        if (r9 == 0) ++m9_0;
        else if (r9 == 3) ++m9_3;
        else if (r9 == 6) ++m9_6;

        if (s == 0) {
            ++vh5;
        } else {
            int64_t t = std::abs(s);
            int v3 = 0;
            while (t % 3 == 0) { ++v3; t /= 3; }
            if (v3 < min_v3) min_v3 = v3;
            if (v3 == 0) ++vh0;
            else if (v3 == 1) ++vh1;
            else if (v3 == 2) ++vh2;
            else if (v3 == 3) ++vh3;
            else ++vh4;
        }

        if (cls == 0) {
            ++c0;
            assert(s == 0);
        } else if (cls == 1) {
            ++c1;
            if (std::abs(s) != sf_cnt) ++c1_viol;
            if (r9 == 0) ++c1_m9_0;
            else if (r9 == 3) ++c1_m9_3;
            else if (r9 == 6) ++c1_m9_6;
        } else {
            ++c2;
            double as = std::abs(static_cast<double>(s));
            c2_sq += as * as;
            if (as > c2_mx) c2_mx = as;
            if (r9 == 0) ++c2_m9_0;
            else if (r9 == 3) ++c2_m9_3;
            else if (r9 == 6) ++c2_m9_6;
            if (is_sf && deg_fp == M_max) {
                ++gen;
                g_sq += as * as;
                gen_sf_tot += sf_cnt;
            }
        }
    }
    assert(c1_viol == 0);

    CosetCongruenceRow row;
    row.q = q; row.n = n; row.d = d; row.M_max = M_max;
    row.coset_size = c_size; row.total_cosets = n_cosets;
    row.c0 = c0; row.c1 = c1; row.c2 = c2; row.gen_sf = gen; row.c1_sign_viol = c1_viol;
    row.non_mult_3 = nm3; row.non_mult_9 = nm9;
    row.mod9_0 = m9_0; row.mod9_3 = m9_3; row.mod9_6 = m9_6;
    row.c2_mod9_0 = c2_m9_0; row.c2_mod9_3 = c2_m9_3; row.c2_mod9_6 = c2_m9_6;
    row.c1_mod9_0 = c1_m9_0; row.c1_mod9_3 = c1_m9_3; row.c1_mod9_6 = c1_m9_6;
    row.v3_hist[0] = vh0; row.v3_hist[1] = vh1; row.v3_hist[2] = vh2;
    row.v3_hist[3] = vh3; row.v3_hist[4] = vh4; row.v3_hist[5] = vh5;
    row.min_v3_nonzero = (min_v3 == 99) ? -1 : min_v3;
    row.c2_rms = (c2 > 0) ? std::sqrt(c2_sq / static_cast<double>(c2)) : 0.0;
    row.pred_c2_rms = std::sqrt((1.0 - 1.0 / static_cast<double>(q)) * static_cast<double>(c_size));
    row.c2_max = c2_mx;
    row.gen_rms = (gen > 0) ? std::sqrt(g_sq / static_cast<double>(gen)) : 0.0;
    row.gen_diag_sf_density = (gen > 0) ? (static_cast<double>(gen_sf_tot) / (static_cast<double>(gen) * static_cast<double>(c_size))) : 0.0;
    row.gen_offdiag_corr = (gen > 0) ? ((g_sq / static_cast<double>(gen)) / static_cast<double>(c_size) - row.gen_diag_sf_density) : 0.0;
    double sq = std::sqrt(static_cast<double>(c_size));
    double betti = nCr(M_max - 1, d);
    row.os_bound = betti * sq;
    row.rand_bound = std::sqrt(betti) * sq;
    return row;
}

int resultant_f3(std::vector<int> a, std::vector<int> b) {
    auto trim = [](std::vector<int>& v) { while (!v.empty() && v.back() == 0) v.pop_back(); };
    trim(a); trim(b);
    if (a.empty() || b.empty()) return 0;
    int res = 1;
    while (b.size() > 1) {
        int db = static_cast<int>(b.size()) - 1;
        int inv_lc = b.back();
        std::vector<int> r = a;
        while (static_cast<int>(r.size()) - 1 >= db && !r.empty()) {
            if (r.back() != 0) {
                int coef = (r.back() * inv_lc) % 3;
                int sh = static_cast<int>(r.size()) - 1 - db;
                for (int i = 0; i <= db; ++i) r[sh + i] = (r[sh + i] - coef * b[i] + 9) % 3;
            }
            r.pop_back();
        }
        trim(r);
        if (r.empty()) return 0;
        int da = static_cast<int>(a.size()) - 1;
        int dr = static_cast<int>(r.size()) - 1;
        if ((da * db) % 2 == 1) res = (3 - res) % 3;
        int pwr = 1;
        for (int i = 0; i < da - dr; ++i) pwr = (pwr * b.back()) % 3;
        res = (res * pwr) % 3;
        a = std::move(b);
        b = std::move(r);
    }
    int da = static_cast<int>(a.size()) - 1;
    int pwr = 1;
    for (int i = 0; i < da; ++i) pwr = (pwr * b[0]) % 3;
    return (res * pwr) % 3;
}

struct MonoCheckResult {
    int d = 0, M = 0;
    std::string h_type;
    int trials = 0, nonzero_sum_cnt = 0;
    std::vector<std::pair<std::string, int>> mono_nonzero;
};

MonoCheckResult symbolic_monomial_audit(int d, int M, const std::string& h_type,
                                        int viol_idx, int trials, uint64_t seed) {
    assert(d == 2 || d == 3);
    assert(M <= 9);
    std::mt19937_64 rng(seed);
    std::uniform_int_distribution<int> U3(0, 2);

    struct Mon { int e[3]; };
    std::vector<Mon> mons;
    int mon_id[10][10][10];
    std::fill(&mon_id[0][0][0], &mon_id[0][0][0] + 1000, -1);
    for (int e0 = 0; e0 <= M; ++e0) {
        for (int e1 = 0; e1 <= M - e0; ++e1) {
            int e2_max = (d == 3) ? (M - e0 - e1) : 0;
            for (int e2 = 0; e2 <= e2_max; ++e2) {
                mon_id[e0][e1][e2] = static_cast<int>(mons.size());
                mons.push_back({{e0, e1, e2}});
            }
        }
    }
    int num_mons = static_cast<int>(mons.size());
    std::vector<std::array<int, 3>> next_mon(num_mons, {{-1, -1, -1}});
    for (int m = 0; m < num_mons; ++m) {
        int e0 = mons[m].e[0], e1 = mons[m].e[1], e2 = mons[m].e[2];
        if (e0 + e1 + e2 + 1 <= M) {
            next_mon[m][0] = mon_id[e0 + 1][e1][e2];
            next_mon[m][1] = mon_id[e0][e1 + 1][e2];
            if (d == 3) next_mon[m][2] = mon_id[e0][e1][e2 + 1];
        }
    }

    std::vector<int> even_mon_ids;
    std::vector<std::string> even_mon_names;
    for (int m = 0; m < num_mons; ++m) {
        bool ok = true;
        for (int j = 0; j < d; ++j) if (mons[m].e[j] < 2 || mons[m].e[j] % 2 != 0) ok = false;
        if (ok) {
            even_mon_ids.push_back(m);
            std::string nm = "u0^" + std::to_string(mons[m].e[0]) + "*u1^" + std::to_string(mons[m].e[1]);
            if (d == 3) nm += "*u2^" + std::to_string(mons[m].e[2]);
            even_mon_names.push_back(nm);
        }
    }
    std::vector<int> even_nz(even_mon_ids.size(), 0);
    int total_sum_nz = 0;

    for (int tr = 0; tr < trials; ++tr) {
        std::vector<int> H(M + 1, 0);
        H[M] = 1;
        for (int k = 0; k < M; ++k) {
            if (h_type == "deriv") H[k] = (k % 3 == 2) ? 0 : U3(rng);
            else if (h_type == "single_viol") H[k] = (k == viol_idx) ? (1 + static_cast<int>(rng() % 2)) : ((k % 3 == 2) ? 0 : U3(rng));
            else H[k] = U3(rng);
        }
        std::vector<int> B(M, 0);
        for (int k = 0; k < M; ++k) B[k] = U3(rng);

        using Mat = std::vector<std::vector<int>>;
        Mat C(M, std::vector<int>(M, 0));
        for (int i = 0; i < M - 1; ++i) C[i + 1][i] = 1;
        for (int k = 0; k < M; ++k) C[k][M - 1] = (3 - H[k]) % 3;

        auto mat_mul = [&](const Mat& X, const Mat& Y) {
            Mat Z(M, std::vector<int>(M, 0));
            for (int i = 0; i < M; ++i)
                for (int k = 0; k < M; ++k) if (X[i][k])
                    for (int j = 0; j < M; ++j) Z[i][j] = (Z[i][j] + X[i][k] * Y[k][j]) % 3;
            return Z;
        };

        std::vector<Mat> Cp(M, Mat(M, std::vector<int>(M, 0)));
        for (int i = 0; i < M; ++i) Cp[0][i][i] = 1;
        for (int k = 1; k < M; ++k) Cp[k] = mat_mul(Cp[k - 1], C);

        Mat A(M, std::vector<int>(M, 0));
        for (int k = 0; k < M; ++k) if (B[k])
            for (int i = 0; i < M; ++i)
                for (int j = 0; j < M; ++j) A[i][j] = (A[i][j] + B[k] * Cp[k][i][j]) % 3;

        int full_mask = (1 << M) - 1;
        std::vector<std::vector<uint8_t>> dp(1 << M);
        dp[0].assign(num_mons, 0);
        dp[0][0] = 1;

        for (int r = 0; r < M; ++r) {
            for (int mask = 0; mask <= full_mask; ++mask) {
                if (__builtin_popcount(mask) != r) continue;
                const auto& cur = dp[mask];
                if (cur.empty()) continue;
                for (int col = 0; col < M; ++col) {
                    if (mask & (1 << col)) continue;
                    int a_rc = A[r][col];
                    int u_rc[3] = {0, 0, 0};
                    bool any_nz = (a_rc != 0);
                    for (int j = 0; j < d; ++j) {
                        u_rc[j] = Cp[j][r][col];
                        if (u_rc[j] != 0) any_nz = true;
                    }
                    if (!any_nz) continue;

                    int inv_cnt = __builtin_popcount(mask >> (col + 1));
                    int sgn = (inv_cnt % 2 == 0) ? 1 : 2;
                    int nmask = mask | (1 << col);
                    if (dp[nmask].empty()) dp[nmask].assign(num_mons, 0);
                    auto& dst = dp[nmask];

                    int sa = (sgn * a_rc) % 3;
                    int su[3] = {(sgn * u_rc[0]) % 3, (sgn * u_rc[1]) % 3, (sgn * u_rc[2]) % 3};
                    for (int m = 0; m < num_mons; ++m) {
                        uint8_t v = cur[m];
                        if (!v) continue;
                        if (sa) dst[m] = static_cast<uint8_t>((dst[m] + v * sa) % 3);
                        for (int j = 0; j < d; ++j) {
                            if (su[j]) {
                                int nm = next_mon[m][j];
                                if (nm >= 0) dst[nm] = static_cast<uint8_t>((dst[nm] + v * su[j]) % 3);
                            }
                        }
                    }
                }
                std::vector<uint8_t>().swap(dp[mask]);
            }
        }

        const auto& poly = dp[full_mask];
        int sum_even = 0;
        for (size_t i = 0; i < even_mon_ids.size(); ++i) {
            int coef = poly[even_mon_ids[i]];
            if (coef != 0) ++even_nz[i];
            sum_even = (sum_even + coef) % 3;
        }
        int sum_f3 = (d % 2 == 1) ? ((3 - sum_even) % 3) : sum_even;
        if (tr < 3) {
            int direct_s_HP = 0;
            int lim = static_cast<int>(ipow(3, d));
            for (int idx = 0; idx < lim; ++idx) {
                std::vector<int> P = B;
                int x = idx;
                for (int j = 0; j < d; ++j) { P[j] = (P[j] + (x % 3)) % 3; x /= 3; }
                direct_s_HP = (direct_s_HP + resultant_f3(H, P)) % 3;
            }
            assert(sum_f3 == direct_s_HP);
        }
        if (sum_f3 != 0) ++total_sum_nz;
    }

    MonoCheckResult res;
    res.d = d; res.M = M; res.h_type = h_type;
    if (h_type == "single_viol") res.h_type += "_h" + std::to_string(viol_idx);
    res.trials = trials;
    res.nonzero_sum_cnt = total_sum_nz;
    for (size_t i = 0; i < even_mon_ids.size(); ++i) res.mono_nonzero.push_back({even_mon_names[i], even_nz[i]});
    return res;
}

}  // namespace

int main(int argc, char** argv) {
    std::string out_path = (argc >= 2) ? argv[1] : "tables/char3_congruence_and_monomials.json";
    auto t0 = std::chrono::steady_clock::now();

    std::cout << "Building F_3[T] exact sieve up to deg 16...\n";
    Char3PolySieve sv3(3, 16);
    std::vector<CosetCongruenceRow> f3_rows;
    for (int n = 2; n <= 16; ++n) f3_rows.push_back(analyze_char3_cosets(sv3, n));

    std::cout << "Building F_9[T] exact sieve up to deg 8...\n";
    Char3PolySieve sv9(9, 8);
    std::vector<CosetCongruenceRow> f9_rows;
    for (int n = 2; n <= 8; ++n) f9_rows.push_back(analyze_char3_cosets(sv9, n));

    std::cout << "Running exact symbolic multivariate monomial attribution...\n";
    std::vector<MonoCheckResult> mono_rows;
    mono_rows.push_back(symbolic_monomial_audit(2, 3, "deriv", -1, 100, 101));
    mono_rows.push_back(symbolic_monomial_audit(2, 3, "general", -1, 100, 102));
    mono_rows.push_back(symbolic_monomial_audit(2, 4, "deriv", -1, 100, 103));
    mono_rows.push_back(symbolic_monomial_audit(2, 4, "single_viol", 2, 100, 104));
    mono_rows.push_back(symbolic_monomial_audit(2, 4, "general", -1, 100, 105));
    mono_rows.push_back(symbolic_monomial_audit(2, 5, "general", -1, 100, 106));
    mono_rows.push_back(symbolic_monomial_audit(2, 6, "deriv", -1, 100, 107));
    mono_rows.push_back(symbolic_monomial_audit(2, 6, "general", -1, 100, 108));
    mono_rows.push_back(symbolic_monomial_audit(3, 5, "general", -1, 50, 201));
    mono_rows.push_back(symbolic_monomial_audit(3, 6, "deriv", -1, 50, 202));
    mono_rows.push_back(symbolic_monomial_audit(3, 6, "single_viol", 2, 50, 203));
    mono_rows.push_back(symbolic_monomial_audit(3, 6, "single_viol", 5, 50, 204));
    mono_rows.push_back(symbolic_monomial_audit(3, 6, "general", -1, 50, 205));
    mono_rows.push_back(symbolic_monomial_audit(3, 7, "deriv", -1, 50, 206));
    mono_rows.push_back(symbolic_monomial_audit(3, 7, "single_viol", 2, 50, 207));
    mono_rows.push_back(symbolic_monomial_audit(3, 7, "single_viol", 5, 50, 208));
    mono_rows.push_back(symbolic_monomial_audit(3, 7, "general", -1, 50, 209));
    mono_rows.push_back(symbolic_monomial_audit(3, 8, "general", -1, 30, 210));
    mono_rows.push_back(symbolic_monomial_audit(3, 9, "deriv", -1, 30, 211));
    mono_rows.push_back(symbolic_monomial_audit(3, 9, "general", -1, 30, 212));

    auto write_coset_arr = [](std::ofstream& jf, const std::vector<CosetCongruenceRow>& rows) {
        for (size_t i = 0; i < rows.size(); ++i) {
            const auto& r = rows[i];
            jf << "    {\"q\": " << r.q << ", \"n\": " << r.n << ", \"d\": " << r.d << ", \"M_max\": " << r.M_max
               << ", \"coset_size\": " << r.coset_size << ", \"total_cosets\": " << r.total_cosets
               << ", \"c0\": " << r.c0 << ", \"c1\": " << r.c1 << ", \"c2\": " << r.c2 << ", \"gen_sf\": " << r.gen_sf
               << ", \"c1_sign_viol\": " << r.c1_sign_viol
               << ", \"non_mult_3\": " << r.non_mult_3 << ", \"non_mult_9\": " << r.non_mult_9
               << ", \"mod9_0\": " << r.mod9_0 << ", \"mod9_3\": " << r.mod9_3 << ", \"mod9_6\": " << r.mod9_6
               << ", \"c2_mod9_0\": " << r.c2_mod9_0 << ", \"c2_mod9_3\": " << r.c2_mod9_3 << ", \"c2_mod9_6\": " << r.c2_mod9_6
               << ", \"c1_mod9_0\": " << r.c1_mod9_0 << ", \"c1_mod9_3\": " << r.c1_mod9_3 << ", \"c1_mod9_6\": " << r.c1_mod9_6
               << ", \"v3_hist\": [" << r.v3_hist[0] << ", " << r.v3_hist[1] << ", " << r.v3_hist[2]
               << ", " << r.v3_hist[3] << ", " << r.v3_hist[4] << ", " << r.v3_hist[5] << "]"
               << ", \"min_v3_nonzero\": " << r.min_v3_nonzero
               << ", \"c2_rms\": " << r.c2_rms << ", \"pred_c2_rms\": " << r.pred_c2_rms
               << ", \"c2_max\": " << r.c2_max << ", \"gen_rms\": " << r.gen_rms
               << ", \"gen_diag_sf_density\": " << r.gen_diag_sf_density
               << ", \"gen_offdiag_corr\": " << r.gen_offdiag_corr
               << ", \"os_bound\": " << r.os_bound << ", \"rand_bound\": " << r.rand_bound
               << "}" << (i + 1 < rows.size() ? "," : "") << "\n";
        }
    };

    std::ofstream jf(out_path);
    assert(jf.is_open());
    jf << std::setprecision(12);
    jf << "{\n  \"f3_congruence\": [\n";
    write_coset_arr(jf, f3_rows);
    jf << "  ],\n  \"f9_congruence\": [\n";
    write_coset_arr(jf, f9_rows);
    jf << "  ],\n  \"symbolic_monomials\": [\n";
    for (size_t i = 0; i < mono_rows.size(); ++i) {
        const auto& m = mono_rows[i];
        jf << "    {\"d\": " << m.d << ", \"M\": " << m.M << ", \"h_type\": \"" << m.h_type
           << "\", \"trials\": " << m.trials << ", \"nonzero_sum_cnt\": " << m.nonzero_sum_cnt
           << ", \"monomials\": {";
        for (size_t k = 0; k < m.mono_nonzero.size(); ++k) {
            jf << "\"" << m.mono_nonzero[k].first << "\": " << m.mono_nonzero[k].second
               << (k + 1 < m.mono_nonzero.size() ? ", " : "");
        }
        jf << "}}" << (i + 1 < mono_rows.size() ? "," : "") << "\n";
    }
    jf << "  ]\n}\n";
    jf.close();

    auto t1 = std::chrono::steady_clock::now();
    std::cout << "Wrote " << out_path << " in "
              << std::chrono::duration<double>(t1 - t0).count() << " s.\n";
    return 0;
}
