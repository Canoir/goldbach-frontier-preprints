/*
 * Supplementary Code for Paper 1:
 *   "Universal Mod-p Norm-Discriminant Congruences, 3-adic Rigidity, and
 *    Conditional Squarefree Densities in F_q[T^p]-Cosets"
 *
 * File: fq_goldbach_and_cosets.cpp
 * Purpose:
 *   1. Certified carry-free DFS polynomial sieve over F_3[T] (deg <= 16)
 *      and F_5[T] (deg <= 9), verifying Gauss's necklace counts I_q(d) and
 *      exact Mobius identities at every degree.
 *   2. Exhaustive Binary Goldbach verification and exact singular-series
 *      comparison over F_3[T] (deg 1..15) and F_5[T] (deg 1..9) via exact
 *      multidimensional radix-q DFT on (Z/qZ)^n.
 *   3. Complete 3-class F_q[T^q]-coset stratification (Class 0/1/2 and
 *      maximal-degree squarefree-derivative Gen-SF cosets), Orlik-Solomon
 *      Betti and random-angle Frobenius benchmarks, exact diagonal squarefree
 *      density and off-diagonal pair correlation, and mod-q congruence counts.
 *
 * Build:
 *   g++ -O3 -march=native -fopenmp -Wall -Wextra -std=c++17 \
 *       fq_goldbach_and_cosets.cpp -o fq_goldbach_and_cosets -lm
 */

#include <algorithm>
#include <cassert>
#include <chrono>
#include <cmath>
#include <complex>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>

namespace {

constexpr double PI = 3.1415926535897932384626433832795;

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

double twin_prime_constant_fq(int q) {
    double prod = 1.0;
    int max_d = (q == 3) ? 24 : 16;
    for (int d = 1; d <= max_d; ++d) {
        int64_t iq = gauss_irred_count(q, d);
        double qd = std::pow(static_cast<double>(q), static_cast<double>(d));
        double term = 1.0 - 1.0 / ((qd - 1.0) * (qd - 1.0));
        prod *= std::pow(term, static_cast<double>(iq));
    }
    return prod;
}

struct FqPolySieve {
    int q;
    int max_d;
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
    void visit_multiples(const std::vector<int>& P_coeff, int dP, int target_d, Callback&& cb) const {
        int e = target_d - dP;
        std::vector<int> acc(target_d + 1, 0);
        for (int i = 0; i <= dP; ++i) acc[e + i] = P_coeff[i];
        int64_t tail_id = 0;
        for (int i = 0; i < target_d; ++i) tail_id += acc[i] * qpow[i];

        auto dfs = [&](auto&& self, int j, int64_t cur_id) -> void {
            if (j < 0) {
                cb(cur_id);
                return;
            }
            self(self, j - 1, cur_id);
            int64_t id = cur_id;
            for (int b = 1; b < q; ++b) {
                for (int k = 0; k <= dP; ++k) {
                    int idx = j + k;
                    int old_c = acc[idx];
                    int new_c = old_c + P_coeff[k];
                    if (new_c >= q) new_c -= q;
                    acc[idx] = new_c;
                    if (idx < target_d) id += (new_c - old_c) * qpow[idx];
                }
                self(self, j - 1, id);
            }
            for (int k = 0; k <= dP; ++k) {
                int idx = j + k;
                int new_c = acc[idx] + P_coeff[k];
                if (new_c >= q) new_c -= q;
                acc[idx] = new_c;
            }
        };
        dfs(dfs, e - 1, tail_id);
    }

    FqPolySieve(int q_, int max_d_) : q(q_), max_d(max_d_) {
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
                            P2[i + j] = (P2[i + j] + Pc[i] * Pc[j]) % q;
                    for (int td = d2; td <= max_d; ++td) {
                        visit_multiples(P2, d2, td, [&](int64_t tid) {
                            mu[td][tid] = 0;
                        });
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
                if (mu[d][tail] != 0 && deg_cov[d][tail] < d) {
                    mu[d][tail] = static_cast<int8_t>(-mu[d][tail]);
                }
            }
        }

        for (int m = 0; m < max_d; m += 2) {
            is_square[m].assign(static_cast<size_t>(qpow[m]), 0);
            int half_m = m / 2;
            int64_t sq_cnt = 0;
            for (int64_t h_tail = 0; h_tail < qpow[half_m]; ++h_tail) {
                auto hc = decode_monic(half_m, h_tail);
                std::vector<int> sq(m + 1, 0);
                for (int i = 0; i <= half_m; ++i)
                    for (int j = 0; j <= half_m; ++j)
                        sq[i + j] = (sq[i + j] + hc[i] * hc[j]) % q;
                int64_t sq_tail = 0;
                for (int i = 0; i < m; ++i) sq_tail += sq[i] * qpow[i];
                if (!is_square[m][sq_tail]) {
                    is_square[m][sq_tail] = 1;
                    ++sq_cnt;
                }
            }
            assert(sq_cnt == qpow[half_m]);
        }

        // Exact Gauss / Mobius certification
        for (int d = 1; d <= max_d; ++d) {
            assert(static_cast<int64_t>(irreds[d].size()) == gauss_irred_count(q, d));
            int64_t sum_mu = 0, sum_mu2 = 0;
            for (int64_t tail = 0; tail < qpow[d]; ++tail) {
                sum_mu += mu[d][tail];
                sum_mu2 += mu[d][tail] * mu[d][tail];
                if (is_irred[d][tail]) assert(mu[d][tail] == -1);
            }
            assert(sum_mu == ((d == 1) ? -q : 0));
            assert(sum_mu2 == ((d == 1) ? q : (qpow[d] - qpow[d - 1])));
        }
    }
};

void radix_q_dft(std::vector<std::complex<double>>& a, int q, int n, bool invert) {
    size_t N = a.size();
    double sign = invert ? 1.0 : -1.0;
    std::complex<double> W[5][5];
    for (int u = 0; u < q; ++u) {
        for (int v = 0; v < q; ++v) {
            double ang = sign * 2.0 * PI * static_cast<double>((u * v) % q) / static_cast<double>(q);
            W[u][v] = {std::cos(ang), std::sin(ang)};
        }
    }

    size_t stride = 1;
    for (int dim = 0; dim < n; ++dim) {
        size_t block = stride * static_cast<size_t>(q);
        #pragma omp parallel for schedule(static) if (N >= 10000)
        for (size_t base = 0; base < N; base += block) {
            for (size_t offset = 0; offset < stride; ++offset) {
                std::complex<double> x[5], y[5];
                for (int r = 0; r < q; ++r) x[r] = a[base + r * stride + offset];
                for (int u = 0; u < q; ++u) {
                    std::complex<double> s(0.0, 0.0);
                    for (int v = 0; v < q; ++v) s += x[v] * W[u][v];
                    y[u] = s;
                }
                for (int u = 0; u < q; ++u) a[base + u * stride + offset] = y[u];
            }
        }
        stride = block;
    }
    if (invert) {
        double inv_N = 1.0 / static_cast<double>(N);
        #pragma omp parallel for schedule(static) if (N >= 10000)
        for (size_t i = 0; i < N; ++i) a[i] *= inv_N;
    }
}

std::vector<double> compute_exact_singular_series(const FqPolySieve& sv, int n, double C2_fq) {
    int q = sv.q;
    int64_t N = sv.qpow[n];
    std::vector<double> S(static_cast<size_t>(N), C2_fq);
    std::vector<uint8_t> deg_sum(static_cast<size_t>(N), 0);

    int half_n = n / 2;
    for (int d = 1; d <= half_n; ++d) {
        double qd = static_cast<double>(sv.qpow[d]);
        double boost = (qd - 1.0) / (qd - 2.0);
        for (int p_tail : sv.irreds[d]) {
            auto Pc = sv.decode_monic(d, p_tail);
            sv.visit_multiples(Pc, d, n, [&](int64_t tid) {
                S[static_cast<size_t>(tid)] *= boost;
                deg_sum[static_cast<size_t>(tid)] = static_cast<uint8_t>(deg_sum[static_cast<size_t>(tid)] + d);
            });
            std::vector<int> Pk = Pc;
            for (int k = 2; k * d <= n; ++k) {
                std::vector<int> next_Pk(k * d + 1, 0);
                for (size_t i = 0; i < Pk.size(); ++i)
                    for (int j = 0; j <= d; ++j)
                        next_Pk[i + j] = (next_Pk[i + j] + Pk[i] * Pc[j]) % q;
                Pk.swap(next_Pk);
                sv.visit_multiples(Pk, k * d, n, [&](int64_t tid) {
                    deg_sum[static_cast<size_t>(tid)] = static_cast<uint8_t>(deg_sum[static_cast<size_t>(tid)] + d);
                });
            }
        }
    }
    for (int64_t tid = 0; tid < N; ++tid) {
        int dr = n - static_cast<int>(deg_sum[static_cast<size_t>(tid)]);
        if (dr > 0) {
            double qdr = static_cast<double>(sv.qpow[dr]);
            S[static_cast<size_t>(tid)] *= (qdr - 1.0) / (qdr - 2.0);
        }
    }
    return S;
}

struct GoldbachFqRow {
    int q = 0, n = 0;
    int64_t total_targets = 0, num_irreds = 0, zero_count = 0;
    int64_t min_R = 0, max_R = 0;
    double mean_R = 0.0, raw_rms_rel = 0.0, hl_rms_rel = 0.0, hl_max_rel = 0.0;
    double hl_mean_ratio = 0.0, mean_S = 0.0, max_frac_err = 0.0;
    int64_t spot_int_err = 0;
};

GoldbachFqRow verify_goldbach_fq(const FqPolySieve& sv, int n, double C2_fq) {
    int q = sv.q;
    int64_t N = sv.qpow[n];
    std::vector<std::complex<double>> a(static_cast<size_t>(N), {0.0, 0.0});
    for (int idx : sv.irreds[n]) a[static_cast<size_t>(idx)] = {1.0, 0.0};

    radix_q_dft(a, q, n, false);
    #pragma omp parallel for schedule(static) if (N >= 10000)
    for (size_t i = 0; i < static_cast<size_t>(N); ++i) a[i] = a[i] * a[i];
    radix_q_dft(a, q, n, true);

    auto S_monic = compute_exact_singular_series(sv, n, C2_fq);

    GoldbachFqRow row;
    row.q = q; row.n = n;
    row.total_targets = N;
    row.num_irreds = static_cast<int64_t>(sv.irreds[n].size());
    row.mean_R = static_cast<double>(row.num_irreds) * static_cast<double>(row.num_irreds) / static_cast<double>(N);
    row.min_R = 1LL << 60;
    row.max_R = -1;

    int inv2 = (q + 1) / 2;
    int64_t sum_R = 0;
    double sum_raw_rel2 = 0.0, sum_hl_rel2 = 0.0, max_hl_rel = 0.0, sum_hl_ratio = 0.0, sum_S = 0.0;

    for (int64_t r = 0; r < N; ++r) {
        double v = a[static_cast<size_t>(r)].real();
        int64_t rv = std::llround(v);
        row.max_frac_err = std::max(row.max_frac_err, std::abs(v - static_cast<double>(rv)));
        sum_R += rv;
        if (rv == 0) ++row.zero_count;
        if (rv < row.min_R) row.min_R = rv;
        if (rv > row.max_R) row.max_R = rv;

        double raw_rel = (static_cast<double>(rv) - row.mean_R) / row.mean_R;
        sum_raw_rel2 += raw_rel * raw_rel;

        int64_t mid = 0, x = r, pw = 1;
        for (int i = 0; i < n; ++i) {
            int d = static_cast<int>(x % q);
            x /= q;
            mid += ((d * inv2) % q) * pw;
            pw *= q;
        }
        double sf = S_monic[static_cast<size_t>(mid)];
        sum_S += sf;
        double hl_pred = sf * row.mean_R;
        double hl_rel = (static_cast<double>(rv) - hl_pred) / hl_pred;
        sum_hl_rel2 += hl_rel * hl_rel;
        if (std::abs(hl_rel) > max_hl_rel) max_hl_rel = std::abs(hl_rel);
        sum_hl_ratio += static_cast<double>(rv) / hl_pred;
    }
    assert(sum_R == row.num_irreds * row.num_irreds);
    row.raw_rms_rel = std::sqrt(sum_raw_rel2 / static_cast<double>(N));
    row.hl_rms_rel = std::sqrt(sum_hl_rel2 / static_cast<double>(N));
    row.hl_max_rel = max_hl_rel;
    row.hl_mean_ratio = sum_hl_ratio / static_cast<double>(N);
    row.mean_S = sum_S / static_cast<double>(N);

    int num_spots = static_cast<int>(std::min<int64_t>(8, N));
    for (int s = 0; s < num_spots; ++s) {
        int64_t target = (s * 104729LL) % N;
        int td[20];
        int64_t x = target;
        for (int i = 0; i < n; ++i) { td[i] = static_cast<int>(x % q); x /= q; }
        int64_t direct_cnt = 0;
        for (int p_id : sv.irreds[n]) {
            int64_t q_id = 0, pw = 1;
            int px = p_id;
            for (int i = 0; i < n; ++i) {
                int diff = td[i] - (px % q);
                if (diff < 0) diff += q;
                q_id += diff * pw;
                pw *= q;
                px /= q;
            }
            if (sv.is_irred[n][q_id]) ++direct_cnt;
        }
        int64_t got = std::llround(a[static_cast<size_t>(target)].real());
        row.spot_int_err = std::max(row.spot_int_err, std::abs(direct_cnt - got));
    }
    return row;
}

void classify_deriv(const FqPolySieve& sv, int n, const int* c, int& cls, bool& is_sf, int& deg_fp) {
    int q = sv.q;
    int fp[20];
    deg_fp = -1;
    for (int k = 1; k <= n; ++k) {
        int coeff = ((k % q) * c[k]) % q;
        fp[k - 1] = coeff;
        if (coeff != 0) deg_fp = k - 1;
    }
    if (deg_fp < 0) { cls = 0; is_sf = false; return; }
    if (deg_fp == 0) { cls = 1; is_sf = true; return; }
    int lc = fp[deg_fp];
    int inv_lc = 1;
    while ((lc * inv_lc) % q != 1) ++inv_lc;
    int64_t tail = 0;
    for (int i = 0; i < deg_fp; ++i) tail += ((fp[i] * inv_lc) % q) * sv.qpow[i];
    is_sf = (sv.mu[deg_fp][tail] != 0);
    cls = (deg_fp % 2 == 0 && sv.is_square[deg_fp][static_cast<size_t>(tail)]) ? 1 : 2;
}

struct CosetStats {
    int q = 0, n = 0, d = 0, M_max = 0;
    int64_t coset_size = 0, total_cosets = 0;
    int64_t class0_cnt = 0, class1_cnt = 0, class2_cnt = 0, generic_sf_cnt = 0;
    int64_t class0_nonzero = 0, class1_sign_violations = 0, non_mult_q_cnt = 0;
    double class1_min_abs = 0.0, class1_mean_abs = 0.0, class1_max_abs = 0.0;
    double class2_rms = 0.0, class2_max = 0.0, class2_rms_over_sf_sq = 0.0;
    double generic_rms = 0.0, generic_max = 0.0, generic_rms_over_sf_sq = 0.0;
    double generic_diag_sf_density = 0.0, generic_offdiag_corr = 0.0;
    double pred_class2_rms = 0.0, pred_class2_max = 0.0;
    double betti_os = 0.0, orlik_solomon_bound = 0.0, random_angle_bound = 0.0;
    double os_over_trivial = 0.0, rand_over_trivial = 0.0, kappa_emp = 0.0;
};

CosetStats analyze_cosets(const FqPolySieve& sv, int n) {
    int q = sv.q;
    std::vector<int> free_pos, fixed_pos;
    for (int k = 0; k < n; ++k) {
        if (k % q == 0) free_pos.push_back(k);
        else fixed_pos.push_back(k);
    }
    int d = static_cast<int>(free_pos.size());
    int f_dim = static_cast<int>(fixed_pos.size());
    int64_t c_size = sv.qpow[d];
    int64_t n_cosets = sv.qpow[f_dim];

    std::vector<int64_t> free_offsets(static_cast<size_t>(c_size), 0);
    for (int64_t idx = 0; idx < c_size; ++idx) {
        int64_t off = 0, x = idx;
        for (int j = 0; j < d; ++j) {
            off += (x % q) * sv.qpow[free_pos[j]];
            x /= q;
        }
        free_offsets[static_cast<size_t>(idx)] = off;
    }

    int M_max = (n % q != 0) ? (n - 1) : (n - 2);
    int64_t c0_cnt = 0, c1_cnt = 0, c2_cnt = 0, gen_cnt = 0;
    int64_t c0_nz = 0, c1_viol = 0, non_mq = 0, gen_sf_tot = 0;
    double c1_min = 1e30, c1_sum = 0.0, c1_max = 0.0;
    double c2_sq = 0.0, c2_max = 0.0, gen_sq = 0.0, gen_max = 0.0;

    #pragma omp parallel for reduction(+:c0_cnt,c1_cnt,c2_cnt,gen_cnt,c0_nz,c1_viol,non_mq,gen_sf_tot,c1_sum,c2_sq,gen_sq) \
                             reduction(min:c1_min) reduction(max:c1_max,c2_max,gen_max) schedule(static)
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
        int cls = 0, deg_fp = -1;
        bool is_sf = false;
        classify_deriv(sv, n, c, cls, is_sf, deg_fp);

        int64_t s = 0, sf_cnt = 0;
        for (int64_t g = 0; g < c_size; ++g) {
            int8_t mv = sv.mu[n][base_id + free_offsets[static_cast<size_t>(g)]];
            s += mv;
            if (mv != 0) ++sf_cnt;
        }
        if (s % q != 0) ++non_mq;
        double as = std::abs(static_cast<double>(s));

        if (cls == 0) {
            ++c0_cnt;
            if (s != 0) ++c0_nz;
        } else if (cls == 1) {
            ++c1_cnt;
            if (std::abs(s) != sf_cnt) ++c1_viol;
            if (as < c1_min) c1_min = as;
            if (as > c1_max) c1_max = as;
            c1_sum += as;
        } else {
            ++c2_cnt;
            c2_sq += as * as;
            if (as > c2_max) c2_max = as;
            if (is_sf && deg_fp == M_max) {
                ++gen_cnt;
                gen_sq += as * as;
                gen_sf_tot += sf_cnt;
                if (as > gen_max) gen_max = as;
            }
        }
    }

    assert(c0_cnt + c1_cnt + c2_cnt == n_cosets);
    assert(c0_nz == 0);
    assert(c1_viol == 0);

    double sq_c = std::sqrt(static_cast<double>(c_size));
    double sf_density = 1.0 - 1.0 / static_cast<double>(q);
    double pred_rms = std::sqrt(sf_density * static_cast<double>(c_size));
    double pred_max = std::sqrt(2.0 * sf_density * static_cast<double>(n - d) * std::log(static_cast<double>(q))) * sq_c;

    double c2_rms = (c2_cnt > 0) ? std::sqrt(c2_sq / static_cast<double>(c2_cnt)) : 0.0;
    double g_rms = (gen_cnt > 0) ? std::sqrt(gen_sq / static_cast<double>(gen_cnt)) : 0.0;
    double g_diag = (gen_cnt > 0) ? (static_cast<double>(gen_sf_tot) / (static_cast<double>(gen_cnt) * static_cast<double>(c_size))) : 0.0;
    double g_offdiag = (gen_cnt > 0) ? ((gen_sq / static_cast<double>(gen_cnt)) / static_cast<double>(c_size) - g_diag) : 0.0;
    double betti = nCr(M_max - 1, d);
    double os_b = betti * sq_c;
    double rand_b = std::sqrt(betti) * sq_c;

    CosetStats st;
    st.q = q; st.n = n; st.d = d; st.M_max = M_max;
    st.coset_size = c_size; st.total_cosets = n_cosets;
    st.class0_cnt = c0_cnt; st.class1_cnt = c1_cnt; st.class2_cnt = c2_cnt; st.generic_sf_cnt = gen_cnt;
    st.class0_nonzero = c0_nz; st.class1_sign_violations = c1_viol; st.non_mult_q_cnt = non_mq;
    st.class1_min_abs = (c1_cnt > 0) ? c1_min : 0.0;
    st.class1_mean_abs = (c1_cnt > 0) ? (c1_sum / static_cast<double>(c1_cnt)) : 0.0;
    st.class1_max_abs = c1_max;
    st.class2_rms = c2_rms; st.class2_max = c2_max; st.class2_rms_over_sf_sq = c2_rms / pred_rms;
    st.generic_rms = g_rms; st.generic_max = gen_max; st.generic_rms_over_sf_sq = g_rms / pred_rms;
    st.generic_diag_sf_density = g_diag; st.generic_offdiag_corr = g_offdiag;
    st.pred_class2_rms = pred_rms; st.pred_class2_max = pred_max;
    st.betti_os = betti; st.orlik_solomon_bound = os_b; st.random_angle_bound = rand_b;
    st.os_over_trivial = os_b / static_cast<double>(c_size);
    st.rand_over_trivial = rand_b / static_cast<double>(c_size);
    st.kappa_emp = (os_b > 0.0) ? (c2_rms / os_b) : 0.0;
    return st;
}

}  // namespace

int main(int argc, char** argv) {
    std::string out_path = (argc >= 2) ? argv[1] : "tables/fq_goldbach_and_cosets.json";
    auto t0 = std::chrono::steady_clock::now();
    double C2_F3 = twin_prime_constant_fq(3);
    double C2_F5 = twin_prime_constant_fq(5);

    std::cout << "Building F_3[T] exact sieve up to deg 16...\n";
    FqPolySieve sv3(3, 16);
    std::vector<GoldbachFqRow> gb_rows;
    for (int n = 1; n <= 15; ++n) gb_rows.push_back(verify_goldbach_fq(sv3, n, C2_F3));
    std::vector<CosetStats> coset_rows;
    for (int n = 6; n <= 16; ++n) coset_rows.push_back(analyze_cosets(sv3, n));

    std::cout << "Building F_5[T] exact sieve up to deg 9...\n";
    FqPolySieve sv5(5, 9);
    for (int n = 1; n <= 9; ++n) gb_rows.push_back(verify_goldbach_fq(sv5, n, C2_F5));
    for (int n = 6; n <= 9; ++n) coset_rows.push_back(analyze_cosets(sv5, n));

    std::ofstream jf(out_path);
    assert(jf.is_open());
    jf << std::setprecision(12);
    jf << "{\n  \"C2_F3\": " << C2_F3 << ",\n  \"C2_F5\": " << C2_F5 << ",\n  \"goldbach_fq\": [\n";
    for (size_t i = 0; i < gb_rows.size(); ++i) {
        const auto& r = gb_rows[i];
        jf << "    {\"q\": " << r.q << ", \"n\": " << r.n
           << ", \"total_targets\": " << r.total_targets << ", \"num_irreds\": " << r.num_irreds
           << ", \"zero_count\": " << r.zero_count << ", \"min_R\": " << r.min_R << ", \"max_R\": " << r.max_R
           << ", \"mean_R\": " << r.mean_R << ", \"raw_rms_rel\": " << r.raw_rms_rel
           << ", \"hl_rms_rel\": " << r.hl_rms_rel << ", \"hl_max_rel\": " << r.hl_max_rel
           << ", \"hl_mean_ratio\": " << r.hl_mean_ratio << ", \"mean_S\": " << r.mean_S
           << ", \"max_frac_err\": " << r.max_frac_err << ", \"spot_int_err\": " << r.spot_int_err
           << "}" << (i + 1 < gb_rows.size() ? "," : "") << "\n";
    }
    jf << "  ],\n  \"coset_mobius\": [\n";
    for (size_t i = 0; i < coset_rows.size(); ++i) {
        const auto& s = coset_rows[i];
        jf << "    {\"q\": " << s.q << ", \"n\": " << s.n << ", \"d\": " << s.d << ", \"M_max\": " << s.M_max
           << ", \"coset_size\": " << s.coset_size << ", \"total_cosets\": " << s.total_cosets
           << ", \"class0_cnt\": " << s.class0_cnt << ", \"class1_cnt\": " << s.class1_cnt
           << ", \"class2_cnt\": " << s.class2_cnt << ", \"generic_sf_cnt\": " << s.generic_sf_cnt
           << ", \"class0_nonzero\": " << s.class0_nonzero
           << ", \"class1_sign_violations\": " << s.class1_sign_violations
           << ", \"non_mult_q_cnt\": " << s.non_mult_q_cnt
           << ", \"class1_min_abs\": " << s.class1_min_abs
           << ", \"class1_mean_abs\": " << s.class1_mean_abs
           << ", \"class1_max_abs\": " << s.class1_max_abs
           << ", \"class2_rms\": " << s.class2_rms << ", \"class2_max\": " << s.class2_max
           << ", \"class2_rms_over_sf_sq\": " << s.class2_rms_over_sf_sq
           << ", \"generic_rms\": " << s.generic_rms << ", \"generic_max\": " << s.generic_max
           << ", \"generic_rms_over_sf_sq\": " << s.generic_rms_over_sf_sq
           << ", \"generic_diag_sf_density\": " << s.generic_diag_sf_density
           << ", \"generic_offdiag_corr\": " << s.generic_offdiag_corr
           << ", \"pred_class2_rms\": " << s.pred_class2_rms << ", \"pred_class2_max\": " << s.pred_class2_max
           << ", \"betti_os\": " << s.betti_os << ", \"orlik_solomon_bound\": " << s.orlik_solomon_bound
           << ", \"random_angle_bound\": " << s.random_angle_bound
           << ", \"os_over_trivial\": " << s.os_over_trivial
           << ", \"rand_over_trivial\": " << s.rand_over_trivial
           << ", \"kappa_emp\": " << s.kappa_emp
           << "}" << (i + 1 < coset_rows.size() ? "," : "") << "\n";
    }
    jf << "  ]\n}\n";
    jf.close();

    auto t1 = std::chrono::steady_clock::now();
    std::cout << "Wrote " << out_path << " in "
              << std::chrono::duration<double>(t1 - t0).count() << " s.\n";
    return 0;
}
