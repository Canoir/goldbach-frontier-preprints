#!/usr/bin/env python3
"""
Standalone Verification Suite for Frontier 6:
  "Higher p-adic Slopes (v_p > 0) and Higher Teichmuller Twists omega^j (2 <= j <= p - 2)"

Author: Amir Hossein Vahedi (Independent Researcher)
ORCID:  0009-0006-4036-7052

Pure Python 3 stdlib + self-compiled g++ -O3 -std=c++17 helper (deleted on exit).
Writes certified numerical output to tables/frontier6_results.json.
"""
import sys

sys.dont_write_bytecode = True

import json
import random
import subprocess
import time
from itertools import combinations_with_replacement
from pathlib import Path

BASE = Path(__file__).resolve().parent
TABLES = BASE / "tables"

CPP_SOURCE = r"""
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <map>
#include <random>
#include <sstream>
#include <thread>
#include <string>
#include <vector>

using namespace std;

// -----------------------------------------------------------------------------
// General finite-field helpers for F_{3^m}
// -----------------------------------------------------------------------------
struct GF3 {
    int m, q;
    vector<int> mod;
    vector<vector<int>> add_t, sub_t, mul_t;
    vector<int> inv_t, chi2_t;
    int idx(const vector<int> &v) const {
        int r = 0, p = 1;
        for (int i = 0; i < m; ++i) { r += v[i] * p; p *= 3; }
        return r;
    }
    vector<int> dec(int x) const {
        vector<int> v(m);
        for (int i = 0; i < m; ++i) { v[i] = x % 3; x /= 3; }
        return v;
    }
    void init(int m_, const vector<int> &mod_) {
        m = m_; mod = mod_; q = 1;
        for (int i = 0; i < m; ++i) q *= 3;
        add_t.assign(q, vector<int>(q));
        sub_t.assign(q, vector<int>(q));
        mul_t.assign(q, vector<int>(q));
        inv_t.assign(q, 0);
        chi2_t.assign(q, 0);
        for (int a = 0; a < q; ++a) {
            auto va = dec(a);
            for (int b = 0; b < q; ++b) {
                auto vb = dec(b);
                vector<int> s(m), d(m), pr(2 * m, 0);
                for (int i = 0; i < m; ++i) {
                    s[i] = (va[i] + vb[i]) % 3;
                    d[i] = (va[i] + 3 - vb[i]) % 3;
                }
                for (int i = 0; i < m; ++i) if (va[i])
                    for (int j = 0; j < m; ++j) pr[i + j] = (pr[i + j] + va[i] * vb[j]) % 3;
                for (int k = 2 * m - 2; k >= m; --k) if (pr[k]) {
                    int c = pr[k];
                    for (int i = 0; i <= m; ++i) pr[k - m + i] = (pr[k - m + i] + 3 - (c * mod[i]) % 3) % 3;
                }
                pr.resize(m);
                add_t[a][b] = idx(s);
                sub_t[a][b] = idx(d);
                mul_t[a][b] = idx(pr);
            }
        }
        auto fpow = [&](int base, int exp) {
            int res = 1, b = base;
            while (exp) {
                if (exp & 1) res = mul_t[res][b];
                b = mul_t[b][b];
                exp >>= 1;
            }
            return res;
        };
        for (int a = 1; a < q; ++a) {
            inv_t[a] = fpow(a, q - 2);
            int c = fpow(a, (q - 1) / 2);
            chi2_t[a] = (c == 1) ? 1 : -1;
        }
    }
};

// Exact resultant Res(a, b) over F_{3^m}, safe for da == 0, db == 0, and leading zeros.
static inline int res_gf3(const GF3 &F, int *a, int da, int *b, int db) {
    while (da >= 0 && a[da] == 0) --da;
    while (db >= 0 && b[db] == 0) --db;
    if (da < 0 || db < 0) return 0;
    if (da == 0) {
        int res = 1;
        for (int k = 0; k < db; ++k) res = F.mul_t[res][a[0]];
        return res;
    }
    int res = 1;
    while (da > 0 && db > 0) {
        if (da < db) {
            swap(a, b); swap(da, db);
            if ((da & 1) && (db & 1)) res = F.sub_t[0][res];
        }
        int inv_lc = (b[db] == 1) ? 1 : F.inv_t[b[db]];
        int r[24];
        for (int i = 0; i <= da; ++i) r[i] = a[i];
        int dr = da;
        while (dr >= db) {
            int c = (inv_lc == 1) ? r[dr] : F.mul_t[r[dr]][inv_lc];
            int sh = dr - db;
            for (int i = 0; i <= db; ++i)
                r[sh + i] = F.sub_t[r[sh + i]][F.mul_t[c][b[i]]];
            while (dr >= 0 && r[dr] == 0) --dr;
        }
        if (dr < 0) return 0;
        if (b[db] != 1) {
            int lc = b[db];
            for (int k = 0; k < da - dr; ++k) res = F.mul_t[res][lc];
        }
        if ((da & 1) && (db & 1)) res = F.sub_t[0][res];
        for (int i = 0; i <= dr; ++i) a[i] = r[i];
        da = dr;
        swap(a, b); swap(da, db);
    }
    if (db == 0) { for (int k = 0; k < da; ++k) res = F.mul_t[res][b[0]]; }
    else if (da == 0) { for (int k = 0; k < db; ++k) res = F.mul_t[res][a[0]]; }
    return res;
}

static int pow_int(int base, int exp) {
    int r = 1;
    for (int i = 0; i < exp; ++i) r *= base;
    return r;
}

static int vp_int(int64_t x, int p) {
    if (x == 0) return -1; // represents +infinity
    if (x < 0) x = -x;
    int v = 0;
    while (x % p == 0) { x /= p; ++v; }
    return v;
}

static bool gcd_is_one_mod_p(const int *A, int dA, const int *B, int dB, int p) {
    int a[32], b[32];
    int da = dA, db = dB;
    while (da >= 0 && A[da] % p == 0) --da;
    while (db >= 0 && B[db] % p == 0) --db;
    if (da < 0 || db < 0) return false;
    for (int i = 0; i <= da; ++i) a[i] = A[i] % p;
    for (int i = 0; i <= db; ++i) b[i] = B[i] % p;
    auto modpow = [&](int x, int e) {
        int r = 1; x %= p;
        while (e) { if (e & 1) r = r * x % p; x = x * x % p; e >>= 1; }
        return r;
    };
    while (db >= 0) {
        if (da < db) {
            swap(da, db);
            for (int i = 0; i <= max(da, db); ++i) swap(a[i], b[i]);
        }
        int r[32];
        for (int i = 0; i <= da; ++i) r[i] = a[i];
        int dr = da;
        int inv_lc = modpow(b[db], p - 2);
        while (dr >= db) {
            int c = r[dr] * inv_lc % p;
            int sh = dr - db;
            for (int i = 0; i <= db; ++i) r[sh + i] = (r[sh + i] + p - c * b[i] % p) % p;
            while (dr >= 0 && r[dr] == 0) --dr;
        }
        for (int i = 0; i <= db; ++i) a[i] = b[i];
        da = db;
        for (int i = 0; i <= dr; ++i) b[i] = r[i];
        db = dr;
    }
    return da == 0;
}

static int deriv_status_f3(const vector<int> &f0, int n, bool &is_sf, bool &is_gen) {
    int Mmax = (n % 3 == 0) ? (n - 2) : (n - 1);
    int df[40] = {0}, ddf[40] = {0};
    int dg = -1, ddg = -1;
    for (int i = 1; i <= n; ++i) {
        df[i - 1] = (i * f0[i]) % 3;
        if (df[i - 1]) dg = i - 1;
    }
    if (dg < 0) { is_sf = false; is_gen = false; return -1; }
    if (dg == 0) { is_sf = true; is_gen = (dg == Mmax); return dg; }
    for (int i = 1; i <= dg; ++i) {
        ddf[i - 1] = (i * df[i]) % 3;
        if (ddf[i - 1]) ddg = i - 1;
    }
    is_sf = (ddg >= 0) && gcd_is_one_mod_p(df, dg, ddf, ddg, 3);
    is_gen = is_sf && (dg == Mmax) && gcd_is_one_mod_p(f0.data(), n, df, dg, 3);
    return dg;
}

// Fast exact mu(f) over F_3 via Pellet's formula (using Res(f, f') without reducing deg f).
static int mobius_f3(const int *f_in, int n) {
    int f[40], g[40];
    int dg = -1;
    for (int i = 0; i <= n; ++i) f[i] = f_in[i];
    for (int i = 1; i <= n; ++i) {
        g[i - 1] = (i * f[i]) % 3;
        if (g[i - 1]) dg = i - 1;
    }
    if (dg < 0) return 0;
    if (dg == 0) {
        int sgn_disc = ((n * (n - 1) / 2) & 1) ? 2 : 1;
        int lc_pow = ((n & 1) && g[0] == 2) ? 2 : 1;
        int disc = (sgn_disc * lc_pow) % 3;
        int chi = (disc == 1) ? 1 : -1;
        return (n & 1) ? -chi : chi;
    }
    int res = 1;
    int *a = f, *b = g;
    int da = n, db = dg;
    while (da > 0 && db > 0) {
        if (da < db) {
            swap(a, b); swap(da, db);
            if ((da & 1) && (db & 1)) res = (3 - res) % 3;
        }
        int lc_b = b[db];
        int r[40];
        for (int i = 0; i <= da; ++i) r[i] = a[i];
        int dr = da;
        while (dr >= db) {
            int c = (r[dr] * lc_b) % 3;
            int sh = dr - db;
            for (int i = 0; i <= db; ++i) r[sh + i] = (r[sh + i] + 3 - c * b[i] % 3) % 3;
            while (dr >= 0 && r[dr] == 0) --dr;
        }
        if (dr < 0) return 0;
        if ((da - dr) & 1) res = (res * lc_b) % 3;
        if ((da & 1) && (db & 1)) res = (3 - res) % 3;
        for (int i = 0; i <= dr; ++i) a[i] = r[i];
        da = dr;
        swap(a, b); swap(da, db);
    }
    if (db == 0) { if (da & 1) res = (res * b[0]) % 3; }
    else if (da == 0) { if (db & 1) res = (res * a[0]) % 3; }
    if (res == 0) return 0;
    int sgn_disc = ((n * (n - 1) / 2) & 1) ? 2 : 1;
    int disc = (res * sgn_disc) % 3;
    int chi = (disc == 1) ? 1 : -1;
    return (n & 1) ? -chi : chi;
}

static int64_t eval_S1_f3_vec(const vector<int> &f0, int n) {
    int d = (n + 2) / 3;
    int ng = pow_int(3, d);
    int buf[40];
    int64_t S = 0;
    for (int gi = 0; gi < ng; ++gi) {
        for (int i = 0; i <= n; ++i) buf[i] = f0[i];
        int t = gi;
        for (int j = 0; j < d; ++j) {
            buf[3 * j] = (buf[3 * j] + (t % 3)) % 3;
            t /= 3;
        }
        S += mobius_f3(buf, n);
    }
    return S;
}

// Sign-exact evaluation of S_1(f_0 / F_{3^m}) = (-1)^n sum chi_{2, 3^m}(disc(f_0 + g^3))
// Uses Res(f, f') = lc(f')^n * (-1)^{n * dg} * Res(dfm, f mod dfm), sign-invariant in deg(f mod dfm).
static int64_t eval_Sm_gf3_Q(const GF3 &F, const vector<int> &f0, const vector<int> &Q, int n) {
    int d = (n + 2) / 3;
    int dg = (int)Q.size() - 1;
    while (dg >= 0 && Q[dg] == 0) --dg;
    if (dg < 0) return 0;
    int lc = Q[dg], inv_lc = F.inv_t[lc];
    int dfm[24];
    for (int i = 0; i <= dg; ++i) dfm[i] = F.mul_t[Q[i]][inv_lc];
    int sign_disc = ((((n * (n - 1) / 2) + n * dg) & 1) ? F.chi2_t[2] : 1);
    int lc_pow = 1;
    for (int i = 0; i < n; ++i) lc_pow = F.mul_t[lc_pow][lc];
    int total_sign = sign_disc * F.chi2_t[lc_pow] * ((n & 1) ? -1 : 1);
    if (dg == 0) {
        int64_t tot = 1;
        for (int j = 0; j < d; ++j) tot *= F.q;
        return tot * total_sign;
    }
    int f_red[8][24] = {{0}};
    auto red = [&](vector<int> p, int out[24]) {
        int dp = (int)p.size() - 1;
        while (dp >= dg) {
            int c = p[dp]; int sh = dp - dg;
            for (int i = 0; i <= dg; ++i) p[sh + i] = F.sub_t[p[sh + i]][F.mul_t[c][dfm[i]]];
            while (dp >= 0 && p[dp] == 0) --dp;
        }
        for (int i = 0; i < dg; ++i) out[i] = (i <= dp) ? p[i] : 0;
    };
    red(f0, f_red[0]);
    for (int j = 0; j < d; ++j) {
        vector<int> tj(3 * j + 1, 0); tj[3 * j] = 1;
        red(tj, f_red[j + 1]);
    }
    int q = F.q;
    int64_t S = 0;
    int a_buf[24], g_buf[24];
    auto go = [&](auto &&self, int lvl, const int cur[24]) -> void {
        if (lvl == 0) {
            for (int u0 = 0; u0 < q; ++u0) {
                for (int i = 0; i < dg; ++i) { a_buf[i] = cur[i]; g_buf[i] = dfm[i]; }
                g_buf[dg] = 1;
                a_buf[0] = F.add_t[a_buf[0]][u0];
                S += F.chi2_t[res_gf3(F, g_buf, dg, a_buf, dg - 1)];
            }
            return;
        }
        int nxt[24];
        for (int uv = 0; uv < q; ++uv) {
            for (int i = 0; i < dg; ++i)
                nxt[i] = F.add_t[cur[i]][F.mul_t[f_red[lvl + 1][i]][uv]];
            self(self, lvl - 1, nxt);
        }
    };
    go(go, d - 1, f_red[0]);
    return S * total_sign;
}

static int64_t eval_Sm_gf3(const GF3 &F, const vector<int> &f0, int n) {
    vector<int> df(n, 0);
    for (int i = 1; i <= n; ++i) {
        int c = i % 3;
        df[i - 1] = (c == 0) ? 0 : (c == 1 ? f0[i] : F.sub_t[0][f0[i]]);
    }
    return eval_Sm_gf3_Q(F, f0, df, n);
}

static string vec_to_json(const vector<int> &v) {
    ostringstream os;
    os << "[";
    for (size_t i = 0; i < v.size(); ++i) os << (i ? "," : "") << v[i];
    os << "]";
    return os.str();
}

static string vec64_to_json(const vector<int64_t> &v) {
    ostringstream os;
    os << "[";
    for (size_t i = 0; i < v.size(); ++i) os << (i ? "," : "") << v[i];
    os << "]";
    return os.str();
}

static string hist_to_json(const map<int, int> &h) {
    ostringstream os;
    os << "{";
    bool first = true;
    for (auto &kv : h) {
        if (!first) os << ",";
        first = false;
        string key = (kv.first < 0) ? "inf" : to_string(kv.first);
        os << "\"" << key << "\":" << kv.second;
    }
    os << "}";
    return os.str();
}

static int modpow(int a, int e, int p) {
    int r = 1; a %= p;
    while (e) { if (e & 1) r = r * a % p; a = a * a % p; e >>= 1; }
    return r;
}

static int res_mod_p(int *a, int da, int *b, int db, int p) {
    while (da >= 0 && a[da] == 0) --da;
    while (db >= 0 && b[db] == 0) --db;
    if (da < 0 || db < 0) return 0;
    int res = 1;
    while (da > 0 && db > 0) {
        if (da < db) {
            swap(a, b); swap(da, db);
            if ((da & 1) && (db & 1)) res = (p - res) % p;
        }
        int inv_lc = modpow(b[db], p - 2, p);
        int r[32];
        for (int i = 0; i <= da; ++i) r[i] = a[i];
        int dr = da;
        while (dr >= db) {
            int c = r[dr] * inv_lc % p;
            int sh = dr - db;
            for (int i = 0; i <= db; ++i) r[sh + i] = (r[sh + i] + p - c * b[i] % p) % p;
            while (dr >= 0 && r[dr] == 0) --dr;
        }
        if (dr < 0) return 0;
        res = res * modpow(b[db], da - dr, p) % p;
        if ((da & 1) && (db & 1)) res = (p - res) % p;
        for (int i = 0; i <= dr; ++i) a[i] = r[i];
        da = dr;
        swap(a, b); swap(da, db);
    }
    if (db == 0) res = res * modpow(b[0], da, p) % p;
    else if (da == 0) res = res * modpow(a[0], db, p) % p;
    return res;
}

static int eval_S1_omega_modp(const vector<int> &f0, int n, int p, int j) {
    int d = (n + p - 1) / p;
    int df[32] = {0}, dg = -1;
    for (int i = 1; i <= n; ++i) {
        df[i - 1] = (i * f0[i]) % p;
        if (df[i - 1]) dg = i - 1;
    }
    if (dg < 0) return 0;
    int lc = df[dg], inv_lc = modpow(lc, p - 2, p);
    int dfm[32];
    for (int i = 0; i <= dg; ++i) dfm[i] = df[i] * inv_lc % p;
    int sgn_disc = ((n * (n - 1) / 2) & 1) ? (p - 1) : 1;
    int mult = sgn_disc * modpow(lc, n, p) % p;
    int total_g = pow_int(p, d);
    int sum = 0;
    int f_buf[32], g_buf[32];
    for (int gi = 0; gi < total_g; ++gi) {
        for (int i = 0; i <= n; ++i) f_buf[i] = f0[i];
        int t = gi;
        for (int k = 0; k < d; ++k) {
            f_buf[p * k] = (f_buf[p * k] + (t % p)) % p;
            t /= p;
        }
        for (int i = 0; i <= dg; ++i) g_buf[i] = dfm[i];
        int rv = res_mod_p(f_buf, n, g_buf, dg, p);
        if (rv != 0) sum = (sum + modpow(rv * mult % p, j, p)) % p;
    }
    return sum;
}

static bool is_sf_Mmax_p(const vector<int> &f0, int n, int p) {
    int Mmax = (n % p == 0) ? (n - 2) : (n - 1);
    int df[32] = {0}, ddf[32] = {0}, dg = -1, ddg = -1;
    for (int i = 1; i <= n; ++i) { df[i - 1] = i * f0[i] % p; if (df[i - 1]) dg = i - 1; }
    if (dg != Mmax) return false;
    for (int i = 1; i <= dg; ++i) { ddf[i - 1] = i * df[i] % p; if (ddf[i - 1]) ddg = i - 1; }
    return (ddg >= 0) && gcd_is_one_mod_p(df, dg, ddf, ddg, p);
}

static vector<int64_t> newton_P(const vector<int64_t> &S, int n, int d) {
    int sgn = ((n + d) & 1) ? -1 : 1;
    int K = (int)S.size();
    vector<int64_t> tr(K + 1, 0), c(K + 1, 0);
    for (int m = 1; m <= K; ++m) tr[m] = sgn * S[m - 1];
    c[0] = 1;
    for (int k = 1; k <= K; ++k) {
        __int128 acc = 0;
        for (int j = 1; j <= k; ++j) acc -= (__int128)tr[j] * c[k - j];
        if (acc % k != 0) { cerr << "Non-integral Newton coeff!\n"; exit(2); }
        c[k] = (int64_t)(acc / k);
    }
    return c;
}

static vector<pair<int, int>> np_slopes(const vector<int64_t> &c, int deg) {
    vector<pair<int, int>> pts;
    for (int i = 0; i <= deg; ++i) if (c[i] != 0) pts.push_back({i, vp_int(c[i], 3)});
    vector<pair<int, int>> hull;
    for (auto &pt : pts) {
        while (hull.size() >= 2) {
            auto &a = hull[hull.size() - 2];
            auto &b = hull.back();
            if ((b.second - a.second) * (pt.first - b.first) >= (pt.second - b.second) * (b.first - a.first))
                hull.pop_back();
            else break;
        }
        hull.push_back(pt);
    }
    vector<pair<int, int>> slopes;
    for (size_t i = 0; i + 1 < hull.size(); ++i)
        slopes.push_back({hull[i + 1].second - hull[i].second, hull[i + 1].first - hull[i].first});
    return slopes;
}

int main() {
    GF3 F[7];
    F[1].init(1, {0, 1});
    F[2].init(2, {1, 0, 1});
    F[3].init(3, {1, 2, 0, 1});
    F[4].init(4, {2, 1, 0, 0, 1});
    F[5].init(5, {1, 2, 0, 0, 0, 1});
    F[6].init(6, {2, 1, 0, 0, 0, 0, 1});

    cout << "{";

    // =========================================================================
    // 1A. Exhaustive F_3[T] S_1 sweep, n = 2..13
    // =========================================================================
    cout << "\"f3_S1_exhaustive\":[";
    for (int n = 2; n <= 13; ++n) {
        int d = (n + 2) / 3;
        int Mmax = (n % 3 == 0) ? (n - 2) : (n - 1);
        vector<int> free_pos;
        for (int k = 1; k < n; ++k) if (k % 3 != 0) free_pos.push_back(k);
        int n_free = (int)free_pos.size();
        int n_cosets = pow_int(3, n_free);
        int n_g = pow_int(3, d);
        uint32_t total = (uint32_t)pow_int(3, n);
        vector<int8_t> mu(total);
        int buf[40] = {0};
        for (uint32_t c = 0; c < total; ++c) {
            uint32_t x = c;
            for (int i = 0; i < n; ++i) { buf[i] = x % 3; x /= 3; }
            buf[n] = 1;
            mu[c] = (int8_t)mobius_f3(buf, n);
        }
        vector<int> p3(n + 1, 1);
        for (int i = 1; i <= n; ++i) p3[i] = p3[i - 1] * 3;
        vector<uint32_t> g_off(n_g);
        for (int gi = 0; gi < n_g; ++gi) {
            uint32_t off = 0; int t = gi;
            for (int j = 0; j < d; ++j) { off += (t % 3) * (uint32_t)p3[3 * j]; t /= 3; }
            g_off[gi] = off;
        }
        int min_v = 999, min_v_sf = 999, min_v_gen = 999;
        int64_t wit_S = 0, wit_sf_S = 0, wit_gen_S = 0, max_abs_S = 0;
        vector<int> wit_f0, wit_sf_f0, wit_gen_f0, max_f0;
        int nz = 0, sf_cnt = 0, gen_cnt = 0;
        map<int, int> h_all, h_sf, h_gen;
        for (int ci = 0; ci < n_cosets; ++ci) {
            uint32_t base = 0; int t = ci;
            vector<int> f0(n + 1, 0); f0[n] = 1;
            for (int i = 0; i < n_free; ++i) {
                int dig = t % 3; t /= 3;
                f0[free_pos[i]] = dig;
                base += dig * (uint32_t)p3[free_pos[i]];
            }
            int64_t S = 0;
            for (int gi = 0; gi < n_g; ++gi) S += mu[base + g_off[gi]];
            if (S != 0) ++nz;
            if (llabs(S) > max_abs_S) { max_abs_S = llabs(S); max_f0 = f0; }
            int vv = vp_int(S, 3);
            int key = (vv < 0) ? -1 : vv;
            h_all[key]++;
            if (vv >= 0 && vv < min_v) { min_v = vv; wit_S = S; wit_f0 = f0; }
            bool is_sf = false, is_gen = false;
            deriv_status_f3(f0, n, is_sf, is_gen);
            if (is_sf) {
                sf_cnt++; h_sf[key]++;
                if (vv >= 0 && vv < min_v_sf) { min_v_sf = vv; wit_sf_S = S; wit_sf_f0 = f0; }
            }
            if (is_gen) {
                gen_cnt++; h_gen[key]++;
                if (vv >= 0 && vv < min_v_gen) { min_v_gen = vv; wit_gen_S = S; wit_gen_f0 = f0; }
            }
        }
        if (n > 2) cout << ",";
        cout << "{\"n\":" << n << ",\"d\":" << d << ",\"M_max\":" << Mmax
             << ",\"cosets\":" << n_cosets << ",\"nonzero\":" << nz
             << ",\"sf_cosets\":" << sf_cnt << ",\"generic_cosets\":" << gen_cnt
             << ",\"min_v3_all\":" << (min_v == 999 ? -1 : min_v)
             << ",\"min_v3_sf\":" << (min_v_sf == 999 ? -1 : min_v_sf)
             << ",\"min_v3_generic\":" << (min_v_gen == 999 ? -1 : min_v_gen)
             << ",\"witness_S1\":" << wit_S << ",\"witness_f0\":" << vec_to_json(wit_f0)
             << ",\"witness_gen_S1\":" << wit_gen_S << ",\"witness_gen_f0\":" << vec_to_json(wit_gen_f0)
             << ",\"max_abs_S1\":" << max_abs_S
             << ",\"ax_katz_naive\":" << max(0, (d + 1 + Mmax - 1) / Mmax - 1)
             << ",\"stickelberger_bound\":" << (2 * d > Mmax ? (2 * d - Mmax + 2 * Mmax - 1) / (2 * Mmax) : 0)
             << ",\"hist_all\":" << hist_to_json(h_all)
             << ",\"hist_sf\":" << hist_to_json(h_sf)
             << ",\"hist_generic\":" << hist_to_json(h_gen)
             << "}";
    }
    cout << "],";

    // =========================================================================
    // 1B. High-degree F_3[T] S_1 sweep, n = 14..24
    // =========================================================================
    mt19937 rng_hi(202606);
    cout << "\"f3_S1_high_degree\":[";
    for (int n = 14; n <= 24; ++n) {
        int d = (n + 2) / 3;
        int Mmax = (n % 3 == 0) ? (n - 2) : (n - 1);
        vector<int> fa(n + 1, 0), fb(n + 1, 0), fc(n + 1, 0);
        fa[n] = 1; fa[2] = 1;
        fb[n] = 1; fb[2] = 1; fb[1] = 1;
        fc[n] = 1; fc[1] = 1;
        int64_t Sa = eval_S1_f3_vec(fa, n);
        int64_t Sb = eval_S1_f3_vec(fb, n);
        int64_t Sc = eval_S1_f3_vec(fc, n);
        int samples = (n <= 15) ? 60 : (n <= 18 ? 25 : 8);
        int min_v = 999, min_v_gen = 999;
        int64_t wit_S = 0, wit_gen_S = 0;
        vector<int> wit_f0, wit_gen_f0;
        map<int, int> h_rand;
        for (int s = 0; s < samples; ++s) {
            vector<int> f0(n + 1, 0); f0[n] = 1;
            for (int k = 1; k < n; ++k) if (k % 3 != 0) f0[k] = rng_hi() % 3;
            int64_t S = eval_S1_f3_vec(f0, n);
            int vv = vp_int(S, 3);
            h_rand[(vv < 0) ? -1 : vv]++;
            if (vv >= 0 && vv < min_v) { min_v = vv; wit_S = S; wit_f0 = f0; }
            bool is_sf = false, is_gen = false;
            deriv_status_f3(f0, n, is_sf, is_gen);
            if (is_gen && vv >= 0 && vv < min_v_gen) { min_v_gen = vv; wit_gen_S = S; wit_gen_f0 = f0; }
        }
        if (n > 14) cout << ",";
        cout << "{\"n\":" << n << ",\"d\":" << d << ",\"M_max\":" << Mmax
             << ",\"S1_Tn_plus_T2\":" << Sa << ",\"v3_Tn_plus_T2\":" << vp_int(Sa, 3)
             << ",\"S1_Tn_plus_T2_plus_T\":" << Sb << ",\"v3_Tn_plus_T2_plus_T\":" << vp_int(Sb, 3)
             << ",\"S1_Tn_plus_T\":" << Sc << ",\"v3_Tn_plus_T\":" << vp_int(Sc, 3)
             << ",\"random_samples\":" << samples
             << ",\"rand_min_v3\":" << (min_v == 999 ? -1 : min_v)
             << ",\"rand_min_v3_generic\":" << (min_v_gen == 999 ? -1 : min_v_gen)
             << ",\"wit_S1\":" << wit_S << ",\"wit_f0\":" << vec_to_json(wit_f0)
             << ",\"wit_gen_S1\":" << wit_gen_S << ",\"wit_gen_f0\":" << vec_to_json(wit_gen_f0)
             << ",\"hist_rand\":" << hist_to_json(h_rand)
             << "}";
    }
    cout << "],";

    // =========================================================================
    // 1C. Exact S_1, S_2, S_3 over F_3[T] (n=2..14) + genuine F_{27,81,243} + control
    // =========================================================================
    cout << "\"f3_S123_valuations\":[";
    mt19937 rng_s23(333777);
    for (int n = 2; n <= 14; ++n) {
        int d = (n + 2) / 3;
        vector<int> free_pos;
        for (int k = 1; k < n; ++k) if (k % 3 != 0) free_pos.push_back(k);
        int total_cosets = (n <= 9) ? pow_int(3, (int)free_pos.size()) : 0;
        bool exh12 = (n <= 9);
        bool exh3 = (n <= 8);
        int lim12 = exh12 ? total_cosets : (n <= 12 ? 40 : 2);
        int lim3 = exh3 ? total_cosets : (n == 9 ? 80 : (n <= 12 ? 20 : 2));
        map<int, int> h1, h2, h3;
        int min1 = 999, min2 = 999, min3 = 999;
        int64_t wit2 = 0, wit3 = 0;
        vector<vector<int>> s3_f0s;
        for (int ci = 0; ci < lim12; ++ci) {
            vector<int> f0(n + 1, 0); f0[n] = 1;
            if (exh12) {
                int t = ci;
                for (int idx : free_pos) { f0[idx] = t % 3; t /= 3; }
            } else {
                for (int idx : free_pos) f0[idx] = rng_s23() % 3;
            }
            int64_t s1 = eval_Sm_gf3(F[1], f0, n);
            int64_t s1_chk = (n <= 14) ? eval_S1_f3_vec(f0, n) : s1;
            if (s1 != s1_chk) { cerr << "S1 mismatch n=" << n << "!\n"; return 3; }
            int64_t s2 = eval_Sm_gf3(F[2], f0, n);
            int v1 = vp_int(s1, 3), v2 = vp_int(s2, 3);
            h1[(v1 < 0) ? -1 : v1]++;
            h2[(v2 < 0) ? -1 : v2]++;
            if (v1 >= 0 && v1 < min1) min1 = v1;
            if (v2 >= 0 && v2 < min2) { min2 = v2; wit2 = s2; }
            if (ci < lim3) {
                s3_f0s.push_back(f0);
            }
        }
        {
            vector<int64_t> s3_vals(s3_f0s.size(), 0);
            if (n >= 10) {
                vector<thread> ths;
                for (size_t i = 0; i < s3_f0s.size(); ++i)
                    ths.emplace_back([&, i]() { s3_vals[i] = eval_Sm_gf3(F[3], s3_f0s[i], n); });
                for (auto &th : ths) th.join();
            } else {
                for (size_t i = 0; i < s3_f0s.size(); ++i) s3_vals[i] = eval_Sm_gf3(F[3], s3_f0s[i], n);
            }
            for (int64_t s3 : s3_vals) {
                int v3 = vp_int(s3, 3);
                h3[(v3 < 0) ? -1 : v3]++;
                if (v3 >= 0 && v3 < min3) { min3 = v3; wit3 = s3; }
            }
        }
        if (n > 2) cout << ",";
        cout << "{\"n\":" << n << ",\"d\":" << d
             << ",\"exhaustive_S12\":" << (exh12 ? "true" : "false")
             << ",\"exhaustive_S3\":" << (exh3 ? "true" : "false")
             << ",\"samples_S12\":" << lim12 << ",\"samples_S3\":" << lim3
             << ",\"min_v3_S1\":" << (min1 == 999 ? -1 : min1)
             << ",\"min_v3_S2\":" << (min2 == 999 ? -1 : min2) << ",\"wit_S2\":" << wit2
             << ",\"min_v3_S3\":" << (min3 == 999 ? -1 : min3) << ",\"wit_S3\":" << wit3
             << ",\"hist_S1\":" << hist_to_json(h1)
             << ",\"hist_S2\":" << hist_to_json(h2)
             << ",\"hist_S3\":" << hist_to_json(h3)
             << "}";
    }
    cout << "],";

    // Control Q not in im(d/dT) at n=11 (d=4, M=10)
    map<int, int> h_ctrl_all, h_ctrl_s1div3;
    for (int t = 0; t < 20; ++t) {
        vector<int> f0(12, 0); f0[11] = 1;
        for (int k = 1; k < 11; ++k) if (k % 3 != 0) f0[k] = rng_s23() % 3;
        vector<int> Q(11, 0); Q[10] = 1;
        for (int k = 0; k < 10; ++k) Q[k] = rng_s23() % 3;
        if (Q[2] == 0 && Q[5] == 0 && Q[8] == 0) continue;
        int64_t s1 = eval_Sm_gf3_Q(F[1], f0, Q, 11);
        int64_t s3 = eval_Sm_gf3_Q(F[3], f0, Q, 11);
        int v3 = vp_int(s3, 3);
        h_ctrl_all[(v3 < 0) ? -1 : v3]++;
        if (s1 % 3 == 0) h_ctrl_s1div3[(v3 < 0) ? -1 : v3]++;
    }
    cout << "\"ctrl_non_im_deriv_n11\":{\"hist_all\":" << hist_to_json(h_ctrl_all)
         << ",\"hist_S1_div3\":" << hist_to_json(h_ctrl_s1div3) << "},";

    // Genuine extension cosets f_0 in F_{3^r}[T] confirming Theorems 3 & 4
    cout << "\"genuine_ext_f3\":[";
    struct ExtJob { int n, r, trials; };
    vector<ExtJob> ejobs = {
        {5, 3, 25}, {6, 3, 25}, {7, 3, 20}, {8, 3, 20}, {9, 3, 20},
        {10, 3, 12}, {11, 3, 12}, {12, 3, 12}, {14, 3, 2},
        {5, 4, 15}, {6, 4, 15}, {7, 4, 10}, {8, 4, 8},
        {5, 5, 5}, {6, 5, 5}, {8, 5, 2}
    };
    vector<vector<vector<int>>> ej_polys(ejobs.size());
    vector<vector<int64_t>> ej_vals(ejobs.size());
    for (size_t ji = 0; ji < ejobs.size(); ++ji) {
        auto ej = ejobs[ji];
        ej_polys[ji].resize(ej.trials);
        ej_vals[ji].resize(ej.trials, 0);
        for (int t = 0; t < ej.trials; ++t) {
            vector<int> fg(ej.n + 1, 0); fg[ej.n] = 1;
            for (int k = 1; k < ej.n; ++k) if (k % 3 != 0) fg[k] = rng_s23() % F[ej.r].q;
            ej_polys[ji][t] = move(fg);
        }
    }
    {
        vector<thread> ths;
        for (size_t ji = 0; ji < ejobs.size(); ++ji) {
            ths.emplace_back([&, ji]() {
                auto ej = ejobs[ji];
                for (int t = 0; t < ej.trials; ++t)
                    ej_vals[ji][t] = eval_Sm_gf3(F[ej.r], ej_polys[ji][t], ej.n);
            });
        }
        for (auto &th : ths) th.join();
    }
    for (size_t ji = 0; ji < ejobs.size(); ++ji) {
        auto ej = ejobs[ji];
        map<int, int> hh;
        int minv = 999; int64_t ex = 0;
        for (int t = 0; t < ej.trials; ++t) {
            int64_t s = ej_vals[ji][t];
            int v = vp_int(s, 3);
            hh[(v < 0) ? -1 : v]++;
            if (v >= 0 && v < minv) { minv = v; ex = s; }
        }
        if (ji) cout << ",";
        cout << "{\"n\":" << ej.n << ",\"r\":" << ej.r << ",\"trials\":" << ej.trials
             << ",\"min_v3\":" << (minv == 999 ? -1 : minv) << ",\"wit_S\":" << ex
             << ",\"hist\":" << hist_to_json(hh) << "}";
    }
    cout << "],";

    // n=5 base-field S_6 check (confirming v_3(S_6) = 3 from 2 c_2^3)
    vector<int> f5_b = {0, 1, 0, 0, 1, 1};
    int64_t s6_n5 = eval_Sm_gf3(F[6], f5_b, 5);
    cout << "\"n5_S6_check\":{\"f0\":" << vec_to_json(f5_b) << ",\"S6\":" << s6_n5 << ",\"v3\":" << vp_int(s6_n5, 3) << "},";

    // =========================================================================
    // 1D. Exact Frobenius characteristic polynomials P_{f_0}(T) for n=4, 5, 6, 7
    // =========================================================================
    cout << "\"frobenius_polys\":{";
    // n=4 (d=2, M=3, B=1)
    cout << "\"n4\":[";
    for (int i = 0; i < 2; ++i) {
        int a2 = i + 1;
        vector<int> f0 = {0, 0, a2, 0, 1};
        vector<int64_t> S;
        for (int m = 1; m <= 5; ++m) S.push_back(eval_Sm_gf3(F[m], f0, 4));
        auto c = newton_P(S, 4, 2);
        auto sl = np_slopes(c, 1);
        if (i) cout << ",";
        cout << "{\"f0\":" << vec_to_json(f0) << ",\"S1_5\":" << vec64_to_json(S)
             << ",\"P_coeffs\":" << vec64_to_json(c) << ",\"slopes\":[";
        for (size_t k = 0; k < sl.size(); ++k) cout << (k ? "," : "") << "[" << sl[k].first << "," << sl[k].second << "]";
        cout << "]}";
    }
    cout << "],";
    // n=5 (d=2, M=4, SF deriv)
    map<vector<int64_t>, pair<vector<int>, vector<int64_t>>> seen5;
    for (int a4 : {1, 2}) for (int a2 = 0; a2 < 3; ++a2) for (int a1 = 0; a1 < 3; ++a1) {
        vector<int> f0 = {0, a1, a2, 0, a4, 1};
        bool sf = false, gen = false;
        if (deriv_status_f3(f0, 5, sf, gen) != 4 || !sf) continue;
        vector<int64_t> S;
        for (int m = 1; m <= 5; ++m) S.push_back(eval_Sm_gf3(F[m], f0, 5));
        auto c = newton_P(S, 5, 2);
        if (!seen5.count(c)) seen5[c] = {f0, S};
    }
    cout << "\"n5\":[";
    bool first5 = true;
    for (auto &kv : seen5) {
        if (!first5) cout << ",";
        first5 = false;
        int deg = 5; while (deg > 0 && kv.first[deg] == 0) --deg;
        auto sl = np_slopes(kv.first, deg);
        bool sf = false, gen = false;
        deriv_status_f3(kv.second.first, 5, sf, gen);
        cout << "{\"f0\":" << vec_to_json(kv.second.first) << ",\"generic\":" << (gen ? "true" : "false")
             << ",\"S1_5\":" << vec64_to_json(kv.second.second)
             << ",\"deg\":" << deg << ",\"P_coeffs\":" << vec64_to_json(vector<int64_t>(kv.first.begin(), kv.first.begin() + deg + 1))
             << ",\"check_zero_tail\":" << vec64_to_json(vector<int64_t>(kv.first.begin() + deg + 1, kv.first.end()))
             << ",\"slopes\":[";
        for (size_t k = 0; k < sl.size(); ++k) cout << (k ? "," : "") << "[" << sl[k].first << "," << sl[k].second << "]";
        cout << "]}";
    }
    cout << "],";
    // n=6 (d=2, M=4, SF deriv)
    map<vector<int64_t>, pair<vector<int>, vector<int64_t>>> seen6;
    for (int a5 : {1, 2}) for (int a4 = 0; a4 < 3; ++a4) for (int a2 = 0; a2 < 3; ++a2) for (int a1 = 0; a1 < 3; ++a1) {
        vector<int> f0 = {0, a1, a2, 0, a4, a5, 1};
        bool sf = false, gen = false;
        if (deriv_status_f3(f0, 6, sf, gen) != 4 || !sf) continue;
        vector<int64_t> S;
        for (int m = 1; m <= 5; ++m) S.push_back(eval_Sm_gf3(F[m], f0, 6));
        auto c = newton_P(S, 6, 2);
        if (!seen6.count(c)) seen6[c] = {f0, S};
    }
    cout << "\"n6\":[";
    bool first6 = true;
    for (auto &kv : seen6) {
        if (!first6) cout << ",";
        first6 = false;
        int deg = 5; while (deg > 0 && kv.first[deg] == 0) --deg;
        auto sl = np_slopes(kv.first, deg);
        bool sf = false, gen = false;
        deriv_status_f3(kv.second.first, 6, sf, gen);
        cout << "{\"f0\":" << vec_to_json(kv.second.first) << ",\"generic\":" << (gen ? "true" : "false")
             << ",\"S1_5\":" << vec64_to_json(kv.second.second)
             << ",\"deg\":" << deg << ",\"P_coeffs\":" << vec64_to_json(vector<int64_t>(kv.first.begin(), kv.first.begin() + deg + 1))
             << ",\"check_zero_tail\":" << vec64_to_json(vector<int64_t>(kv.first.begin() + deg + 1, kv.first.end()))
             << ",\"slopes\":[";
        for (size_t k = 0; k < sl.size(); ++k) cout << (k ? "," : "") << "[" << sl[k].first << "," << sl[k].second << "]";
        cout << "]}";
    }
    cout << "],";
    // n=7 (d=3, M=6, SF deriv, all distinct (S1..S4) classes with S1..S5 and c0..c5)
    map<vector<int64_t>, vector<int>> seen7;
    for (int a5 = 0; a5 < 3; ++a5) for (int a4 = 0; a4 < 3; ++a4) for (int a2 = 0; a2 < 3; ++a2) for (int a1 = 0; a1 < 3; ++a1) {
        vector<int> f0 = {0, a1, a2, 0, a4, a5, 0, 1};
        bool sf = false, gen = false;
        if (deriv_status_f3(f0, 7, sf, gen) != 6 || !sf) continue;
        vector<int64_t> S;
        for (int m = 1; m <= 4; ++m) S.push_back(eval_Sm_gf3(F[m], f0, 7));
        if (!seen7.count(S)) seen7[S] = f0;
    }
    vector<pair<vector<int64_t>, vector<int>>> n7_items(seen7.begin(), seen7.end());
    vector<int64_t> n7_s5(n7_items.size(), 0);
    {
        vector<thread> ths;
        for (size_t i = 0; i < n7_items.size(); ++i) {
            ths.emplace_back([&, i]() {
                n7_s5[i] = eval_Sm_gf3(F[5], n7_items[i].second, 7);
            });
        }
        for (auto &th : ths) th.join();
    }
    cout << "\"n7\":[";
    for (size_t i = 0; i < n7_items.size(); ++i) {
        if (i) cout << ",";
        vector<int64_t> S = n7_items[i].first;
        S.push_back(n7_s5[i]);
        auto c = newton_P(S, 7, 3);
        vector<int> vc;
        for (int k = 0; k <= 5; ++k) vc.push_back(vp_int(c[k], 3));
        bool sf = false, gen = false;
        deriv_status_f3(n7_items[i].second, 7, sf, gen);
        cout << "{\"f0\":" << vec_to_json(n7_items[i].second) << ",\"generic\":" << (gen ? "true" : "false")
             << ",\"S1_5\":" << vec64_to_json(S)
             << ",\"c0_5\":" << vec64_to_json(c)
             << ",\"v3_c0_5\":" << vec_to_json(vc) << "}";
    }
    cout << "]},";

    // =========================================================================
    // 2B. Higher Teichmuller twist sweep: p in {5, 7, 11}, n=2..12, j=1..p-2
    // =========================================================================
    mt19937 rng_q2(202611);
    cout << "\"teichmuller_sweep\":[";
    bool first_p = true;
    for (int p : {5, 7, 11}) {
        if (!first_p) cout << ",";
        first_p = false;
        cout << "{\"p\":" << p << ",\"rows\":[";
        for (int n = 2; n <= 12; ++n) {
            int d = (n + p - 1) / p;
            int Mmax = (n % p == 0) ? (n - 2) : (n - 1);
            int thresh = (p - 1) * d;
            vector<int> free_pos;
            for (int k = 1; k < n; ++k) if (k % p != 0) free_pos.push_back(k);
            int64_t total_cosets = 1;
            bool exh = true;
            for (size_t i = 0; i < free_pos.size(); ++i) {
                if (total_cosets > 500) { exh = false; break; }
                total_cosets *= p;
            }
            if (total_cosets > 500) exh = false;
            int trials = exh ? (int)total_cosets : 80;
            vector<int> nz(p - 1, 0), nz_sf(p - 1, 0), wit_val(p - 1, 0);
            vector<vector<int>> wit_f0(p - 1);
            int sf_cnt = 0;
            for (int ci = 0; ci < trials; ++ci) {
                vector<int> f0(n + 1, 0); f0[n] = 1;
                if (exh) {
                    int t = ci;
                    for (int idx : free_pos) { f0[idx] = t % p; t /= p; }
                } else {
                    for (int idx : free_pos) f0[idx] = rng_q2() % p;
                }
                bool sf = is_sf_Mmax_p(f0, n, p);
                if (sf) sf_cnt++;
                for (int j = 1; j <= p - 2; ++j) {
                    int s = eval_S1_omega_modp(f0, n, p, j);
                    if (s != 0) {
                        nz[j]++;
                        if (sf) nz_sf[j]++;
                        if (wit_f0[j].empty()) { wit_f0[j] = f0; wit_val[j] = s; }
                    }
                }
            }
            if (n > 2) cout << ",";
            cout << "{\"n\":" << n << ",\"d\":" << d << ",\"M_max\":" << Mmax
                 << ",\"threshold_p_minus_1_d\":" << thresh
                 << ",\"exhaustive\":" << (exh ? "true" : "false")
                 << ",\"trials\":" << trials << ",\"sf_trials\":" << sf_cnt
                 << ",\"twists\":[";
            for (int j = 1; j <= p - 2; ++j) {
                string rel = (j * Mmax < thresh) ? "lt" : (j * Mmax == thresh ? "eq" : "gt");
                if (j > 1) cout << ",";
                cout << "{\"j\":" << j << ",\"jM\":" << (j * Mmax) << ",\"rel\":\"" << rel
                     << "\",\"nonzero\":" << nz[j] << ",\"nonzero_sf\":" << nz_sf[j]
                     << ",\"wit_val_mod_p\":" << wit_val[j]
                     << ",\"wit_f0\":" << vec_to_json(wit_f0[j]) << "}";
            }
            cout << "]}";
        }
        cout << "]}";
    }
    cout << "]}";
    return 0;
}
"""


def poly_trim(a, p):
    r = [x % p for x in a]
    while len(r) > 1 and r[-1] == 0:
        r.pop()
    return r


def poly_mul(a, b, p):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x % p:
            for j, y in enumerate(b):
                r[i + j] = (r[i + j] + x * y) % p
    return poly_trim(r, p)


def poly_pow(a, e, p):
    r = [1]
    for _ in range(e):
        r = poly_mul(r, a, p)
    return r


def poly_deriv(f, p):
    return poly_trim([(i * f[i]) % p for i in range(1, len(f))], p)


def res_mod_p(a, b, p):
    a = poly_trim(a, p)
    b = poly_trim(b, p)
    if a == [0] or b == [0]:
        return 0
    res = 1
    while len(a) > 1 and len(b) > 1:
        da, db = len(a) - 1, len(b) - 1
        if da < db:
            a, b = b, a
            if (da * db) % 2:
                res = (p - res) % p
            da, db = db, da
        il = pow(b[-1], p - 2, p)
        r = a[:]
        while len(r) - 1 >= db and r != [0]:
            c = r[-1] * il % p
            sh = len(r) - len(b)
            for k in range(len(b)):
                r[sh + k] = (r[sh + k] - c * b[k]) % p
            r = poly_trim(r, p)
        if r == [0]:
            return 0
        res = res * pow(b[-1], da - (len(r) - 1), p) % p
        if (da * db) % 2:
            res = (p - res) % p
        a, b = b, r
    if len(b) == 1:
        return res * pow(b[0], len(a) - 1, p) % p
    return res * pow(a[0], len(b) - 1, p) % p


def mat_rank_mod_p(mat, p):
    if not mat or not mat[0]:
        return 0
    A = [[x % p for x in row] for row in mat]
    nr, nc = len(A), len(A[0])
    rk = 0
    for c in range(nc):
        piv = next((r for r in range(rk, nr) if A[r][c]), None)
        if piv is None:
            continue
        A[rk], A[piv] = A[piv], A[rk]
        inv = pow(A[rk][c], p - 2, p)
        for j in range(c, nc):
            A[rk][j] = A[rk][j] * inv % p
        for r in range(nr):
            if r != rk and A[r][c]:
                fac = A[r][c]
                for j in range(c, nc):
                    A[r][j] = (A[r][j] - fac * A[rk][j]) % p
        rk += 1
    return rk


def charpoly_det_I_minus_TA(A, p):
    n = len(A)
    vec = [1]
    for k in range(n - 1, -1, -1):
        m = n - k
        a = A[k][k]
        R = [A[k][j] for j in range(k + 1, n)]
        C = [A[i][k] for i in range(k + 1, n)]
        t = [0] * (m + 1)
        t[0] = 1
        t[1] = (-a) % p
        if m >= 2:
            w = C[:]
            for step in range(m - 1):
                dot = sum(R[j] * w[j] for j in range(m - 1)) % p
                t[step + 2] = (-dot) % p
                nw = [0] * (m - 1)
                for i in range(m - 1):
                    nw[i] = sum(A[k + 1 + i][k + 1 + j] * w[j] for j in range(m - 1)) % p
                w = nw
        nvec = [0] * (m + 1)
        for i in range(m + 1):
            s = 0
            for j in range(min(i + 1, m)):
                s = (s + t[i - j] * vec[j]) % p
            nvec[i] = s
        vec = nvec
    while len(vec) > 1 and vec[-1] == 0:
        vec.pop()
    return vec


def check_stickelberger_p3_r3():
    """Exhaustively certify Stickelberger-Cartier vanishing for p=3, r=3, d=1..4 and d=5 survivors."""
    def is_killed_by_thm11(e):
        b = [(2 - x) % 3 for x in e]
        a = [(x - 2 + bi) // 3 for x, bi in zip(e, b)]
        assert all(ai >= 0 for ai in a)
        return sum(a) >= sum(b)

    out = []
    for d, M in [(1, 1), (2, 4), (3, 7), (4, 10), (5, 13)]:
        # m = (0, 0, 0) => s = (1, 1, 1)
        tot0 = 0
        surv0 = []
        if d <= 4:
            triples = [
                (x, y, z)
                for x in range(M + 1)
                for y in range(M + 1)
                for z in range(M + 1)
                if (x + 3 * y + 9 * z) > 0
                and (x + 3 * y + 9 * z) % 26 == 0
                and (y + 3 * z + 9 * x) % 26 == 0
                and (z + 3 * x + 9 * y) % 26 == 0
            ]

            def dfs0(idx, sx, sy, sz, cur):
                nonlocal tot0
                if sx > M or sy > M or sz > M:
                    return
                if idx == d:
                    tot0 += 1
                    e0 = tuple(t[0] for t in cur)
                    e1 = tuple(t[1] for t in cur)
                    e2 = tuple(t[2] for t in cur)
                    if not (is_killed_by_thm11(e0) or is_killed_by_thm11(e1) or is_killed_by_thm11(e2)):
                        surv0.append([list(e0), list(e1), list(e2)])
                    return
                for tr in triples:
                    cur.append(tr)
                    dfs0(idx + 1, sx + tr[0], sy + tr[1], sz + tr[2], cur)
                    cur.pop()

            dfs0(0, 0, 0, 0, [])
            assert len(surv0) == 0

        # m = (1, 0, 0) => s = (0, 1, 4)
        pairs = [
            (e, s)
            for e in range(M + 1)
            for s in range(4 * M + 1)
            if (e + 3 * s) > 0
            and (e + 3 * s) % 26 == 0
            and (9 * e + s) % 26 == 0
            and (3 * e + 9 * s) % 26 == 0
        ]
        tot1 = 0
        surv1 = []

        def dfs1(idx, se, ss, cur):
            nonlocal tot1
            if se > M or ss > 4 * M:
                return
            if idx == d:
                tot1 += 1
                es = tuple(pr[0] for pr in cur)
                if not is_killed_by_thm11(es):
                    surv1.append(list(es))
                return
            for pr in pairs:
                cur.append(pr)
                dfs1(idx + 1, se + pr[0], ss + pr[1], cur)
                cur.pop()

        dfs1(0, 0, 0, [])
        if d <= 4:
            assert len(surv1) == 0
        else:
            assert len(surv1) == 5
        out.append({
            "d": d,
            "M": M,
            "m000_checked": (d <= 4),
            "m000_total": tot0 if d <= 4 else None,
            "m000_survivors": len(surv0) if d <= 4 else None,
            "m100_total": tot1,
            "m100_survivors": len(surv1),
            "m100_survivor_exponents": surv1,
        })
    return out


def check_katz_dwork_and_deriv_equiv():
    """Verify z^{p-2-j} eigenspace isolation and Q^j in im(d/dY) <=> (f0')^j in im(d/dT)."""
    z_checks = []
    for p in [5, 7, 11]:
        rows = []
        for j in range(1, p - 1):
            a0 = p - 2 - j
            trans = []
            for t in range(p):
                deg_z = (p - 1) * (p - 1 - t) + a0
                if deg_z % p == p - 1:
                    b_out = (deg_z - (p - 1)) // p
                    trans.append({"t_power_of_D": t, "b_out": b_out})
            assert trans == [{"t_power_of_D": j, "b_out": a0}]
            # Also check every a = a0 + m*(p-1) with m >= 1 drops strictly
            for m in range(1, 5):
                a = a0 + m * (p - 1)
                for t in range(p):
                    deg_z = (p - 1) * (p - 1 - t) + a
                    if deg_z % p == p - 1:
                        b_out = (deg_z - (p - 1)) // p
                        assert b_out < a
            rows.append({"j": j, "a0": a0, "unique_t_from_a0": j})
        z_checks.append({"p": p, "eigenspaces": rows})

    # Verify Q(Y)^j in im(d/dY) <=> (f0'(T))^j in im(d/dT) (via Q(Y) = c^{-p} sum Y^r B_r(Y)^p)
    rng = random.Random(4242)
    equiv_ok = 0
    for p in [5, 7, 11]:
        for j in [1, 2, 3]:
            for _ in range(12):
                M = rng.randint(2, 2 * p - 1)
                if M % p == p - 1:
                    M -= 1
                df = [0 if k % p == p - 1 else rng.randrange(p) for k in range(M)] + [rng.randrange(1, p)]
                c = df[-1]
                inv_cp = pow(c, p - 2, p)  # c^{-p} == c^{-1} mod p
                # Construct Q(Y) = c^{-p} sum_{r=0}^{p-2} Y^r B_r(Y)^p
                Q = [0] * (M + 1)
                for k, val in enumerate(df):
                    if val:
                        r = k % p
                        t = k // p
                        idx = r + p * t
                        Q[idx] = (Q[idx] + inv_cp * pow(val, p, p)) % p
                df_j = poly_pow(df, j, p)
                Q_j = poly_pow(Q, j, p)
                lhs = all(Q_j[idx] == 0 for idx in range(p - 1, len(Q_j), p))
                rhs = all(df_j[idx] == 0 for idx in range(p - 1, len(df_j), p))
                assert lhs == rhs
                equiv_ok += 1

    return {"z_degree_isolation": z_checks, "deriv_image_equiv_checks": equiv_ok}


def check_cyclotomic_and_psi_matrices():
    """Exact cyclotomic S_1(f0; omega^j) witnesses (p=5,7,11) + full Psi_{D^j}^{(5)} matrices."""
    # Cyclotomic arithmetic helper for Z[zeta_m] (m=4: Z[i]; m=6: Z[zeta_3]; m=10: Z[zeta_5])
    def cyc_add(a, b):
        return [x + y for x, y in zip(a, b)]

    def cyc_mul_z4(a, b):
        return [a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]]

    def cyc_mul_z3(a, b):
        # z^2 = -1 - z
        c0 = a[0] * b[0]
        c1 = a[0] * b[1] + a[1] * b[0]
        c2 = a[1] * b[1]
        return [c0 - c2, c1 - c2]

    def cyc_mul_z5(a, b):
        # z^4 = -1 - z - z^2 - z^3
        raw = [0] * 7
        for i in range(4):
            for j in range(4):
                raw[i + j] += a[i] * b[j]
        out = raw[:4]
        for k in range(4, 7):
            c = raw[k]
            if k == 4:
                for i in range(4):
                    out[i] -= c
            else:
                out[k - 5] += c
        return out

    def cyc_eval(vec, r, p):
        s = 0
        pw = 1
        for x in vec:
            s = (s + x * pw) % p
            pw = pw * r % p
        return s

    def build_omega_map(p, g, g_cyc, mul_fn, dim):
        zero = [0] * dim
        one = [1] + [0] * (dim - 1)
        mp = {0: zero}
        cur_f = 1
        cur_c = one[:]
        for _ in range(p - 1):
            mp[cur_f] = cur_c[:]
            cur_f = cur_f * g % p
            cur_c = mul_fn(cur_c, g_cyc)
        return mp

    def eval_cyc_witness(p, f0, j, omega_map, mul_fn, roots_p, main_root, dim):
        n = len(f0) - 1
        d = (n + p - 1) // p
        df = poly_deriv(f0, p)
        sgn = 1 if ((n * (n - 1) // 2) % 2 == 0) else (p - 1)
        total = [0] * dim
        def rec(lvl, cur_f):
            if lvl == d:
                rv = res_mod_p(cur_f, df, p)
                dv = sgn * rv % p
                if dv != 0:
                    w = omega_map[dv]
                    wj = [1] + [0] * (dim - 1)
                    for _ in range(j):
                        wj = mul_fn(wj, w)
                    for i in range(dim):
                        total[i] += wj[i]
                return
            for u in range(p):
                nf = cur_f[:]
                nf[p * lvl] = (nf[p * lvl] + u) % p
                rec(lvl + 1, nf)
        rec(0, f0)
        mod_main = cyc_eval(total, main_root, p)
        expected_mod_p = sum(
            pow(sgn * res_mod_p([(f0[k] + (u[k // p] if k % p == 0 and k // p < d else 0)) % p for k in range(n + 1)], df, p) % p, j, p)
            for u in __import__("itertools").product(range(p), repeat=d)
        ) % p
        assert mod_main == expected_mod_p
        conj = {str(r): cyc_eval(total, r, p) for r in roots_p if r != main_root}
        return {
            "p": p, "n": n, "d": d, "j": j, "f0": f0,
            "S1_cyc": total,
            "mod_p_ideal": mod_main,
            "mod_conjugate_primes": conj,
        }

    # p=5: g=2 -> i, roots of X^2+1 mod 5 are {2, 3}, main_root=2
    om5 = build_omega_map(5, 2, [0, 1], cyc_mul_z4, 2)
    # p=7: g=3 -> 1 + zeta_3, roots of X^2+X+1 mod 7 are {2, 4}, main_root=2
    om7 = build_omega_map(7, 3, [1, 1], cyc_mul_z3, 2)
    # p=11: g=2 -> -zeta_5^3, roots of Phi_5 mod 11 are {3, 4, 5, 9}, main_root=4 (-4^3 = -64 == 2 mod 11)
    om11 = build_omega_map(11, 2, [0, 0, 0, -1], cyc_mul_z5, 4)
    assert cyc_eval(om5[2], 2, 5) == 2
    assert cyc_eval(om7[3], 2, 7) == 3
    assert cyc_eval(om11[2], 4, 11) == 2

    witnesses = [
        eval_cyc_witness(5, [0, 1, 0, 1], 1, om5, cyc_mul_z4, [2, 3], 2, 2),
        eval_cyc_witness(5, [0, 1, 0, 1], 2, om5, cyc_mul_z4, [2, 3], 2, 2),
        eval_cyc_witness(5, [0, 1, 0, 1], 3, om5, cyc_mul_z4, [2, 3], 2, 2),
        eval_cyc_witness(5, [0, 1, 1, 2, 1, 0, 1], 2, om5, cyc_mul_z4, [2, 3], 2, 2),
        eval_cyc_witness(5, [0, 1, 1, 2, 1, 0, 1], 3, om5, cyc_mul_z4, [2, 3], 2, 2),
        eval_cyc_witness(7, [0, 1, 0, 1], 3, om7, cyc_mul_z3, [2, 4], 2, 2),
        eval_cyc_witness(7, [0, 1, 0, 1], 4, om7, cyc_mul_z3, [2, 4], 2, 2),
        eval_cyc_witness(7, [0, 1, 0, 0, 1], 2, om7, cyc_mul_z3, [2, 4], 2, 2),
        eval_cyc_witness(7, [0, 1, 1, 2, 1, 1, 1, 0, 1], 2, om7, cyc_mul_z3, [2, 4], 2, 2),
        eval_cyc_witness(11, [0, 1, 0, 1], 5, om11, cyc_mul_z5, [3, 4, 5, 9], 4, 4),
        eval_cyc_witness(11, [0, 1, 1, 0, 0, 0, 1], 2, om11, cyc_mul_z5, [3, 4, 5, 9], 4, 4),
    ]
    assert witnesses[0]["mod_p_ideal"] == 0
    assert witnesses[1]["mod_p_ideal"] != 0
    assert witnesses[2]["mod_p_ideal"] != 0
    assert witnesses[7]["mod_p_ideal"] != 0
    assert witnesses[9]["mod_p_ideal"] != 0
    assert witnesses[10]["mod_p_ideal"] != 0

    # Exact Psi_{D^j}^{(5)} matrices on F_5[u]_{<= L_tight(j)} for n=3 (d=1) and n=6 (d=2)
    def build_D_poly_f5(f0):
        n = len(f0) - 1
        d = (n + 4) // 5
        df = poly_deriv(f0, 5)
        sgn = 1 if ((n * (n - 1) // 2) % 2 == 0) else 4
        # Build D(u) exactly via interpolation over F_5^d (tiny: d<=2 => <= 25 pts!)
        # For d=1: deg <= 2; for d=2: deg <= 5
        M = len(df) - 1
        mons = []
        for deg in range(M + 1):
            for comb in combinations_with_replacement(range(d), deg):
                ex = [0] * d
                for idx in comb:
                    ex[idx] += 1
                mons.append(tuple(ex))
        if d == 1:
            pts = [(u0,) for u0 in range(5)]
            vals = [sgn * res_mod_p([(f0[k] + (u0 if k == 0 else 0)) % 5 for k in range(n + 1)], df, 5) % 5 for (u0,) in pts]
            # Vandermonde 3x3 on u0 in {0,1,2}
            D = {}
            V = [[pow(pts[i][0], e[0], 5) for e in mons] + [vals[i]] for i in range(len(mons))]
            nc = len(mons)
            for c in range(nc):
                piv = next(r for r in range(c, nc) if V[r][c])
                V[c], V[piv] = V[piv], V[c]
                inv = pow(V[c][c], 3, 5)
                for j in range(c, nc + 1):
                    V[c][j] = V[c][j] * inv % 5
                for r in range(nc):
                    if r != c and V[r][c]:
                        fac = V[r][c]
                        for j in range(c, nc + 1):
                            V[r][j] = (V[r][j] - fac * V[c][j]) % 5
            for e, row in zip(mons, V):
                if row[nc]:
                    D[e] = row[nc]
            return D, M, d
        else:
            # Build D(u0, u1) directly by factoring df? No, even faster: df has deg 5,
            # use Sylvester determinant of f0 + u0 + u1*T^5 and df (deg 5) or Lagrange interpolation?
            # Wait: 5^2 = 25 points, while deg <= 5 has 21 monomials! Careful: u0^5 == u0 mod 5,
            # so compute D(u0, u1) symbolically via exact 5x5 companion-matrix determinant mod df!
            m = len(df) - 1
            il = pow(df[-1], 3, 5)
            dfm = [x * il % 5 for x in df]
            Tpow = [[1]]
            for _ in range(1, max(n, 5) + m + 2):
                nxt = [0] + Tpow[-1]
                if len(nxt) - 1 >= m:
                    c = nxt[-1]
                    for i in range(len(dfm)):
                        nxt[i] = (nxt[i] - c * dfm[i]) % 5
                    nxt.pop()
                Tpow.append(nxt)
            def red(poly):
                out = [0] * m
                for k, c in enumerate(poly):
                    if c:
                        for i, v in enumerate(Tpow[k]):
                            out[i] = (out[i] + c * v) % 5
                return out
            M_mat = [[None] * m for _ in range(m)]
            for col in range(m):
                v0 = red([0] * col + f0)
                vu0 = red([0] * col + [1])
                vu1 = red([0] * (col + 5) + [1])
                for row in range(m):
                    lf = {}
                    if v0[row]:
                        lf[(0, 0)] = v0[row]
                    if vu0[row]:
                        lf[(1, 0)] = (lf.get((1, 0), 0) + vu0[row]) % 5
                    if vu1[row]:
                        lf[(0, 1)] = (lf.get((0, 1), 0) + vu1[row]) % 5
                    M_mat[row][col] = {k: v for k, v in lf.items() if v}
            def mul_d(d1, d2):
                out = {}
                for k1, v1 in d1.items():
                    for k2, v2 in d2.items():
                        k = (k1[0] + k2[0], k1[1] + k2[1])
                        out[k] = (out.get(k, 0) + v1 * v2) % 5
                return {k: v for k, v in out.items() if v}
            def det(rows, cols):
                if len(rows) == 1:
                    return M_mat[rows[0]][cols[0]]
                res = {}
                r0 = rows[0]
                for idx, c0 in enumerate(cols):
                    entry = M_mat[r0][c0]
                    if not entry:
                        continue
                    sub = det(rows[1:], cols[:idx] + cols[idx + 1:])
                    prod = mul_d(entry, sub)
                    sg = 1 if idx % 2 == 0 else 4
                    for k, v in prod.items():
                        res[k] = (res.get(k, 0) + sg * v) % 5
                return {k: v for k, v in res.items() if v}
            # Res(f, df) = lc(df)^n * (-1)^{n*m} * det(mult by f mod dfm)
            sgn_tot = sgn * pow(df[-1], n, 5) % 5
            if (n * m) % 2 == 1:
                sgn_tot = (5 - sgn_tot) % 5
            D_raw = det(list(range(m)), list(range(m)))
            D = {k: v * sgn_tot % 5 for k, v in D_raw.items()}
            # Sanity-check D against res_mod_p at 3 points
            for u0, u1 in [(0, 0), (1, 2), (3, 4)]:
                ev = sum(v * pow(u0, k[0], 5) * pow(u1, k[1], 5) for k, v in D.items()) % 5
                fp = f0[:]
                fp[0] = (fp[0] + u0) % 5
                fp[5] = (fp[5] + u1) % 5
                ex = sgn * res_mod_p(fp, df, 5) % 5
                assert ev == ex, f"D interp mismatch at {(u0, u1)}: {ev} vs {ex}"
            return D, M, d

    def mul_sparse_f5(A, B):
        out = {}
        for k1, v1 in A.items():
            for k2, v2 in B.items():
                k = tuple(a + b for a, b in zip(k1, k2))
                out[k] = (out.get(k, 0) + v1 * v2) % 5
        return {k: v for k, v in out.items() if v}

    psi_checks = []
    for f0 in [[0, 1, 0, 1], [0, 1, 1, 2, 1, 0, 1]]:
        D, M, d = build_D_poly_f5(f0)
        Dj = {(0,) * d: 1}
        for j in [1, 2, 3]:
            Dj = mul_sparse_f5(Dj, D)
            L_t = max(0, (j * M - 4 * d) // 4)
            basis = []
            for deg in range(L_t + 1):
                for comb in combinations_with_replacement(range(d), deg):
                    ex = [0] * d
                    for idx in comb:
                        ex[idx] += 1
                    basis.append(tuple(ex))
            dim = len(basis)
            mat = [[0] * dim for _ in range(dim)]
            for ia, a in enumerate(basis):
                for ib, b in enumerate(basis):
                    ex = tuple(5 * a[k] + 4 - b[k] for k in range(d))
                    if min(ex) >= 0:
                        mat[ia][ib] = Dj.get(ex, 0)
            cp = charpoly_det_I_minus_TA(mat, 5)
            tr = sum(mat[i][i] for i in range(dim)) % 5
            s1_mod5 = (((-1) ** d) * tr) % 5
            # Independently verify S_1(f0; omega^j) mod p
            df = poly_deriv(f0, 5)
            sgn = 1 if (((len(f0) - 1) * (len(f0) - 2) // 2) % 2 == 0) else 4
            s1_direct = 0
            for u in __import__("itertools").product(range(5), repeat=d):
                fp = f0[:]
                for k in range(d):
                    fp[5 * k] = (fp[5 * k] + u[k]) % 5
                s1_direct = (s1_direct + pow(sgn * res_mod_p(fp, df, 5) % 5, j, 5)) % 5
            assert s1_mod5 == s1_direct, f"Trace mismatch n={len(f0)-1} j={j}: {s1_mod5} vs {s1_direct}"
            if j == 1:
                assert cp == [1]
            else:
                assert cp != [1]
            psi_checks.append({
                "n": len(f0) - 1, "d": d, "M": M, "j": j, "jM": j * M, "L_tight": L_t,
                "dim": dim, "matrix": mat, "det_I_minus_T_Psi": cp,
                "trace_mod_5": tr, "S1_mod_p_ideal": s1_direct,
            })

    return {"cyclotomic_witnesses": witnesses, "psi_Dj_f5_matrices": psi_checks}


def check_theorem2_and_rank_collapse():
    """Verify Theorem 2 (random deg-M polys over F_25), Theorem 3 (p=5, n=9), and C_{d,d}(Q^j) ranks."""
    # 1. Theorem 2 on random D(u0, u1) over F_25 (j=1,2,3)
    def make_gf5(mod):
        m = len(mod) - 1
        q = 5 ** m
        elems = []
        for i in range(q):
            v = []
            x = i
            for _ in range(m):
                v.append(x % 5)
                x //= 5
            elems.append(tuple(v))
        zero = (0,) * m
        def add(a, b): return tuple((x + y) % 5 for x, y in zip(a, b))
        def sub(a, b): return tuple((x - y) % 5 for x, y in zip(a, b))
        def mul(a, b):
            r = [0] * (2 * m - 1)
            for i in range(m):
                if a[i]:
                    for j in range(m):
                        r[i + j] = (r[i + j] + a[i] * b[j]) % 5
            for k in range(2 * m - 2, m - 1, -1):
                c = r[k]
                if c:
                    for i in range(m):
                        r[k - m + i] = (r[k - m + i] - c * mod[i]) % 5
            return tuple(r[:m])
        def fpow(b, e):
            r = (1,) + (0,) * (m - 1)
            while e:
                if e & 1:
                    r = mul(r, b)
                b = mul(b, b)
                e >>= 1
            return r
        inv = {e: fpow(e, q - 2) for e in elems if e != zero}
        norm = {zero: 0}
        for e in elems:
            if e != zero:
                norm[e] = fpow(e, (q - 1) // 4)[0]
        return elems, zero, add, sub, mul, inv, norm

    def vp5(re, im):
        if re == 0 and im == 0:
            return -1
        v = 0
        while (re + 2 * im) % 5 == 0:
            re, im = (2 * re - im) // 5, (re + 2 * im) // 5
            v += 1
        return v

    def omega_pow(nv, j):
        if nv == 0:
            return (0, 0)
        base = {1: (1, 0), 2: (0, 1), 4: (-1, 0), 3: (0, -1)}[nv]
        r = (1, 0)
        for _ in range(j):
            r = (r[0] * base[0] - r[1] * base[1], r[0] * base[1] + r[1] * base[0])
        return r

    F2 = make_gf5([2, 0, 1])
    elems, zero, add, sub, mul, inv, norm = F2
    rng = random.Random(202699)
    thm2_checks = []
    for j, Ms in [(1, [7, 8]), (2, [3, 4]), (3, [2, 3])]:
        for M in Ms:
            mons = [(a, b) for a in range(M + 1) for b in range(M + 1 - a)]
            hist = {}
            minv = 999
            for _ in range(25):
                coeffs = [rng.choice(elems) for _ in mons]
                re = im = 0
                for u0 in elems:
                    p0 = [(1, 0)]
                    for _ in range(M):
                        p0.append(mul(p0[-1], u0))
                    for u1 in elems:
                        p1 = [(1, 0)]
                        for _ in range(M):
                            p1.append(mul(p1[-1], u1))
                        val = zero
                        for (a, b), c in zip(mons, coeffs):
                            if c != zero:
                                val = add(val, mul(c, mul(p0[a], p1[b])))
                        x, y = omega_pow(norm[val], j)
                        re += x
                        im += y
                v = vp5(re, im)
                if v >= 0 and v < minv:
                    minv = v
                key = "inf" if v < 0 else str(v)
                hist[key] = hist.get(key, 0) + 1
            bound = 2 if j * M < 8 else 0
            assert minv >= bound
            thm2_checks.append({"j": j, "M": M, "d": 2, "r": 2, "bound": bound, "min_vp": minv, "hist": hist})

    # 2. Theorem 3 verification at p=5, n=9 (d=2, M=8 = (p-1)d, r=2)
    def res_ext_5(a, b, one):
        a = list(a)
        b = list(b)
        while len(a) > 1 and a[-1] == zero:
            a.pop()
        while len(b) > 1 and b[-1] == zero:
            b.pop()
        if a == [zero] or b == [zero]:
            return zero
        res = one
        while len(a) > 1 and len(b) > 1:
            da, db = len(a) - 1, len(b) - 1
            if da < db:
                a, b = b, a
                if (da * db) % 2:
                    res = sub(zero, res)
                da, db = db, da
            il = inv[b[-1]]
            r = list(a)
            while len(r) - 1 >= db and not (len(r) == 1 and r[0] == zero):
                c = mul(r[-1], il)
                sh = len(r) - len(b)
                for k in range(len(b)):
                    r[sh + k] = sub(r[sh + k], mul(c, b[k]))
                while len(r) > 1 and r[-1] == zero:
                    r.pop()
            if r == [zero]:
                return zero
            for _ in range(da - (len(r) - 1)):
                res = mul(res, b[-1])
            if (da * db) % 2:
                res = sub(zero, res)
            a, b = b, r
        if len(b) == 1:
            for _ in range(len(a) - 1):
                res = mul(res, b[0])
        else:
            for _ in range(len(b) - 1):
                res = mul(res, a[0])
        return res

    thm3_p5_n9_hist = {}
    for _ in range(10):
        f0 = [(0, 0) if k % 5 == 0 else rng.choice(elems) for k in range(9)] + [(1, 0)]
        df = [mul(((i % 5), 0), f0[i]) for i in range(1, 10)]
        while len(df) > 1 and df[-1] == zero:
            df.pop()
        re = im = 0
        for u0 in elems:
            for u1 in elems:
                fp = list(f0)
                fp[0] = add(fp[0], u0)
                fp[5] = add(fp[5], u1)
                x, y = omega_pow(norm[res_ext_5(fp, df, (1, 0))], 1)
                re += x
                im += y
        v = vp5(re, im)
        assert v < 0 or v >= 1
        key = "inf" if v < 0 else str(v)
        thm3_p5_n9_hist[key] = thm3_p5_n9_hist.get(key, 0) + 1

    # 3. Rank collapse check for C_{d,d}^{(p)}(Q^j) with j >= 2 and N = (p-1)*d == j*M
    def cartier_block(p, d, Q_S):
        sz = d - 1
        return [[Q_S[p * i + p - 1 - k] % p if 0 <= p * i + p - 1 - k < len(Q_S) else 0 for k in range(sz)] for i in range(sz)]

    rank_tests = [
        (5, 3, 6, 2),
        (5, 4, 8, 2),
        (5, 5, 10, 2),
        (7, 3, 9, 2),
        (7, 4, 12, 2),
        (7, 2, 4, 3),
        (11, 3, 15, 2),
    ]
    rank_results = []
    for p, d, M, j in rank_tests:
        assert M % p != p - 1 and j * M == (p - 1) * d
        full_rk = 0
        in_im_cnt = 0
        in_im_collapsed = 0
        max_rk = -1
        for _ in range(50):
            Q = [0 if k % p == p - 1 else rng.randrange(p) for k in range(M)] + [1]
            Qj = poly_pow(Q, j, p)
            in_im = all(Qj[idx] == 0 for idx in range(p - 1, len(Qj), p))
            rk = mat_rank_mod_p(cartier_block(p, d, Qj), p)
            max_rk = max(max_rk, rk)
            if rk == d - 1:
                full_rk += 1
            if in_im:
                in_im_cnt += 1
                assert rk <= d - 2
                in_im_collapsed += 1
        assert max_rk == d - 1 and full_rk > 0
        rank_results.append({
            "p": p, "d": d, "M": M, "j": j, "N_eq_jM": j * M,
            "trials": 50, "max_rk": max_rk, "target_d_minus_1": d - 1,
            "full_rank_count": full_rk, "Qj_in_im_deriv_count": in_im_cnt,
            "in_im_deriv_all_collapsed": (in_im_collapsed == in_im_cnt),
        })

    # Explicit conditional survival witness: p=5, d=3, M=6, j=2, Q(Y) = Y^6 + 1 => Q^2 = Y^12 + 2 Y^6 + 1 in im(d/dY)!
    Q_cond = [1, 0, 0, 0, 0, 0, 1]
    Qj_cond = poly_pow(Q_cond, 2, 5)
    assert all(Qj_cond[idx] == 0 for idx in range(4, len(Qj_cond), 5))
    rk_cond = mat_rank_mod_p(cartier_block(5, 3, Qj_cond), 5)
    assert rk_cond <= 1  # < d - 1 = 2

    return {
        "theorem2_random_F25": thm2_checks,
        "theorem3_p5_n9_F25_hist": thm3_p5_n9_hist,
        "cartier_Qj_rank_tests": rank_results,
        "conditional_collapse_witness": {
            "p": 5, "d": 3, "M": 6, "j": 2, "Q": Q_cond, "Q_sq": Qj_cond,
            "Q_sq_in_im_deriv": True, "rank_C33": rk_cond, "d_minus_1": 2,
        },
    }


def main():
    t0 = time.time()
    TABLES.mkdir(parents=True, exist_ok=True)
    cpp_path = BASE / "_frontier6_tmp.cpp"
    bin_path = BASE / "_frontier6_tmp"
    try:
        cpp_path.write_text(CPP_SOURCE, encoding="utf-8")
        subprocess.run(
            ["g++", "-O3", "-std=c++17", "-pthread", str(cpp_path), "-o", str(bin_path)],
            check=True,
        )
        proc = subprocess.run([str(bin_path)], check=True, capture_output=True, text=True)
        cpp_data = json.loads(proc.stdout)
    finally:
        for p in (cpp_path, bin_path):
            if p.exists():
                p.unlink()

    # Cross-check key assertions on C++ output
    for row in cpp_data["f3_S1_exhaustive"]:
        if row["n"] == 2:
            assert row["min_v3_all"] == -1
        else:
            assert row["min_v3_all"] == 1
            assert row["min_v3_sf"] == 1
            if row["n"] == 3:
                assert row["min_v3_generic"] == -1
            else:
                assert row["min_v3_generic"] == 1
    for row in cpp_data["f3_S1_high_degree"]:
        assert row["rand_min_v3"] == 1
        assert row["rand_min_v3_generic"] == 1
        if row["n"] % 3 == 0:
            d = row["d"]
            sgn = -1 if ((d // 2) % 2 == 1) else 1
            assert row["S1_Tn_plus_T"] == sgn * (3 ** d)
    for row in cpp_data["f3_S123_valuations"]:
        if row["n"] >= 3:
            assert row["min_v3_S1"] >= 1
            assert row["min_v3_S2"] >= 1
            assert row["min_v3_S3"] >= 3
    for row in cpp_data["genuine_ext_f3"]:
        assert row["min_v3"] >= (row["r"] + 1) // 2
    assert cpp_data["ctrl_non_im_deriv_n11"]["hist_all"].get("0", 0) > 0
    assert cpp_data["n5_S6_check"]["v3"] == 3

    for pr in cpp_data["teichmuller_sweep"]:
        for row in pr["rows"]:
            for tw in row["twists"]:
                if tw["j"] == 1:
                    assert tw["nonzero"] == 0
                elif tw["rel"] == "lt":
                    assert tw["nonzero"] == 0
                elif tw["rel"] == "eq" and row["d"] == 1:
                    assert tw["nonzero"] == row["trials"]

    # Check Stickelberger-Cartier p=3, r=3
    stick_p3_r3 = check_stickelberger_p3_r3()
    # Check Katz-Dwork eigenspace isolation + derivative-image equivalence
    kd_equiv = check_katz_dwork_and_deriv_equiv()
    # Check exact cyclotomic witnesses + Psi_{D^j}^{(5)} matrices
    cyc_psi = check_cyclotomic_and_psi_matrices()
    # Check Theorem 2, Theorem 3, and C_{d,d}(Q^j) ranks
    thm23_rk = check_theorem2_and_rank_collapse()

    # Summarize smallest (p, n, j) with unit-root slope v_p = 0 (j >= 2)
    smallest_unit_root = {}
    for pr in cpp_data["teichmuller_sweep"]:
        p = pr["p"]
        first_any = None
        first_j2 = None
        first_d2 = None
        for row in pr["rows"]:
            for tw in row["twists"]:
                if tw["j"] >= 2 and tw["nonzero"] > 0:
                    if first_any is None:
                        first_any = {"p": p, "n": row["n"], "d": row["d"], "M_max": row["M_max"], "j": tw["j"], "nonzero": tw["nonzero"], "trials": row["trials"]}
                    if tw["j"] == 2 and first_j2 is None:
                        first_j2 = {"p": p, "n": row["n"], "d": row["d"], "M_max": row["M_max"], "j": 2, "nonzero": tw["nonzero"], "trials": row["trials"]}
                    if row["d"] >= 2 and first_d2 is None:
                        first_d2 = {"p": p, "n": row["n"], "d": row["d"], "M_max": row["M_max"], "j": tw["j"], "nonzero": tw["nonzero"], "trials": row["trials"]}
        smallest_unit_root[str(p)] = {
            "first_any_j_ge_2": first_any,
            "first_j_eq_2": first_j2,
            "first_d_ge_2": first_d2,
        }

    out = {
        "author": "Amir Hossein Vahedi",
        "affiliation": "Independent Researcher",
        "orcid": "0009-0006-4036-7052",
        "question_1_f3_slopes": {
            "exhaustive_S1_n2_to_13": cpp_data["f3_S1_exhaustive"],
            "high_degree_S1_n14_to_24": cpp_data["f3_S1_high_degree"],
            "S123_valuations_n2_to_14": cpp_data["f3_S123_valuations"],
            "ctrl_non_im_deriv_n11": cpp_data["ctrl_non_im_deriv_n11"],
            "genuine_extension_f3": cpp_data["genuine_ext_f3"],
            "n5_S6_check": cpp_data["n5_S6_check"],
            "stickelberger_cartier_p3_r3": stick_p3_r3,
            "frobenius_polys_n4_to_7": cpp_data["frobenius_polys"],
        },
        "question_2_higher_teichmuller": {
            "katz_dwork_and_deriv_equiv": kd_equiv,
            "sweep_p5_7_11_n2_to_12": cpp_data["teichmuller_sweep"],
            "smallest_unit_root_triples": smallest_unit_root,
            "cyclotomic_witnesses_and_psi_matrices": cyc_psi,
            "theorem2_theorem3_and_rank_collapse": thm23_rk,
        },
        "elapsed_seconds": round(time.time() - t0, 2),
    }
    out_path = TABLES / "frontier6_results.json"
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(out, f, indent=2)

    print(f"[PASS] Frontier 6 verification completed in {out['elapsed_seconds']}s -> {out_path}")
    print(f"  - Q1 exhaustive S_1 (n=2..13): min v_3 = 1 for ALL 3 <= n <= 13 (including generic SF-deriv!)")
    print(f"  - Q1 high-degree S_1 (n=14..24): min v_3 = 1 for ALL 14 <= n <= 24")
    print(f"  - Q1 S_3 (n=2..14): v_3(S_3) >= 3 on 100% of tested cosets; control Q not in im hits v_3 = 0")
    print(f"  - Q1 Stickelberger-Cartier (p=3, r=3): 0 survivors for d <= 4 (n <= 12); 5 survivors at d=5, M=13 (n=14)")
    print(f"  - Q1 P_{{f_0}}(T): n=4 ({len(cpp_data['frobenius_polys']['n4'])} cls), n=5 ({len(cpp_data['frobenius_polys']['n5'])} cls), n=6 ({len(cpp_data['frobenius_polys']['n6'])} cls), n=7 ({len(cpp_data['frobenius_polys']['n7'])} cls)")
    print(f"  - Q2 smallest unit-root triples: {json.dumps(smallest_unit_root)}")
    print(f"  - Q2 Psi_{{D^j}}^{{(5)}} matrices verified exact against S_1 mod p_ideal; C_{{d,d}}(Q^j) hits full rank d-1 for all 7 configs")


if __name__ == "__main__":
    main()
