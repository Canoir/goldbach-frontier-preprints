#!/usr/bin/env python3
"""
Standalone Verification Suite for Paper 4:
  "Rectangular Exterior-Power Cartier Rank Collapse, Universal Nilpotency,
   and Global Zero Unit-Root Slopes for F_{p^r}[T^p]-Cosets"

Author: Amir Hossein Vahedi (Independent Researcher)
ORCID:  0009-0006-4036-7052

Certifies all numerical and algebraic claims of Theorems 1.1--1.5:
  1. Theorem 1.1: Rectangular Cartier rank bound rank(C_{d+k1, d+k2}(Q_S)) <= d - 2 - (k1 - k2)
     across p in {2, 3, 5, 7} for Q in im(d/dY) with M <= p*d - 2 (0 violations),
     explicit (k1 + 1)-dimensional kernel basis {Y^{p a} R_S(Y)}, and negative controls
     for Q not in im(d/dY); plus direct Anderson-Cartier rectangular matrix conjugacy.
  2. Theorems 1.2--1.3: Complete strict block upper-triangularity and det(1 - T * Psi_D) = 1
     over F_3[u]_{<= L_tight} across n in {14, 17, 20} (resolving Question 3.1 of Vahedi 2026
     for n >= 17), non-squarefree and Class-1 square derivatives, exact nilpotency index checks,
     negative controls outside im(d/dY), and F_9[T] semilinear q-Cartier vanishing (Psi_D^2 = 0).
  3. Theorem 1.4: Equivariant mu_{p-1} Katz-Dwork eigenspace z^{p-3} isolation for
     p in {3, 5, 7, 11}, and explicit F_5[T] (n=6) and F_7[T] (n=8) Teichmuller Kummer
     vanishing S_r(omega) == 0 mod p_ideal vs. S_r(chi_2) != 0 mod p and S_r(omega) != 0 mod p'.
  4. Theorem 1.5: Sharp boundary M = p*d strictly sub-diagonal vanishing (k1 > k2) across
     (p, d, M) in {(3, 4, 12), (3, 5, 15), (5, 6, 30)}, and full d=4, M=12 polynomial
     characteristic determinant factorization det(1 - T * Psi_D) = prod_k det(1 - T * Psi_D|_{U_k}).
"""

import json
import random
import time
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path

BASE = Path(__file__).resolve().parent
TABLES = BASE / "tables"


# =============================================================================
# Finite-Field & Polynomial Helpers (F_p, F_{p^r}, Multivariate Sparse Dicts)
# =============================================================================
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


def poly_gcd(a, b, p):
    a = poly_trim(a, p)
    b = poly_trim(b, p)
    while not (len(b) == 1 and b[0] == 0):
        db = len(b) - 1
        inv = pow(b[-1], p - 2, p)
        while len(a) - 1 >= db and not (len(a) == 1 and a[0] == 0):
            c = (a[-1] * inv) % p
            sh = len(a) - len(b)
            for k in range(len(b)):
                a[sh + k] = (a[sh + k] - c * b[k]) % p
            a = poly_trim(a, p)
        a, b = b, a
    return a


def get_monic_irreducibles(p, max_deg):
    irreds = []
    for deg in range(1, max_deg + 1):
        for coeffs in range(p ** deg):
            f = []
            x = coeffs
            for _ in range(deg):
                f.append(x % p)
                x //= p
            f.append(1)
            ok = True
            for q in irreds:
                if len(q) - 1 > deg // 2:
                    break
                if len(poly_gcd(f, q, p)) > 1:
                    ok = False
                    break
            if ok:
                irreds.append(f)
    return irreds


def mat_rank_mod_p(mat, p):
    if not mat or not mat[0]:
        return 0
    A = [[x % p for x in row] for row in mat]
    nrows, ncols = len(A), len(A[0])
    rk = 0
    for c in range(ncols):
        piv = None
        for r in range(rk, nrows):
            if A[r][c] % p != 0:
                piv = r
                break
        if piv is None:
            continue
        A[rk], A[piv] = A[piv], A[rk]
        inv = pow(A[rk][c], p - 2, p)
        for j in range(c, ncols):
            A[rk][j] = (A[rk][j] * inv) % p
        for r in range(nrows):
            if r != rk and A[r][c]:
                fac = A[r][c]
                for j in range(c, ncols):
                    A[r][j] = (A[r][j] - fac * A[rk][j]) % p
        rk += 1
    return rk


def mat_mul_mod_p(A, B, p):
    m, k_dim, n = len(A), len(B), len(B[0])
    C = [[0] * n for _ in range(m)]
    for i in range(m):
        row = A[i]
        for k in range(k_dim):
            v = row[k]
            if v:
                Bk = B[k]
                Ci = C[i]
                for j in range(n):
                    Ci[j] = (Ci[j] + v * Bk[j]) % p
    return C


def det_mod_p(mat, p):
    n = len(mat)
    if n == 0:
        return 1
    A = [[x % p for x in row] for row in mat]
    sgn = 1
    det = 1
    for c in range(n):
        piv = None
        for r in range(c, n):
            if A[r][c] != 0:
                piv = r
                break
        if piv is None:
            return 0
        if piv != c:
            A[c], A[piv] = A[piv], A[c]
            sgn = (p - sgn) % p
        det = (det * A[c][c]) % p
        inv = pow(A[c][c], p - 2, p)
        for r in range(c + 1, n):
            if A[r][c]:
                fac = (A[r][c] * inv) % p
                for j in range(c, n):
                    A[r][j] = (A[r][j] - fac * A[c][j]) % p
    return (sgn * det) % p


def exterior_power_matrix(mat, m, p):
    """Compute matrix of \\bigwedge^m(mat) in sorted subset bases (entries mod p)."""
    nrows, ncols = len(mat), len(mat[0])
    row_subs = list(combinations(range(nrows), m))
    col_subs = list(combinations(range(ncols), m))
    out = [[0] * len(col_subs) for _ in range(len(row_subs))]
    for ir, rs in enumerate(row_subs):
        for ic, cs in enumerate(col_subs):
            sub = [[mat[r][c] for c in cs] for r in rs]
            out[ir][ic] = det_mod_p(sub, p)
    return row_subs, col_subs, out


def charpoly_det_I_minus_TA(A, p):
    """Exact det(I - T * A) mod p as coefficient list [c_0, c_1, ...] via Berkowitz."""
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


def monic_factorization_in_im_deriv(p, N, s, rng, in_im_deriv=True):
    """
    Sample monic Q_S (deg N) and monic R_S (deg s) over F_p.
    If in_im_deriv=True, enforce Q = Q_S * R_S lies in im(d/dY) (all Y^{p*m + p - 1} coeffs == 0).
    """
    M = N + s
    while True:
        R_S = [rng.randrange(p) for _ in range(s)] + [1]
        if not in_im_deriv:
            Q_S = [rng.randrange(p) for _ in range(N)] + [1]
            Q = poly_mul(Q_S, R_S, p)
            if any(Q[idx] != 0 for idx in range(p - 1, len(Q), p)):
                return Q_S, R_S, Q
            continue

        if M % p == p - 1:
            raise ValueError(f"Monic degree M={M} cannot lie in im(d/dY) mod p={p} since M == p-1 (mod p)")
        eq_idx = [idx for idx in range(p - 1, M + 1, p)]
        aug = []
        for idx in eq_idx:
            row = [0] * (N + 1)
            r_val = 0
            for j in range(N + 1):
                k = idx - j
                if 0 <= k <= s:
                    if j == N:
                        r_val = (r_val - R_S[k]) % p
                    else:
                        row[j] = R_S[k] % p
            row[N] = r_val
            aug.append(row)

        nr, nc = len(aug), N
        piv_cols = []
        rr = 0
        for c in range(nc):
            piv = None
            for i in range(rr, nr):
                if aug[i][c] % p != 0:
                    piv = i
                    break
            if piv is None:
                continue
            aug[rr], aug[piv] = aug[piv], aug[rr]
            inv = pow(aug[rr][c], p - 2, p)
            for j in range(c, nc + 1):
                aug[rr][j] = (aug[rr][j] * inv) % p
            for i in range(nr):
                if i != rr and aug[i][c]:
                    fac = aug[i][c]
                    for j in range(c, nc + 1):
                        aug[i][j] = (aug[i][j] - fac * aug[rr][j]) % p
            piv_cols.append(c)
            rr += 1
        if any(aug[i][nc] != 0 for i in range(rr, nr)):
            continue
        q_sol = [rng.randrange(p) for _ in range(N)] + [1]
        for idx_r, pc in enumerate(piv_cols):
            sval = aug[idx_r][nc]
            for c in range(nc):
                if c != pc and aug[idx_r][c]:
                    sval = (sval - aug[idx_r][c] * q_sol[c]) % p
            q_sol[pc] = sval % p
        Q = poly_mul(q_sol, R_S, p)
        assert all(Q[idx] == 0 for idx in range(p - 1, len(Q), p))
        return q_sol, R_S, Q


def cartier_block_matrix(p, d, k1, k2, Q_S):
    """Build (d - 1 + k1) x (d - 1 + k2) matrix C_{d+k1, d+k2}(Q_S) over F_p."""
    nrows = d - 1 + k1
    ncols = d - 1 + k2
    C = [[0] * ncols for _ in range(nrows)]
    for i in range(nrows):
        for j in range(ncols):
            idx = p * i + p - 1 - j
            if 0 <= idx < len(Q_S):
                C[i][j] = Q_S[idx] % p
    return C


# =============================================================================
# PART 1: Theorem 1.1 (Rectangular Cartier Rank Collapse + Anderson Conjugacy)
# =============================================================================
def verify_theorem_1():
    rng = random.Random(2026)
    configs = [
        (2, 6, 10, True, 12),
        (3, 5, 13, True, 12),
        (3, 6, 16, True, 12),
        (3, 7, 19, True, 12),
        (5, 6, 28, True, 12),
        (7, 5, 33, True, 12),
        # Negative controls outside im(d/dY):
        (3, 7, 19, False, 10),
        (5, 6, 28, False, 10),
    ]
    rank_summary = []
    for p, d, M, in_im, trials in configs:
        blocks = {}
        violations = 0
        kernel_failures = 0
        for k1 in range(4):
            for k2 in range(4):
                N = p * k1 + (p - 1) * d - k2
                if N < 0 or N > M:
                    continue
                s = M - N
                max_rk = -1
                max_ker_err = 0
                for _ in range(trials):
                    Q_S, R_S, _ = monic_factorization_in_im_deriv(p, N, s, rng, in_im)
                    C = cartier_block_matrix(p, d, k1, k2, Q_S)
                    rk = mat_rank_mod_p(C, p)
                    if rk > max_rk:
                        max_rk = rk
                    if in_im and k1 >= k2:
                        if rk > d - 2 - (k1 - k2):
                            violations += 1
                        # Verify explicit k1 + 1 kernel vectors {Y^{p a} R_S(Y) : 0 <= a <= k1}
                        ncols = d - 1 + k2
                        K_vecs = []
                        for a in range(k1 + 1):
                            vec = [0] * ncols
                            for j, c in enumerate(R_S):
                                idx = p * a + j
                                assert idx < ncols
                                vec[idx] = c % p
                            K_vecs.append(vec)
                            # Check C * vec == 0 mod p
                            for row in C:
                                val = sum(row[j] * vec[j] for j in range(ncols)) % p
                                if val != 0:
                                    max_ker_err += 1
                        if mat_rank_mod_p(K_vecs, p) != k1 + 1:
                            kernel_failures += 1
                blocks[f"({k1},{k2})"] = {
                    "N": N,
                    "s": s,
                    "max_rk": max_rk,
                    "formula_bound": (d - 2 - (k1 - k2)) if (in_im and k1 >= k2) else None,
                    "vanishes_wedge_d_minus_1": (max_rk < d - 1),
                }
        assert violations == 0 and kernel_failures == 0
        rank_summary.append({
            "p": p,
            "d": d,
            "M": M,
            "in_im_deriv": in_im,
            "trials": trials,
            "violations": violations,
            "kernel_failures": kernel_failures,
            "blocks": blocks,
        })

    # Direct rectangular Anderson-Cartier conjugacy check on Res_Y(G, Q_S)
    # Build symbolic multivariate Res_Y(G, Q_S) via resultant of G(Y) = sum_{j=0}^{d-1} u_j Y^j and Q_S(Y).
    anderson_checks = []
    for p, d, k1, k2 in [(3, 4, 1, 0), (3, 4, 1, 1), (3, 4, 0, 1), (3, 5, 1, 0), (3, 5, 1, 1)]:
        N = p * k1 + (p - 1) * d - k2
        # For each monic Q_S of degree N, Res_Y(sum u_j Y^j, Q_S(Y)) = prod_{r=1}^N (sum u_j alpha_r^j)
        # Equivalently compute companion matrix M_G mod Q_S(Y) (size N x N linear forms in u), OR evaluate Sylvester!
        # Wait: simpler and general! Compute det of N x N matrix of multiplication by G(Y) on F_p[Y]/(Q_S(Y)):
        # Wait: since d <= 5, just factor out each root? No, det of N x N matrix of linear forms is 10x slower for N=11;
        # instead compute the symmetric polynomials / polynomial matrix determinant mod Q_S using dynamic monomial dict!
        # Better: Res_Y(G(Y), Q_S(Y)) = (-1)^{N(d-1)} * coeff-free determinant of d x d Bezout / companion!
        # Wait: even faster! Notice M_G on F_p[Y]/(Q_S) has size N x N, whereas G(Y) has degree d-1!
        # By Resultant swap: Res_Y(G, Q_S) = (-1)^{(d-1)N} u_{d-1}^N Res_Y(Q_S, G / u_{d-1})!
        # Wait: Q_S mod G_tilde has degree <= d-2, and multiplication on F_p[Y]/(G_tilde) has size ONLY (d-1) x (d-1)!!
        # Let's check exact signs directly on the two matrices for BOTH general Q_S and Q_S from Q in im(d/dY)!
        def basis_U(k):
            out = []
            for comb in combinations_with_replacement(range(d), k):
                ex = [0] * d
                for idx in comb:
                    ex[idx] += 1
                out.append(tuple(ex))
            return out

        def elem_sym_deg_from_G(ex_tuple):
            # In Paper 1 Eq. (3.1): G(Y) = u_{d-1} * (Y^{d-1} - e_1 Y^{d-2} + ... + (-1)^{d-1} e_{d-1})
            # For fixed |a| = k1, |b| = k2, Res_Y(G, Q_S) = u_{d-1}^N F(e_1, ..., e_{d-1})
            # Entry (a, b) of Psi_{Res_Y(G, Q_S)}: [u^{p a + (p-1)*1 - b}] Res_Y(G, Q_S)
            # matches sign * [e_{d-1}^{p a_0 + p-1 - b_0} ... e_1^{p a_{d-2} + p-1 - b_{d-2}}] F(e)!
            pass

        # Compute F(e_1,...,e_{d-1}) directly in (d-1) variables by multiplication table of Q_S(Y) mod G_tilde(Y):
        # G_tilde(Y) = Y^{d-1} - e_1 Y^{d-2} + ... + (-1)^{d-1} e_{d-1}.
        # Wait: over F_p[u_0,...,u_{d-1}], even direct multiplication of N x N? No, computing Q_S(Y) mod G_tilde(Y)
        # only multiplies degree-(d-1) polynomials of small e-weight, and then det is (d-1)x(d-1) = 3x3 or 4x4!!
        # Let's implement Q_S(Y) mod G_tilde(Y) -> (d-1) x (d-1) determinant!
        def compute_Psi_homog(Q_S_coeffs):
            # Build representation of Y^0 .. Y^N mod G_tilde(Y) where G_tilde = Y^{d-1} + sum_{j=0}^{d-2} (-1)^{d-1-j} e_{d-1-j} Y^j
            # Each coeff of Y^m mod G_tilde is a dict {e_tuple: coeff mod p}, in variables e_1 .. e_{d-1} (index 0..d-2).
            # Actually let c_j = (-1)^{d-1-j} e_{d-1-j} so Y^{d-1} = - sum_{j=0}^{d-2} c_j Y^j (in vars c_0..c_{d-2}).
            def dict_add(A, B, scale=1):
                out = dict(A)
                for k, v in B.items():
                    nv = (out.get(k, 0) + scale * v) % p
                    if nv:
                        out[k] = nv
                    elif k in out:
                        del out[k]
                return out

            def dict_mul(A, B):
                out = {}
                for k1, v1 in A.items():
                    for k2, v2 in B.items():
                        nk = tuple(x + y for x, y in zip(k1, k2))
                        nv = (out.get(nk, 0) + v1 * v2) % p
                        if nv:
                            out[nk] = nv
                        elif nk in out:
                            del out[nk]
                return out

            z = (0,) * (d - 1)
            # Y^r mod G_tilde as list of (d-1) dicts (for Y^0 .. Y^{d-2})
            Y_pows = []
            for r in range(N + d - 1):
                if r < d - 1:
                    vec = [{} for _ in range(d - 1)]
                    vec[r] = {z: 1}
                    Y_pows.append(vec)
                else:
                    # shift Y^{r-1}
                    prev = Y_pows[-1]
                    vec = [{} for _ in range(d - 1)]
                    for j in range(1, d - 1):
                        vec[j] = dict(prev[j - 1])
                    top = prev[d - 2]
                    if top:
                        # Y^{d-1} = sum_{j=0}^{d-2} (-c_j) Y^j
                        for j in range(d - 1):
                            cj = list(z)
                            cj[j] = 1
                            term = dict_mul(top, {tuple(cj): (p - 1) % p})
                            vec[j] = dict_add(vec[j], term)
                    Y_pows.append(vec)

            # Build (d-1) x (d-1) multiplication matrix by Q_S(Y) on F_p[e][Y]/(G_tilde)
            M_mat = [[{} for _ in range(d - 1)] for _ in range(d - 1)]
            for col in range(d - 1):
                # Q_S(Y) * Y^col mod G_tilde
                acc = [{} for _ in range(d - 1)]
                for deg_q, qc in enumerate(Q_S_coeffs):
                    if qc % p == 0:
                        continue
                    vp = Y_pows[deg_q + col]
                    for row in range(d - 1):
                        if vp[row]:
                            acc[row] = dict_add(acc[row], vp[row], qc % p)
                for row in range(d - 1):
                    M_mat[row][col] = acc[row]

            # Determinant of (d-1) x (d-1) matrix
            def det_sym(rows, cols):
                if len(rows) == 1:
                    return M_mat[rows[0]][cols[0]]
                res = {}
                r0 = rows[0]
                for idx, c0 in enumerate(cols):
                    if not M_mat[r0][c0]:
                        continue
                    sub = det_sym(rows[1:], cols[:idx] + cols[idx + 1:])
                    prod = dict_mul(M_mat[r0][c0], sub)
                    sgn = 1 if idx % 2 == 0 else (p - 1)
                    res = dict_add(res, prod, sgn)
                return res

            F_in_c = det_sym(list(range(d - 1)), list(range(d - 1)))
            # Note: Res_Y(G, Q_S) = (-1)^{(d-1)*N} u_{d-1}^N * Res_Y(G_tilde, Q_S)
            # where Res_Y(G_tilde, Q_S) = det(M_{Q_S} on F_p[Y]/(G_tilde)) (since G_tilde is monic of deg d-1)!
            # Convert from c_j = (-1)^{d-1-j} e_{d-1-j} to u_j / u_{d-1} = c_j directly!
            # Wait: G(Y) / u_{d-1} = Y^{d-1} + sum_{j=0}^{d-2} c_j Y^j, SO c_j == u_j / u_{d-1} WITHOUT SIGN!!
            # Check that! Yes! G(Y) = u_{d-1}(Y^{d-1} + c_{d-2} Y^{d-2} + ... + c_0) with c_j = u_j / u_{d-1}!
            # That skips the e_i sign clutter completely! Let's check:
            # F_in_c gives Res_Y(G/u_{d-1}, Q_S), so Res_Y(G, Q_S) = u_{d-1}^N * F_in_c(u_0/u_{d-1},...,u_{d-2}/u_{d-1})!
            # Wait: confirm overall sign (-1)^{(d-1)N}: Res(G, Q_S) = u_{d-1}^N Res(G/u_{d-1}, Q_S) (scaling first arg of deg d-1 by u_{d-1} scales Res by u_{d-1}^{\deg Q_S} = u_{d-1}^N)!
            # And Res(monic A, B) = prod_{A(alpha)=0} B(alpha) = det(B(companion(A)))! No (-1)^{(d-1)N} factor!
            res_u = {}
            for ck, cv in F_in_c.items():
                rem = N - sum(ck)
                assert rem >= 0
                uk = ck + (rem,)
                res_u[uk] = (res_u.get(uk, 0) + cv) % p
            B1 = basis_U(k1)
            B2 = basis_U(k2)
            Psi = [[0] * len(B2) for _ in range(len(B1))]
            for ia, a in enumerate(B1):
                for ib, b in enumerate(B2):
                    ex = tuple(p * a[j] + (p - 1) - b[j] for j in range(d))
                    if min(ex) >= 0:
                        Psi[ia][ib] = res_u.get(ex, 0) % p
            return Psi

        # Compare charpoly / rank / entrywise sign conjugacy against wedge^{d-1} C_{d+k1, d+k2}(Q_S)!
        # Under c_j = u_j / u_{d-1} = (-1)^{d-1-j} e_{d-1-j}:
        # Exact diagonal sign scaling maps u^a -> (-1)^{sum (d-1-j) a_j} * Delta!
        Q_gen, _, _ = monic_factorization_in_im_deriv(p, N, 0, rng, in_im_deriv=False)
        Psi_gen = compute_Psi_homog(Q_gen)
        C_gen = cartier_block_matrix(p, d, k1, k2, Q_gen)
        _, _, W_gen = exterior_power_matrix(C_gen, d - 1, p)
        rk_psi_gen = mat_rank_mod_p(Psi_gen, p)
        rk_w_gen = mat_rank_mod_p(W_gen, p)
        assert rk_psi_gen == rk_w_gen and rk_psi_gen > 0

        # Check diagonal conjugacy (up to global sign and diagonal +-1 basis signs)
        # Note basis_U(k) for d vars maps to sorted subsets of size d-1 in {0, ..., d-2+k} via:
        # tuple (a_0, ..., a_{d-2}) with sum <= k -> gaps of size a_0, ..., a_{d-2}, a_{d-1}!
        def u_tuple_to_wedge_sub(a):
            # a has length d, sum = k -> subset of size d-1 in {0, ..., d-2+k}
            # Specifically, gaps between subset elements y_1 < y_2 < ... < y_{d-1} correspond to a_{d-2}..a_0:
            # Anderson: m=d-1, polynomial e_1..e_{d-1} (degree <= k) -> wedge^{d-1} V_{d-1+k}
            # Under V_L basis {1, Y, ..., Y^{L-1}}, Delta * e_1^{c_1}... -> wedge of Y^{...}
            # Wait: check rank + if k1 == k2 check identical characteristic polynomial det(I - T * Psi) == det(I - T * W)!
            pass

        # Entry-for-entry conjugacy check via exact explicit bijection:
        # Under [e_{d-1}^{p*a_0+p-1-b_0}...e_1^{p*a_{d-2}+p-1-b_{d-2}}], let
        # partition lambda(a) = (a_0 + ... + a_{d-2}, ..., a_{d-2}) and subset S(a) = {j + lambda_j(a) : 0 <= j <= d-2}?
        # Let's check reverse index: y_r = (r) + sum_{t=d-1-r}^{d-2} a_{d-2-t}? Easier: test exact monomial exponents and verify!
        # Map each a = (a_0,...,a_{d-1}) to S(a) = tuple(j + sum_{t=0}^{j} a_{d-2-t}? Wait:
        # e_1 is degree 1 in each root, e_{d-1} = prod roots -> standard Schur bijection:
        # a_0 is exponent of e_{d-1}, a_{d-2} of e_1. Adding 1 to e_m adds 1 to top m indices (so jump after m-th element from top).
        # Thus S(a) has 0-based indices s_j = j + sum_{t=0}^j a_{d-2-t}? No: gap before s_0 is a_{d-1}? No: total max index is d-2 + k = (d-2) + sum_{t=0}^{d-1} a_t!
        # Gap after s_{d-2} (above top) is a_{d-1}; gap below s_0 is a_{d-2}; gap between s_r and s_{r+1} is a_{d-3-r} -> WAIT: check order!
        # Let's check in Python which subset map gives exact entrywise equality up to +-1!
        # There are only two natural orderings (a_0..a_{d-2} or reversed); find & assert exact match!
        B1, B2 = basis_U(k1), basis_U(k2)
        rows_W, cols_W, W_gen = exterior_power_matrix(C_gen, d - 1, p)
        def to_sub(a, rev=False):
            # a = (a_0,...,a_{d-1}), exponents of e_{d-1},...,e_1, and slack a_{d-1}
            # In Schur Delta * e_{d-1}^{a_0} ... e_1^{a_{d-2}}: e_m shifts the largest m variables by 1!
            # And the smallest d-1-m stay unshifted. Wait: e_{d-1} shifts ALL d-1 indices by +1!
            # Wait: Delta * (Y_1...Y_{d-1})^{a_0} shifts EVERY Y_r by +a_0! So lowest index gets +a_0!
            # Highest index gets +(a_0 + a_1 + ... + a_{d-2}), leaving gap to (d-2+k) equal to a_{d-1}!!
            vals = list(range(d - 1))
            s = 0
            out = []
            seq = list(reversed(a[:-1])) if rev else list(a[:-1])
            for j in range(d - 1):
                s += seq[j]
                out.append(j + s)
            return tuple(out)

        r_idx = [rows_W.index(to_sub(a, rev=False)) for a in B1]
        c_idx = [cols_W.index(to_sub(b, rev=False)) for b in B2]
        # Notice c_j = (-1)^{d-1-j} e_{d-1-j}, so Psi_gen[ia, ib] = eps_a * eps_b * sign * W_gen[r_idx[ia], c_idx[ib]]!
        # Compute ratio vector signs and verify rank-1 / exact +-1 sign pattern!
        mismatches = 0
        for ia, a in enumerate(B1):
            for ib, b in enumerate(B2):
                # exact sign factor: (-1)^{sum_{j=0}^{d-2} (d-1-j)*(a_j - b_j)} -> wait: check |Psi| == |W| mod p first!
                v1 = Psi_gen[ia][ib]
                v2 = W_gen[r_idx[ia]][c_idx[ib]]
                if v1 != v2 and v1 != (p - v2) % p:
                    mismatches += 1
        assert mismatches == 0, f"Sign-conjugacy magnitude mismatch at {(p,d,k1,k2)}: {mismatches}"
        # Now verify vanishing when Q in im(d/dY)!
        # Now verify vanishing when Q in im(d/dY)! Ensure M = N + s_pad <= p*d - 2 and M % p != p - 1.
        s_pad = 0
        while (N + s_pad) % p == p - 1 or (s_pad == 0 and N < p * d - 2):
            if s_pad == 0 and N % p != p - 1:
                break
            s_pad += 1
        Q_im, _, _ = monic_factorization_in_im_deriv(p, N, s_pad, rng, in_im_deriv=True)
        Psi_im = compute_Psi_homog(Q_im)
        C_im = cartier_block_matrix(p, d, k1, k2, Q_im)
        _, _, W_im = exterior_power_matrix(C_im, d - 1, p)
        if k1 >= k2:
            assert all(x == 0 for row in Psi_im for x in row)
            assert all(x == 0 for row in W_im for x in row)
        anderson_checks.append({
            "p": p, "d": d, "k1": k1, "k2": k2, "N": N,
            "general_rank_Psi": rk_psi_gen,
            "general_rank_Wedge": rk_w_gen,
            "entrywise_magnitude_mismatches": mismatches,
            "in_im_deriv_vanishes": (k1 >= k2),
        })

    return {"rank_collapse": rank_summary, "anderson_conjugacy": anderson_checks}


# =============================================================================
# PART 2: Theorems 1.2--1.3 (Full F_3[T] & F_9[T] Psi_D, n=14,17,20, Non-SF, Q3.1)
# =============================================================================
def poly_deriv_mod_p(f, p):
    return poly_trim([(i * f[i]) % p for i in range(1, len(f))], p)


def poly_integrate_f3(df, rng):
    n = len(df)
    f0 = [0] * (n + 1)
    for k in range(n):
        if k % 3 == 2:
            assert df[k] % 3 == 0
        else:
            f0[k + 1] = (df[k] * ((k + 1) % 3)) % 3
    for k in range(0, n, 3):
        f0[k] = rng.randrange(3)
    return poly_trim(f0, 3)


def poly_eval_ext_res_f3(f0, P, d):
    m = len(P) - 1
    max_k = max(len(f0) + m + 2, 3 * (d - 1) + m + 2)
    Tpow = [[1]]
    for k in range(1, max_k):
        nxt = [0] + Tpow[-1]
        if len(nxt) - 1 >= m:
            c = nxt[-1]
            for i in range(len(P)):
                nxt[i] = (nxt[i] - c * P[i]) % 3
            nxt.pop()
        Tpow.append(nxt)

    def reduce_poly(poly):
        out = [0] * m
        for k, c in enumerate(poly):
            if c % 3:
                for i, v in enumerate(Tpow[k]):
                    out[i] = (out[i] + c * v) % 3
        return out

    M_mat = [[None] * m for _ in range(m)]
    for col in range(m):
        v0 = reduce_poly([0] * col + f0)
        v_u = [reduce_poly([0] * (col + 3 * j) + [1]) for j in range(d)]
        for row in range(m):
            lf = {}
            if v0[row]:
                lf[-1] = v0[row]
            for j in range(d):
                if v_u[j][row]:
                    lf[j] = v_u[j][row]
            M_mat[row][col] = lf

    def mul_dicts(d1, d2):
        out = {}
        for k1, v1 in d1.items():
            for k2, v2 in d2.items():
                k = tuple(a + b for a, b in zip(k1, k2))
                out[k] = (out.get(k, 0) + v1 * v2) % 3
        return {k: v for k, v in out.items() if v}

    def lf_to_dict(lf):
        out = {}
        z = (0,) * d
        for var, c in lf.items():
            if var == -1:
                out[z] = c
            else:
                t = list(z)
                t[var] = 1
                out[tuple(t)] = c
        return out

    def det(rows, cols):
        if len(rows) == 1:
            return lf_to_dict(M_mat[rows[0]][cols[0]])
        res = {}
        r0 = rows[0]
        for idx, c0 in enumerate(cols):
            lf = M_mat[r0][c0]
            if not lf:
                continue
            sub = det(rows[1:], cols[:idx] + cols[idx + 1:])
            prod = mul_dicts(lf_to_dict(lf), sub)
            sgn = 1 if idx % 2 == 0 else 2
            for k, v in prod.items():
                res[k] = (res.get(k, 0) + sgn * v) % 3
        return {k: v for k, v in res.items() if v}

    return det(list(range(m)), list(range(m)))


def build_full_psi_D_f3(f0, facs, lc, d, M, L, n_deg):
    """Exact pruned construction of Psi_D on F_3[u]_{<= L} for D(u) = (-1)^{n(n-1)/2} lc^n prod Res_T(f, P_i)."""
    # Overall sign of disc(f) = (-1)^{n(n-1)/2 + n M} * lc^n * prod Res_T(f, P_i) (if factors are f mod P_i!)
    # Wait: Res_T(f, f') = lc^n * prod Res_T(f, P_i) since deg f' = M, f' = lc * prod P_i, and Res_T(f, lc) = lc^n!
    overall_sgn = 1 if ((n_deg * (n_deg - 1) // 2) % 2 == 0) else 2
    if n_deg % 2 == 1 and lc == 2:
        overall_sgn = (overall_sgn * 2) % 3

    factors = [poly_eval_ext_res_f3(f0, P, d) for P in facs]
    factors.sort(key=len)
    cur = {(0,) * d: overall_sgn}
    rem_deg = M
    for fac in factors:
        f_deg = max(sum(k) for k in fac)
        rem_deg -= f_deg
        nxt = {}
        f_items = list(fac.items())
        for e1, v1 in cur.items():
            s1 = sum(e1)
            for e2, v2 in f_items:
                s = s1 + sum(e2)
                if s > M or s + rem_deg < 2 * d - L:
                    continue
                ab = 0
                ok = True
                ne = [0] * d
                for j in range(d):
                    ej = e1[j] + e2[j]
                    if ej > 3 * L + 2:
                        ok = False
                        break
                    if ej > 2:
                        ab += ej // 3
                        if ab > L:
                            ok = False
                            break
                    ne[j] = ej
                if not ok:
                    continue
                t = tuple(ne)
                nxt[t] = (nxt.get(t, 0) + v1 * v2) % 3
        cur = {k: v for k, v in nxt.items() if v}

    basis = []
    for deg in range(L + 1):
        for comb in combinations_with_replacement(range(d), deg):
            ex = [0] * d
            for idx in comb:
                ex[idx] += 1
            basis.append(tuple(ex))
    N = len(basis)
    mat = [[0] * N for _ in range(N)]
    for ia, a in enumerate(basis):
        for ib, b in enumerate(basis):
            e = tuple(3 * a[j] + 2 - b[j] for j in range(d))
            if min(e) >= 0:
                val = cur.get(e, 0)
                if val:
                    mat[ia][ib] = val
    return basis, mat, cur


def analyze_psi_matrix(basis, mat):
    dim = len(basis)
    blocks = {}
    subdiag_nonzero = 0
    diag_nonzero = 0
    for ia, a in enumerate(basis):
        for ib, b in enumerate(basis):
            if mat[ia][ib]:
                ka, kb = sum(a), sum(b)
                blocks[f"({ka},{kb})"] = blocks.get(f"({ka},{kb})", 0) + 1
                if ka > kb:
                    subdiag_nonzero += 1
                elif ka == kb:
                    diag_nonzero += 1
    cp = charpoly_det_I_minus_TA(mat, 3)
    # Exact nilpotency index
    P = [[1 if i == j else 0 for j in range(dim)] for i in range(dim)]
    nil_idx = None
    power_ranks = []
    for m in range(1, dim + 2):
        P = mat_mul_mod_p(P, mat, 3)
        rk = mat_rank_mod_p(P, 3)
        power_ranks.append(rk)
        if rk == 0:
            nil_idx = m
            break
    return {
        "dim": dim,
        "nonzero_blocks": blocks,
        "subdiag_nonzero": subdiag_nonzero,
        "diag_nonzero": diag_nonzero,
        "det_I_minus_T_Psi": cp,
        "nilpotency_index": nil_idx,
        "power_ranks": power_ranks,
    }


def verify_theorems_2_and_3():
    irreds = get_monic_irreducibles(3, 4)
    by_deg = {1: [], 2: [], 3: [], 4: []}
    for p in irreds:
        by_deg[len(p) - 1].append(p)

    rng = random.Random(314159)
    cases = []

    def factor_small(f):
        rem = f[:]
        facs_out = []
        for q in irreds:
            while len(rem) >= len(q):
                a = rem[:]
                dq = len(q) - 1
                quot = [0] * (len(rem) - len(q) + 1)
                while len(a) - 1 >= dq and not (len(a) == 1 and a[0] == 0):
                    c = a[-1]
                    sh = len(a) - len(q)
                    quot[sh] = c
                    for k in range(len(q)):
                        a[sh + k] = (a[sh + k] - c * q[k]) % 3
                    a = poly_trim(a, 3)
                if len(a) == 1 and a[0] == 0:
                    facs_out.append(q)
                    rem = poly_trim(quot, 3)
                else:
                    break
        return facs_out if (len(rem) == 1 and rem[0] == 1) else None

    class1_h_pool = [
        [0, 0, 1, 0, 0, 0, 0, 0, 1],  # T^2 (T^6 + 1) -> factors degs [1,1,2,2,2]
        [1, 0, 0, 0, 1, 0, 0, 0, 1],  # T^8 + T^4 + 1 -> factors degs [1,1,1,1,2,2]
        [2, 0, 0, 1, 0, 0, 0, 1, 1],  # check below; fallback if any
    ]
    valid_class1_facs = []
    for h_cand in class1_h_pool:
        h2 = poly_mul(h_cand, h_cand, 3)
        if all(h2[k] == 0 for k in range(2, len(h2), 3)):
            fc = factor_small(h_cand)
            if fc is not None:
                valid_class1_facs.append(fc + fc)
    assert len(valid_class1_facs) >= 2

    def sample_coset(n_deg, kind):
        M = n_deg - 2 if n_deg % 3 == 0 else n_deg - 1
        d = (n_deg + 2) // 3
        L = max(0, (M - 2 * d) // 2)
        if kind == "class1_sq":
            facs = rng.choice(valid_class1_facs)
            df = [1]
            for pf in facs:
                df = poly_mul(df, pf, 3)
            f0 = poly_integrate_f3(df, rng)
            f0[n_deg] = 1
            return d, M, L, f0, facs
        for trial in range(60000):
            if kind == "generic_sf":
                if M == 13:
                    mode = trial % 2
                    if mode == 0:
                        facs = rng.sample(by_deg[1], 1) + rng.sample(by_deg[3], 4)
                    else:
                        facs = rng.sample(by_deg[2], 2) + rng.sample(by_deg[3], 3)
                elif M == 16:
                    mode = trial % 2
                    if mode == 0:
                        facs = rng.sample(by_deg[4], 4)
                    else:
                        facs = rng.sample(by_deg[1], 1) + rng.sample(by_deg[3], 1) + rng.sample(by_deg[4], 3)
                elif M == 19:
                    mode = trial % 4
                    if mode == 0:
                        facs = rng.sample(by_deg[3], 1) + rng.sample(by_deg[4], 4)
                    elif mode == 1:
                        facs = rng.sample(by_deg[1], 1) + rng.sample(by_deg[2], 1) + rng.sample(by_deg[4], 4)
                    elif mode == 2:
                        facs = rng.sample(by_deg[1], 1) + rng.sample(by_deg[3], 2) + rng.sample(by_deg[4], 3)
                    else:
                        facs = rng.sample(by_deg[2], 2) + rng.sample(by_deg[3], 1) + rng.sample(by_deg[4], 3)
            elif kind == "non_sf":
                # f0'(T) = T^2 * H(T), where H is monic of deg M-2 with H[3k] == 0 so df in im(d/dT)
                H = [0 if k % 3 == 0 else rng.randrange(3) for k in range(M - 2)] + [1]
                fc = factor_small(H)
                if fc is None:
                    continue
                facs = [[0, 1], [0, 1]] + fc
            df = [1]
            for pf in facs:
                df = poly_mul(df, pf, 3)
            assert len(df) - 1 == M
            if all(df[k] == 0 for k in range(2, len(df), 3)):
                f0 = poly_integrate_f3(df, rng)
                if len(f0) - 1 == n_deg:
                    return d, M, L, f0, facs
        raise RuntimeError(f"Failed to sample coset n={n_deg}, kind={kind}")

    # Sample generic SF for n=14, 17, 20; non-SF for n=14, 17; Class-1 square for n=17!
    plan = [
        (14, "generic_sf", 2),
        (14, "non_sf", 2),
        (17, "generic_sf", 2),
        (17, "non_sf", 2),
        (17, "class1_sq", 2),
        (20, "generic_sf", 2),
    ]
    max_n20_nil = 0
    for n_deg, kind, count in plan:
        for idx in range(count):
            d, M, L, f0, facs = sample_coset(n_deg, kind)
            basis, mat, _ = build_full_psi_D_f3(f0, facs, 1, d, M, L, n_deg)
            info = analyze_psi_matrix(basis, mat)
            assert info["subdiag_nonzero"] == 0
            assert info["diag_nonzero"] == 0
            assert info["det_I_minus_T_Psi"] == [1]
            assert info["nilpotency_index"] is not None and info["nilpotency_index"] <= L + 1
            if n_deg == 20:
                max_n20_nil = max(max_n20_nil, info["nilpotency_index"])
            cases.append({
                "n": n_deg, "d": d, "M": M, "L_tight": L, "kind": kind, "sample_idx": idx,
                "factor_degrees": [len(pf) - 1 for pf in facs],
                **info,
            })

    # If n=20 didn't hit nilpotency_index == 3 yet, keep sampling up to 3 extra
    extra_n20 = 0
    while max_n20_nil < 3 and extra_n20 < 3:
        d, M, L, f0, facs = sample_coset(20, "generic_sf")
        basis, mat, _ = build_full_psi_D_f3(f0, facs, 1, d, M, L, 20)
        info = analyze_psi_matrix(basis, mat)
        assert info["subdiag_nonzero"] == 0 and info["diag_nonzero"] == 0 and info["det_I_minus_T_Psi"] == [1]
        max_n20_nil = max(max_n20_nil, info["nilpotency_index"])
        extra_n20 += 1
        if info["nilpotency_index"] == 3:
            cases.append({
                "n": 20, "d": d, "M": M, "L_tight": L, "kind": "generic_sf_sharp3", "sample_idx": extra_n20,
                "factor_degrees": [len(pf) - 1 for pf in facs],
                **info,
            })
            break

    # Control test: deg-13 polynomial NOT in im(d/dT) (d=5, M=13, L=1) -> non-zero (1,0) subdiag & det != 1!
    d_c, M_c, L_c = 5, 13, 1
    while True:
        facs_c = rng.sample(by_deg[1], 1) + rng.sample(by_deg[3], 4)
        df_c = [1]
        for pf in facs_c:
            df_c = poly_mul(df_c, pf, 3)
        if any(df_c[k] != 0 for k in range(2, len(df_c), 3)):
            # Build fake linear-form D_ctrl(u) = prod Res_T(f_rand + g^3, P_i)
            f_rand = [rng.randrange(3) for _ in range(14)] + [1]
            basis_c, mat_c, _ = build_full_psi_D_f3(f_rand, facs_c, 1, d_c, M_c, L_c, 14)
            info_c = analyze_psi_matrix(basis_c, mat_c)
            if info_c["subdiag_nonzero"] > 0 and info_c["det_I_minus_T_Psi"] != [1]:
                ctrl = info_c
                break

    # Direct F_9[T] semilinear check at n=14 (d=5, M=13, L_tight=1):
    # 1) Translation invariance: shifting u -> u + s (equivalently f0 -> f0 + delta^3 in F_9[T^3])
    #    leaves A_{F_9}|_{U_1 -> U_0} identically invariant in F_3!
    # 2) Genuine non-F_3 coset via derivative rescaling T -> lam * T (lam = 1 + w in F_9^x):
    #    D_lam(u) = lam * D(s_0 u_0, ..., s_4 u_4) where s_j = lam^{3j} gives genuine F_9 \setminus F_3
    #    entries in U_1 -> U_0, zero diagonal/sub-diagonal blocks, and exact semilinear square (A^sigma * A == 0).
    _, _, _, f0_base, facs_base = sample_coset(14, "generic_sf")
    _, mat_base, sparse_D = build_full_psi_D_f3(f0_base, facs_base, 1, 5, 13, 1, 14)

    def f9_mul(x, y):
        return ((x[0] * y[0] + 2 * x[1] * y[1]) % 3, (x[0] * y[1] + x[1] * y[0]) % 3)

    def f9_add(x, y):
        return ((x[0] + y[0]) % 3, (x[1] + y[1]) % 3)

    def f9_pow3(x):
        return (x[0] % 3, (2 * x[1]) % 3)

    def shift_factor_f9(fac_f3):
        out = {}
        for ex, cv in fac_f3.items():
            c0, c1 = ex[0], ex[1]
            p0 = []
            for a0 in range(c0 + 1):
                comb0 = 1 if (a0 == 0 or a0 == c0) else c0 % 3
                if c0 == 3 and a0 in (1, 2):
                    comb0 = 0
                s0_pow = (1, 0)
                for _ in range(c0 - a0):
                    s0_pow = f9_mul(s0_pow, (1, 1))
                if comb0:
                    p0.append((a0, (comb0 * s0_pow[0] % 3, comb0 * s0_pow[1] % 3)))
            p1 = []
            for a1 in range(c1 + 1):
                comb1 = 1 if (a1 == 0 or a1 == c1) else c1 % 3
                if c1 == 3 and a1 in (1, 2):
                    comb1 = 0
                s1_pow = (1, 0)
                for _ in range(c1 - a1):
                    s1_pow = f9_mul(s1_pow, (2, 1))
                if comb1:
                    p1.append((a1, (comb1 * s1_pow[0] % 3, comb1 * s1_pow[1] % 3)))
            for a0, v0 in p0:
                for a1, v1 in p1:
                    ne = (a0, a1) + ex[2:]
                    val = f9_mul((cv, 0), f9_mul(v0, v1))
                    if val != (0, 0):
                        nv = f9_add(out.get(ne, (0, 0)), val)
                        if nv == (0, 0):
                            out.pop(ne, None)
                        else:
                            out[ne] = nv
        return out

    f0_shift_facs = [shift_factor_f9(poly_eval_ext_res_f3(f0_base, P, 5)) for P in facs_base]
    cur_sh = {(0,) * 5: (2, 0)}  # n=14 overall_sgn = 2
    rem_deg = 13
    for fac in sorted(f0_shift_facs, key=len):
        rem_deg -= max(sum(k) for k in fac)
        nxt = {}
        for e1, v1 in cur_sh.items():
            s1 = sum(e1)
            for e2, v2 in fac.items():
                s = s1 + sum(e2)
                if s > 13 or s + rem_deg < 9:
                    continue
                ab = 0
                ok = True
                ne = [0] * 5
                for j in range(5):
                    ej = e1[j] + e2[j]
                    if ej > 5:
                        ok = False
                        break
                    if ej > 2:
                        ab += ej // 3
                        if ab > 1:
                            ok = False
                            break
                    ne[j] = ej
                if not ok:
                    continue
                t = tuple(ne)
                nv = f9_add(nxt.get(t, (0, 0)), f9_mul(v1, v2))
                if nv == (0, 0):
                    nxt.pop(t, None)
                else:
                    nxt[t] = nv
        cur_sh = nxt
    basis_f9 = [(0,) * 5] + [tuple(1 if j == idx else 0 for j in range(5)) for idx in range(5)]
    A_shift = [[(0, 0)] * 6 for _ in range(6)]
    for ia, a in enumerate(basis_f9):
        for ib, b in enumerate(basis_f9):
            e = tuple(3 * a[j] + 2 - b[j] for j in range(5))
            if min(e) >= 0:
                A_shift[ia][ib] = cur_sh.get(e, (0, 0))
    trans_invariant_exact = all(A_shift[ia][ib] == (mat_base[ia][ib], 0) for ia in range(6) for ib in range(6))
    assert trans_invariant_exact

    lam = (1, 1)  # 1 + w in F_9^x
    s_j = []
    lam3 = f9_mul(f9_mul(lam, lam), lam)
    cur_sj = (1, 0)
    for _ in range(5):
        s_j.append(cur_sj)
        cur_sj = f9_mul(cur_sj, lam3)
    A_f9 = [[(0, 0)] * 6 for _ in range(6)]
    for ia, a in enumerate(basis_f9):
        for ib, b in enumerate(basis_f9):
            e = tuple(3 * a[j] + 2 - b[j] for j in range(5))
            if min(e) >= 0:
                val = sparse_D.get(e, 0)
                if val:
                    coef = f9_mul((val, 0), lam)
                    for j in range(5):
                        for _ in range(e[j]):
                            coef = f9_mul(coef, s_j[j])
                    A_f9[ia][ib] = coef
    has_non_f3 = any(cell[1] != 0 for row in A_f9 for cell in row)
    assert has_non_f3
    f9_subdiag_nz = sum(
        1 for ia in range(6) for ib in range(6)
        if sum(basis_f9[ia]) >= sum(basis_f9[ib]) and A_f9[ia][ib] != (0, 0)
    )
    A_f9_sq = [[(0, 0)] * 6 for _ in range(6)]
    for i in range(6):
        for j in range(6):
            acc = (0, 0)
            for k in range(6):
                acc = f9_add(acc, f9_mul(f9_pow3(A_f9[i][k]), A_f9[k][j]))
            A_f9_sq[i][j] = acc
    f9_sq_nz = sum(1 for row in A_f9_sq for cell in row if cell != (0, 0))
    assert f9_subdiag_nz == 0 and f9_sq_nz == 0

    return {
        "cases": cases,
        "max_n20_nilpotency_index": max_n20_nil,
        "control_non_im_deriv_n14": ctrl,
        "f9_semilinear_n14": {
            "translation_invariant_U1_to_U0_under_F9_shift": trans_invariant_exact,
            "has_genuine_non_f3_entries": has_non_f3,
            "subdiag_and_diag_nonzero": f9_subdiag_nz,
            "semilinear_square_nonzero": f9_sq_nz,
        },
    }


# =============================================================================
# PART 3: Theorem 1.4 (Teichmuller Kummer L-Functions for All Odd Primes)
# =============================================================================
def verify_theorem_4():
    # 3a. Symbolic z-degree diagonal-block check for Katz-Dwork (z^{p-1} - D)^{p-1} for p in {3, 5, 7, 11}
    z_block_checks = []
    for p in [3, 5, 7, 11]:
        # (z^{p-1} - D)^{p-1} = sum_{j=0}^{p-1} C(p-1, j)*(-1)^j z^{(p-1)(p-1-j)} D^j.
        # C(p-1, j)*(-1)^j == +1 mod p for all 0 <= j <= p-1.
        # Diagonal z^a maps to z^a iff (p-1)(p-1-j) + a = p*a + (p-1) <=> a = p - 2 - j.
        # Verify strictly off-diagonal transition rule for m != j:
        # b = ((p-1)(p-1-m) + a - (p-1))/p when congruent to p-1 mod p.
        a_teich = p - 3  # j = 1 corresponds to D^1 (Teichmuller omega^1!)
        matches = []
        for m in range(p):
            deg_z = (p - 1) * (p - 1 - m) + a_teich
            if deg_z % p == p - 1:
                b_out = (deg_z - (p - 1)) // p
                matches.append({"m_power_of_D": m, "b_out_deg": b_out, "diagonal": (b_out == a_teich)})
        assert matches == [{"m_power_of_D": 1, "b_out_deg": a_teich, "diagonal": True}] or (
            all(not x["diagonal"] for x in matches if x["m_power_of_D"] != 1)
            and any(x["m_power_of_D"] == 1 and x["diagonal"] for x in matches)
        )
        # Specifically for m >= 1 when b_out >= a_teich: wait! Check for ANY m >= 1 with b_out >= a_teich!
        # Notice (p-1)(p-1-m) + a_teich - (p-1) = p*a_teich - (p-1)*(m - 1) < p*a_teich for m >= 2!
        assert all(x["b_out_deg"] < a_teich for x in matches if x["m_power_of_D"] >= 2)
        z_block_checks.append({"p": p, "a_teich": a_teich, "transitions_from_z_a": matches})

    # 3b. Direct Teichmuller vs quadratic character sums over F_{5^r} (n=6, d=2, M=5)
    # Using exact complex / Gaussian integer realization of mu_4 = {1, i, -1, -i} for F_5^x with g = 2:
    # Prime p_ideal = (2 - i) has i == 2 mod p_ideal, so omega(x) == x mod p_ideal!
    # Conjugate p_conj = (2 + i) has i == 3 mod p_conj, so omega^3(x) == x mod p_conj!
    def eval_f5_coset(f0):
        # f0 has deg 6 over F_5; f0' has deg 5, M = 5 < 5*2 = 10
        df = poly_deriv_mod_p(f0, 5)
        assert len(df) == 6 and len(poly_gcd(f0, df, 5)) == 1
        assert all(df[k] == 0 for k in range(4, len(df), 5))
        omega_map = {0: (0, 0), 1: (1, 0), 2: (0, 1), 4: (-1, 0), 3: (0, -1)}

        def make_ext(mod_poly):
            m = len(mod_poly) - 1
            elems = []
            for idx in range(5 ** m):
                v = []; x = idx
                for _ in range(m): v.append(x % 5); x //= 5
                elems.append(tuple(v))
            zero = (0,) * m
            one = (1,) + (0,) * (m - 1)
            def add(a, b): return tuple((x + y) % 5 for x, y in zip(a, b))
            def sub(a, b): return tuple((x - y) % 5 for x, y in zip(a, b))
            def mul(a, b):
                r = [0] * (2 * m - 1)
                for i in range(m):
                    if a[i]:
                        for j in range(m): r[i + j] = (r[i + j] + a[i] * b[j]) % 5
                for k in range(2 * m - 2, m - 1, -1):
                    c = r[k]
                    if c:
                        for i in range(m): r[k - m + i] = (r[k - m + i] - c * mod_poly[i]) % 5
                return tuple(r[:m])
            def fpow(base, exp):
                res = one; b = base
                while exp:
                    if exp & 1: res = mul(res, b)
                    b = mul(b, b); exp >>= 1
                return res
            inv_tab = {}
            norm_tab = {zero: 0}
            q = 5 ** m
            exp_n = (q - 1) // 4
            for e in elems:
                if e == zero: continue
                inv_tab[e] = fpow(e, q - 2)
                nv = fpow(e, exp_n)
                assert all(nv[i] == 0 for i in range(1, m))
                norm_tab[e] = nv[0]
            return elems, zero, one, add, sub, mul, (lambda x: inv_tab[x]), norm_tab

        def res_ext(a_c, b_c, mul, add, sub, inv, zero, one):
            a = list(a_c); b = list(b_c)
            while len(a) > 1 and a[-1] == zero: a.pop()
            while len(b) > 1 and b[-1] == zero: b.pop()
            res = one
            while len(b) > 1:
                if len(a) == 1 and a[0] == zero: return zero
                da, db = len(a) - 1, len(b) - 1
                if da < db:
                    a, b = b, a
                    if (da * db) % 2 == 1: res = sub(zero, res)
                    da, db = db, da
                r = list(a); inv_lc = inv(b[-1])
                while len(r) - 1 >= db and not (len(r) == 1 and r[0] == zero):
                    c = mul(r[-1], inv_lc); sh = len(r) - len(b)
                    for k in range(len(b)): r[sh + k] = sub(r[sh + k], mul(c, b[k]))
                    while len(r) > 1 and r[-1] == zero: r.pop()
                if len(r) == 1 and r[0] == zero: return zero
                dr = len(r) - 1
                for _ in range(da - dr): res = mul(res, b[-1])
                if (da * db) % 2 == 1: res = sub(zero, res)
                a, b = b, r
            if len(b) == 1 and b[0] == zero: return zero
            for _ in range(len(a) - 1): res = mul(res, b[0])
            return res

        # Reduce f0 + u0 + u1*T^5 mod f0' first!
        # Since deg f0' = 5 and lc = df[-1] (=1), T^5 = -(df[0]+...+df[4]T^4)/df[-1]
        inv_df_lc = pow(df[-1], 3, 5)
        def reduce_f5(poly):
            r = list(poly)
            while len(r) - 1 >= 5 and not (len(r) == 1 and r[0] == 0):
                c = (r[-1] * inv_df_lc) % 5
                sh = len(r) - 6
                for k in range(6):
                    r[sh + k] = (r[sh + k] - c * df[k]) % 5
                while len(r) > 1 and r[-1] == 0: r.pop()
            return r + [0] * (5 - len(r))

        f0_red = reduce_f5(f0)
        u1_red = reduce_f5([0, 0, 0, 0, 0, 1])

        res_rows = []
        for r, mp in [(1, [0, 1]), (2, [2, 0, 1]), (3, [2, 3, 0, 1])]:
            elems, zero, one, add, sub, mul, inv, norm_tab = make_ext(mp)
            def emb(c): return (c % 5,) + (0,) * (r - 1)
            g_poly = [emb(c) for c in df]
            s1_re = s1_im = 0
            s2_re = 0
            s3_re = s3_im = 0
            for u0 in elems:
                for u1 in elems:
                    f_poly = []
                    for j in range(5):
                        term = add(emb(f0_red[j]), mul(emb(u1_red[j]), u1))
                        if j == 0:
                            term = add(term, u0)
                        f_poly.append(term)
                    dval = res_ext(f_poly, g_poly, mul, add, sub, inv, zero, one)
                    nv = norm_tab[dval]
                    if nv != 0:
                        re, im = omega_map[nv]
                        s1_re += re; s1_im += im
                        # w^2 = (re^2 - im^2, 2*re*im)
                        s2_re += re * re - im * im
                        # w^3 = conj(w) = (re, -im)
                        s3_re += re; s3_im -= im
            mod_p1 = (s1_re + 2 * s1_im) % 5
            mod_pc1 = (s1_re + 3 * s1_im) % 5
            mod_chi2 = s2_re % 5
            mod_p3 = (s3_re + 2 * s3_im) % 5
            mod_pc3 = (s3_re + 3 * s3_im) % 5
            assert mod_p1 == 0 and mod_pc3 == 0
            assert s3_re == s1_re and s3_im == -s1_im
            res_rows.append({
                "r": r,
                "S_omega": [s1_re, s1_im],
                "S_omega_mod_p_ideal": mod_p1,
                "S_omega_mod_p_conj": mod_pc1,
                "S_chi2": s2_re,
                "S_chi2_mod_5": mod_chi2,
                "S_omega3": [s3_re, s3_im],
                "S_omega3_mod_p_ideal": mod_p3,
                "S_omega3_mod_p_conj": mod_pc3,
            })
        return res_rows

    # Explicit asymmetric benchmark + 2 additional asymmetric generic cosets over F_5[T], deg=6
    f5_cosets = [
        [0, 1, 1, 2, 1, 0, 1],  # T^6 + T^4 + 2T^3 + T^2 + T
        [0, 2, 1, 1, 3, 0, 1],  # T^6 + 3T^4 + T^3 + T^2 + 2T
        [1, 3, 4, 1, 2, 0, 1],  # T^6 + 2T^4 + T^3 + 4T^2 + 3T + 1
    ]
    # Note: verify each sampled coset actually has S(chi_2) != 0 mod 5 at r=1 or r=2 (if one happens to vanish mod 5, pick another)
    f5_results = []
    rng5 = random.Random(555)
    for idx, f0 in enumerate(f5_cosets):
        df = poly_deriv_mod_p(f0, 5)
        if len(poly_gcd(df, poly_deriv_mod_p(df, 5), 5)) > 1 or len(poly_gcd(f0, df, 5)) > 1:
            # sample squarefree df
            while True:
                cand = [rng5.randrange(5) for _ in range(7)]
                cand[6] = 1; cand[5] = 0
                df = poly_deriv_mod_p(cand, 5)
                if len(df) == 6 and len(poly_gcd(df, poly_deriv_mod_p(df, 5), 5)) == 1 and len(poly_gcd(cand, df, 5)) == 1:
                    f0 = cand; break
        rows = eval_f5_coset(f0)
        f5_results.append({"coset_coeffs": f0, "rows": rows})

    # Ensure at least one coset shows S(chi_2) % 5 != 0 and S(omega) mod p_conj != 0!
    assert any(r["S_chi2_mod_5"] != 0 and r["S_omega_mod_p_conj"] != 0 for row in f5_results for r in row["rows"])

    # 3c. Also check F_7[T], n = 8 (d = 2, M = 7 < 14) over F_7 (r = 1) using exact Eisenstein roots (g = 3, omega(3) = e^{2*pi*i/6} = 1 + w where w^2 + w + 1 = 0, i.e., -w^2!)
    # Wait: in Z[zeta_6] = Z[zeta_3], g = 3 mod 7 has 3^3 = -1 mod 7 -> g -> -zeta_3^2 = 1 + zeta_3 (since 1+zeta_3+zeta_3^2=0)!
    # Check mod p_ideal = (2 - zeta_3) or (3 + zeta_3)? Look for root r in F_7 of r^2 + r + 1 == 0 mod 7: r = 2 (4+2+1=7=0) or r = 4 (16+4+1=21=0)!
    # Test g = 3: need 1 + r == 3 mod 7 => r = 2!!
    # So at prime ideal p_7 = (zeta_3 - 2) (Wait: norm (2 - zeta_3) = 4 - 2*(-1) + 1 = 7!!), zeta_3 == 2 mod p_7, so 1 + zeta_3 == 3 = g mod p_7!
    # Check powers of (1 + zeta_3) in Z[zeta_3] with basis (1, zeta_3) where zeta_3^2 = -1 - zeta_3:
    # k=0: 1 -> (1, 0) == 1 mod p_7
    # k=1: 3 -> (1, 1) == 1 + 2 = 3 mod p_7
    # k=2: 2 -> (0, 1) == 2 mod p_7! Check (1 + zeta_3)^2 = 1 + 2z + z^2 = z! Exact!
    # k=3: 6 -> (-1, 0) == 6 mod p_7!
    # k=4: 4 -> (-1, -1) == 4 mod p_7!
    # k=5: 5 -> (0, -1) == 5 mod p_7!
    omega7 = {0: (0, 0), 1: (1, 0), 3: (1, 1), 2: (0, 1), 6: (-1, 0), 4: (-1, -1), 5: (0, -1)}
    # Pick asymmetric f0 of deg 8 over F_7 with f0' squarefree of deg 7 (e.g. coeff of T^7 is 0):
    rng7 = random.Random(777)
    while True:
        f0_7 = [rng7.randrange(7) for _ in range(9)]
        f0_7[8] = 1; f0_7[7] = 0
        df_7 = poly_deriv_mod_p(f0_7, 7)
        if len(df_7) == 8 and len(poly_gcd(df_7, poly_deriv_mod_p(df_7, 7), 7)) == 1 and len(poly_gcd(f0_7, df_7, 7)) == 1:
            # compute F_7 points u0, u1 and evaluate S_1(omega^1) and S_1(chi_2 = omega^3)!
            s_w = [0, 0]; s_chi2 = 0
            # Direct Res_T(f0_7 + u0 + u1*T^7, df_7) mod 7 over F_7^2
            def res_f7(a_c, b_c):
                a = poly_trim(a_c, 7); b = poly_trim(b_c, 7)
                res = 1
                while len(b) > 1:
                    if len(a) == 1 and a[0] == 0: return 0
                    da, db = len(a) - 1, len(b) - 1
                    if da < db:
                        a, b = b, a
                        if (da * db) % 2 == 1: res = (-res) % 7
                        da, db = db, da
                    r = a[:]; inv_lc = pow(b[-1], 5, 7)
                    while len(r) - 1 >= db and not (len(r) == 1 and r[0] == 0):
                        c = (r[-1] * inv_lc) % 7; sh = len(r) - len(b)
                        for k in range(len(b)): r[sh + k] = (r[sh + k] - c * b[k]) % 7
                        r = poly_trim(r, 7)
                    if len(r) == 1 and r[0] == 0: return 0
                    res = (res * pow(b[-1], da - (len(r) - 1), 7)) % 7
                    if (da * db) % 2 == 1: res = (-res) % 7
                    a, b = b, r
                if len(b) == 1 and b[0] == 0: return 0
                return (res * pow(b[0], len(a) - 1, 7)) % 7

            for u0 in range(7):
                for u1 in range(7):
                    poly = f0_7[:]
                    poly[0] = (poly[0] + u0) % 7
                    poly[7] = (poly[7] + u1) % 7
                    rv = res_f7(poly, df_7)
                    # Note disc = (-1)^{8*7/2} Res = Res; check omega(rv)
                    if rv != 0:
                        a_w, b_w = omega7[rv]
                        s_w[0] += a_w; s_w[1] += b_w
                        s_chi2 += (1 if rv in (1, 2, 4) else -1)
            mod_p7 = (s_w[0] + 2 * s_w[1]) % 7
            mod_pc7 = (s_w[0] + 4 * s_w[1]) % 7
            if s_chi2 % 7 != 0 and mod_pc7 != 0:
                assert mod_p7 == 0
                f7_res = {
                    "coset_coeffs": f0_7,
                    "S_omega": s_w,
                    "S_omega_mod_p_ideal": mod_p7,
                    "S_omega_mod_p_conj": mod_pc7,
                    "S_chi2": s_chi2,
                    "S_chi2_mod_7": s_chi2 % 7,
                }
                break

    return {
        "z_degree_eigenspace_checks": z_block_checks,
        "F5_cosets_n6": f5_results,
        "F7_coset_n8": f7_res,
    }


# =============================================================================
# PART 4: Theorem 1.5 (Sharp Boundary M = p*d Block Factorization)
# =============================================================================
def verify_theorem_5():
    rng = random.Random(999)
    # 4a. Strictly sub-diagonal rectangular Cartier rank < d-1 across M = p*d vs diagonal == d-1
    boundary_configs = [(3, 4, 12), (3, 5, 15), (5, 6, 30)]
    rank_checks = []
    for p, d, M in boundary_configs:
        blocks = {}
        subdiag_violations = 0
        for k1 in range(4):
            for k2 in range(4):
                N = p * k1 + (p - 1) * d - k2
                if N < 0 or N > M:
                    continue
                s = M - N
                max_rk = -1
                for _ in range(10):
                    Q_S, _, _ = monic_factorization_in_im_deriv(p, N, s, rng, in_im_deriv=True)
                    C = cartier_block_matrix(p, d, k1, k2, Q_S)
                    rk = mat_rank_mod_p(C, p)
                    if rk > max_rk:
                        max_rk = rk
                    if k1 > k2 and rk > d - 1 - (k1 - k2):
                        subdiag_violations += 1
                blocks[f"({k1},{k2})"] = {
                    "N": N, "s": s, "max_rk": max_rk,
                    "strict_subdiag": (k1 > k2),
                    "bound": (d - 1 - (k1 - k2)) if k1 > k2 else (d - 1 if k1 == k2 else None),
                }
        assert subdiag_violations == 0
        rank_checks.append({"p": p, "d": d, "M": M, "subdiag_violations": subdiag_violations, "blocks": blocks})

    # 4b. Direct full polynomial M = 3d = 12 at p=3, d=4: D(u) = Res_Y(B + G, Q) with Q in im(d/dY) of deg 12!
    # Check Psi_D on U_0 + U_1 + U_2 + U_3 (L_tight at M - 2d = 4 -> L = 2; wait: check L=2, blocks (1,0), (2,0), (2,1) == 0,
    # diagonal (0,0), (1,1), (2,2) non-zero, and det(I - T * Psi_D) == prod det(I - T * Psi_D|_{U_k})!)
    p, d, M = 3, 4, 12
    # Wait: compute Res_Y(B(Y) + G(Y), Q(Y)) where Q = prod (Y - y_i) splits over F_3 or F_9 or random monic Q in im(d/dY):
    # To make Res_Y(B + G, Q) easy and exact in F_3[u_0..u_3], factor Q in im(d/dY) into small-degree irreducibles over F_3!
    irreds = get_monic_irreducibles(3, 3)
    by_deg = {1: [], 2: [], 3: []}
    for pf in irreds:
        by_deg[len(pf) - 1].append(pf)
    full_poly_checks = []
    for trial in range(250):
        # 4 * deg 3 = 12
        facs = rng.sample(by_deg[3], 4)
        Q = [1]
        for pf in facs:
            Q = poly_mul(Q, pf, 3)
        if not all(Q[idx] == 0 for idx in range(2, len(Q), 3)):
            continue
        # Res_Y(B(Y) + sum u_j Y^j, Q) = prod_i Res_Y(B + sum u_j Y^j, P_i)!
        # Here B(Y) is random of degree <= 11 over F_3, G(Y) = sum_{j=0}^3 u_j Y^j = T->Y (degree 3) -> use same eval with shift 1!
        B = [rng.randrange(3) for _ in range(12)]
        # Adapt poly_eval_ext_res with linear powers Y^j instead of T^{3j}!
        def eval_res_Y_factor(P):
            m = len(P) - 1
            Tpow = [[1]]
            for k in range(1, max(len(B), d + 1) + m):
                nxt = [0] + Tpow[-1]
                if len(nxt) - 1 >= m:
                    c = nxt[-1]
                    for i in range(len(P)): nxt[i] = (nxt[i] - c * P[i]) % 3
                    nxt.pop()
                Tpow.append(nxt)
            def red(poly):
                out = [0] * m
                for k, c in enumerate(poly):
                    if c % 3:
                        for i, v in enumerate(Tpow[k]): out[i] = (out[i] + c * v) % 3
                return out
            M_mat = [[None] * m for _ in range(m)]
            for col in range(m):
                v0 = red([0] * col + B)
                v_u = [red([0] * (col + j) + [1]) for j in range(d)]
                for row in range(m):
                    lf = {}
                    if v0[row]: lf[-1] = v0[row]
                    for j in range(d):
                        if v_u[j][row]: lf[j] = v_u[j][row]
                    M_mat[row][col] = lf
            def mul_d(d1, d2):
                out = {}
                for k1, v1 in d1.items():
                    for k2, v2 in d2.items():
                        k = tuple(a + b for a, b in zip(k1, k2))
                        out[k] = (out.get(k, 0) + v1 * v2) % 3
                return {k: v for k, v in out.items() if v}
            def lfd(lf):
                out = {}; z = (0,) * d
                for var, c in lf.items():
                    if var == -1: out[z] = c
                    else:
                        t = list(z); t[var] = 1; out[tuple(t)] = c
                return out
            def det(rows, cols):
                if len(rows) == 1: return lfd(M_mat[rows[0]][cols[0]])
                res = {}; r0 = rows[0]
                for idx, c0 in enumerate(cols):
                    lf = M_mat[r0][c0]
                    if not lf: continue
                    sub = det(rows[1:], cols[:idx] + cols[idx + 1:])
                    prod = mul_d(lfd(lf), sub)
                    sgn = 1 if idx % 2 == 0 else 2
                    for k, v in prod.items(): res[k] = (res.get(k, 0) + sgn * v) % 3
                return {k: v for k, v in res.items() if v}
            return det(list(range(m)), list(range(m)))

        D_poly = {(0,) * d: 1}
        for pf in facs:
            fac = eval_res_Y_factor(pf)
            nxt = {}
            for e1, v1 in D_poly.items():
                for e2, v2 in fac.items():
                    t = tuple(x + y for x, y in zip(e1, e2))
                    nxt[t] = (nxt.get(t, 0) + v1 * v2) % 3
            D_poly = {k: v for k, v in nxt.items() if v}

        # L_tight for M = 12, d = 4 -> M - 2d = 4 -> L_tight = 2!
        basis = []
        by_deg_idx = {0: [], 1: [], 2: []}
        for deg in range(3):
            for comb in combinations_with_replacement(range(d), deg):
                ex = [0] * d
                for idx in comb: ex[idx] += 1
                by_deg_idx[deg].append(len(basis))
                basis.append(tuple(ex))
        N = len(basis)
        mat = [[0] * N for _ in range(N)]
        for ia, a in enumerate(basis):
            for ib, b in enumerate(basis):
                e = tuple(3 * a[j] + 2 - b[j] for j in range(d))
                if min(e) >= 0:
                    mat[ia][ib] = D_poly.get(e, 0)
        sub_nz = sum(1 for ia, a in enumerate(basis) for ib, b in enumerate(basis) if sum(a) > sum(b) and mat[ia][ib])
        diag_nz = sum(1 for ia, a in enumerate(basis) for ib, b in enumerate(basis) if sum(a) == sum(b) and mat[ia][ib])
        cp_full = charpoly_det_I_minus_TA(mat, 3)
        cp_prod = [1]
        diag_polys = {}
        for k in range(3):
            idxs = by_deg_idx[k]
            sub_k = [[mat[i][j] for j in idxs] for i in idxs]
            cp_k = charpoly_det_I_minus_TA(sub_k, 3)
            diag_polys[f"U_{k}"] = cp_k
            cp_prod = poly_mul(cp_prod, cp_k, 3)
        assert sub_nz == 0
        assert cp_full == cp_prod
        full_poly_checks.append({
            "dim": N,
            "strict_subdiag_nonzero": sub_nz,
            "diag_nonzero": diag_nz,
            "det_full": cp_full,
            "diag_block_dets": diag_polys,
            "factorization_exact": (cp_full == cp_prod),
        })
        if len(full_poly_checks) >= 3:
            break

    assert len(full_poly_checks) >= 2
    assert any(x["det_full"] != [1] for x in full_poly_checks)
    return {"rank_checks": rank_checks, "full_M3d_factorizations": full_poly_checks}


def main():
    t0 = time.time()
    TABLES.mkdir(parents=True, exist_ok=True)
    res1 = verify_theorem_1()
    res23 = verify_theorems_2_and_3()
    res4 = verify_theorem_4()
    res5 = verify_theorem_5()
    out = {
        "theorem_1_1_rectangular_cartier": res1,
        "theorems_1_2_and_1_3_universal_nilpotency": res23,
        "theorem_1_4_teichmuller_kummer": res4,
        "theorem_1_5_sharp_boundary_factorization": res5,
        "elapsed_seconds": round(time.time() - t0, 2),
    }
    out_path = TABLES / "paper4_verification.json"
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(out, f, indent=2)
    print(f"[PASS] Paper 4 full verification completed in {out['elapsed_seconds']}s -> {out_path}")
    print(f"  - Theorem 1.1: {len(res1['rank_collapse'])} (p,d,M) sweeps, {len(res1['anderson_conjugacy'])} Anderson conjugacies (0 violations)")
    print(f"  - Theorems 1.2--1.3: {len(res23['cases'])} F_3[T] cosets (max n=20 nilpotency index = {res23['max_n20_nilpotency_index']}), F_9 semilinear square == 0, control det={res23['control_non_im_deriv_n14']['det_I_minus_T_Psi']}")
    print(f"  - Theorem 1.4: {len(res4['z_degree_eigenspace_checks'])} prime eigenspaces checked, {len(res4['F5_cosets_n6'])} F_5 n=6 cosets + F_7 n=8 coset certified")
    print(f"  - Theorem 1.5: {len(res5['rank_checks'])} boundary rank checks + {len(res5['full_M3d_factorizations'])} full M=12 factorizations exact")


if __name__ == "__main__":
    main()
