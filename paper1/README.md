# Supplementary Code & Reproducibility Package — Paper 1

**Manuscript:** *Universal Mod-$p$ Norm-Discriminant Congruences, $3$-adic Rigidity, and Conditional Squarefree Densities in $\mathbb{F}_q[T^p]$-Cosets*  
**Author:** Amir Hossein Vahedi (Independent Researcher; ORCID: `0009-0006-4036-7052`; `work.vahedi@gmail.com`)

## Contents

- `fq_goldbach_and_cosets.cpp`: Self-contained C++17/OpenMP polynomial sieve over $\mathbb{F}_3[T]$ ($\deg \le 16$, $3^{16} = 43{,}046{,}721$ monic polynomials) and $\mathbb{F}_5[T]$ ($\deg \le 9$, $5^9 = 1{,}953{,}125$ monic polynomials). Certifies Gauss necklace counts $I_q(d)$ and exact Möbius identities, verifies Binary Goldbach + exact singular-series residuals via multidimensional radix-$q$ DFT, and computes complete 3-class $\mathbb{F}_q[T^p]$-coset statistics, Orlik–Solomon/random-angle benchmarks, and exact diagonal/off-diagonal decompositions.
- `char3_congruence_and_monomials.cpp`: Self-contained C++17/OpenMP program computing (i) exact $S(f_0) \bmod 9$ and $3$-adic valuation $v_3(S(f_0))$ distributions across all $155{,}001$ cosets of $\mathbb{F}_3[T]$ ($2 \le n \le 16$), including Class-1 $9 \mid S(f_0)$ verification (`135/135` for $7 \le n \le 15$), (ii) an exact polynomial sieve over $\mathbb{F}_9[T] = (\mathbb{F}_3[\omega]/(\omega^2+1))[T]$ up to degree $8$ ($9^8 = 43{,}046{,}721$ monic polynomials, $73{,}071$ $\mathbb{F}_9[T^3]$-cosets), and (iii) exact symbolic multivariate determinant monomial attribution for $\operatorname{Res}_Y(H, B + G) \in \mathbb{F}_3[u_0, \dots, u_{d-1}]$.
- `verify_paper1.py`: Pure Python 3 (stdlib only) independent audit verifying every C++ output, the prime $p = 5$ norm-discriminant congruence (`0/125` nonzero at $n = 6, 7$), exact $n = 6$ Frobenius characteristic polynomials $P_{f_0}(T) \equiv 1 \pmod 3$ over $\mathbb{F}_3, \mathbb{F}_9, \mathbb{F}_{27}$, exterior-power Cartier matrix vanishing $\bigwedge^3 C_5(Q) = 0$ on $\operatorname{im}(d/dY)$, conditional squarefree density Euler products $\prod_P(1 - \frac{1}{|P|(|P|+1)})$ for $q \in \{3, 5, 7, 9\}$, and brute-force factorization over $\mathbb{F}_9[T]$ at $n = 4$.
- `reproduce.sh`: Single-command build, run, verify, and clean script (compiles inside a temporary directory and leaves zero binaries behind).
- `tables/`: Generated and verified JSON tables (`fq_goldbach_and_cosets.json`, `char3_congruence_and_monomials.json`, `paper1_summary.json`).

## Requirements

- `g++` with C++17 and OpenMP support (tested with `g++ 13.3.0`).
- `python3` (standard library only; tested with `Python 3.12.3`).

## One-Command Reproduction

```bash
bash reproduce.sh
```

Typical wall-clock runtime on a modern multi-core CPU: ~20 seconds total.
