# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Gy’s Conjecture 5.1 on coefficient nonnegativity of complete homogeneous triple-product differences

## Original statement

    For every strongly $q$-log-concave sequence of real polynomials and all integers $n,p,j$ with $1\le j\le p\le n$, the polynomial
    $$
    H_x^{n,p,j}(q)
    = h_{n-p}(X_p) h_{p-j}(X_j) h_{n-j}(X_{j+1})
      - h_{n-p}(X_{p+1}) h_{p-j}(X_{j+1}) h_{n-j}(X_j).
    $$
    has nonnegative coefficients, that is, $[q^k]H_x^{n,p,j}(q)\ge 0$ for every integer $k\ge 0$.

## Source or original work

    René Gy, On Certain Products of Three Stirling Numbers, Integers 26 (2026), A108, Section 5, printed page 15, the complete homogeneous part of Conjecture 5.1. DOI 10.5281/zenodo.22082106.

## Definitions and assumptions

    Let $(x_k)_{k\ge 0}$ be a sequence in $\mathbb{R}[q]$. Write $f\le_q g$ if every coefficient of $g-f$ is nonnegative. The strong $q$-log-concavity hypothesis is the displayed condition in Section 5, with the left index shifted by one.
    $$
    x_{i+1}x_r \ge_q x_i x_{r+1}
    \qquad\text{for all }0\le i\le r.
    $$
    
    The term $x_0$ supplies the predecessor in this condition. For each $m\ge 1$, put $X_m=(x_1,\ldots,x_m)$. The complete homogeneous symmetric polynomial of degree $d\ge 1$ evaluated at this prefix is
    $$
    h_d(X_m)=\sum_{1\le a_1\le\cdots\le a_d\le m}
                     \prod_{v=1}^{d} x_{a_v}.
    $$
    For $d=0$, put $h_0(X_m)=1$.
