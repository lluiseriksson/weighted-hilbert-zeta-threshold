"""Rigorous engine for YM-278 (Hilbert's inequality with unshifted power weights).

All real numbers are handled either as exact rationals (fractions.Fraction) or as
rigorous Arb balls (python-flint), always constructed from integers. No binary
floating point literal or conversion is used anywhere (audited by
verify_zero_float.py).

Notation (see paper/main.tex):
  C(v)      = pi / sin(pi v)
  G_v(n)    = sum_{m>=1} (n/m)^v / (n+m-1)
  J(v,a)    = int_0^2 x^(v-1) (1+x)^(a-1) dx
"""
from fractions import Fraction as Q
from flint import arb, acb, ctx

ctx.prec = 160
PI = arb.pi()
ONE = arb(1)


def A(x):
    """Exact rational (or int) to Arb ball (exact when the denominator is a power of 2)."""
    if isinstance(x, arb):
        return x
    x = Q(x)
    return arb(x.numerator) / arb(x.denominator)


def C(v):
    v = A(v)
    return PI / (PI * v).sin()


def zeta1(v):
    """zeta(1+v) for v>0."""
    return (ONE + A(v)).zeta()


def to_q_upper(x):
    """Rational upper bound of an Arb ball."""
    m, e = x.upper().man_exp()
    return Q(int(m)) * (Q(2) ** int(e))


def to_q_lower(x):
    m, e = x.lower().man_exp()
    return Q(int(m)) * (Q(2) ** int(e))


def binom_q(b, k):
    """Generalized binomial coefficient binom(b, k) for rational b, exactly."""
    c = Q(1)
    for j in range(k):
        c = c * (b - j) / (j + 1)
    return c


def geometric_tail_bound(first_abs, y, ratio_bound):
    """Bound for sum_{j>=0} t_j when |t_0| <= first_abs and |t_{j+1}/t_j| <= ratio_bound*|y|.

    Implements the house rule: assert |y| < 1 and r = max(1, ratio_bound) * |y|.
    """
    y = Q(y)
    assert abs(y) < 1
    r = max(Q(1), Q(ratio_bound)) * abs(y)
    assert r < 1
    return Q(first_abs) / (1 - r)


# ---------------------------------------------------------------------------
# integrals int_0^{1/2} x^(v-1) (1+x)^(b-1) dx by an exact series with rigorous tail
# ---------------------------------------------------------------------------
def int_0_half(v, b, K=None):
    """Enclosure of int_0^{1/2} x^(v-1)(1+x)^(b-1) dx, v>0, b rational in [-1, 8].

    Series: sum_k binom(b-1,k) (1/2)^(k+v)/(k+v).  For k >= K0 >= |b|+1 the ratio
    |binom(b-1,k+1)/binom(b-1,k)| = |b-1-k|/(k+1) <= 1, and (k+v)/(k+1+v) <= 1, so the
    tail is geometric with y = 1/2 and ratio_bound = 1.
    """
    b = Q(b)
    vv = A(v)
    if K is None:
        K = 200
    assert K >= abs(b) + 2
    half_v = (ONE / 2) ** vv
    s = arb(0)
    c = Q(1)
    for k in range(K):
        s += A(c * Q(1, 2 ** k)) * half_v / (k + vv)
        c = c * (b - 1 - k) / (k + 1)
    cK = abs(c)
    assert cK == abs(binom_q(b - 1, K))
    # |t_K| <= cK (1/2)^K / K  (since (1/2)^v <= 1 and K+v >= K)
    tail = geometric_tail_bound(cK * Q(1, 2 ** K) / K, Q(1, 2), 1)
    return s + arb(0, A(tail))


def _analytic_pow_integrand(v, b, lo_sing=False):
    va = acb(A(v))
    ba = acb(A(b))

    def f(t, analytic):
        if analytic and not (t.real > 0):
            return acb("nan")
        return t ** (va - 1) * (1 + t) ** (ba - 1)
    return f


def int_seg(v, b, lo, hi):
    """Enclosure of int_lo^hi x^(v-1)(1+x)^(b-1) dx for 0 < lo < hi (Arb integration)."""
    r = acb.integral(_analytic_pow_integrand(v, b), acb(A(lo)), acb(A(hi)))
    return r.real


def J01(v, b):
    return int_0_half(v, b) + int_seg(v, b, Q(1, 2), 1)


def J12(v, b):
    return int_seg(v, b, 1, 2)


def J(v, b):
    return J01(v, b) + J12(v, b)


def I01(b):
    """int_0^1 [(1+x)^(b-1) - (1+x)^(-1)]/x dx, b in [0,1]."""
    b = Q(b)
    K = 200
    s = Q(0)
    c = Q(1)
    for k in range(1, K):
        c = c * (b - k) / k          # c = binom(b-1, k)
        s += (c - (-1) ** k) * Q(1, 2 ** k) / k
    cK = abs(c * (b - K) / K) + 1    # |binom(b-1,K)| + 1
    tail = geometric_tail_bound(cK * Q(1, 2 ** K) / K, Q(1, 2), 1)
    bb = acb(A(b))

    def f(t, analytic):
        if analytic and not (t.real > 0):
            return acb("nan")
        return ((1 + t) ** (bb - 1) - 1 / (1 + t)) / t
    seg = acb.integral(f, acb(1) / 2, acb(1)).real
    return A(s) + arb(0, A(tail)) + seg


def I12(us, b):
    """int_1^2 x^(us-1) [(1+x)^(b-1) - (1+x)^(-1)] dx."""
    return int_seg(us, b, 1, 2) - int_seg(us, 0, 1, 2)


# ---------------------------------------------------------------------------
# upper bound for G_v(n) uniformly for v in [a,b] (finite n)
# ---------------------------------------------------------------------------
def G_upper_cell(n, a, b, M=3000):
    """Upper bound of G_v(n) valid for all v in [a,b], 0<a<b<1.

    Terms m<=n increase in v (use b); terms m>n decrease in v (use a).  Tail m>M
    bounded through convexity of t -> (n/t)^a/(t+n-1): sum_{m>M} <= int_{M+1/2}^inf
    <= n^a int_{M+1/2}^inf t^(-1-a) dt = n^a (M+1/2)^(-a)/a.
    """
    aa, bb = A(a), A(b)
    na = arb(n) ** aa
    nb = arb(n) ** bb
    s = arb(0)
    for m in range(1, n + 1):
        s += nb / (arb(m) ** bb) / (n + m - 1)
    for m in range(n + 1, M + 1):
        s += na / (arb(m) ** aa) / (n + m - 1)
    X = A(Q(2 * M + 1, 2))
    s += na * X ** (-aa) / aa
    return s


def G_lower_point(n, v, M=3000):
    """Lower bound of G_v(n) (partial sum), for negative controls."""
    vv = A(v)
    s = arb(0)
    for m in range(1, M + 1):
        s += (arb(n) / m) ** vv / (n + m - 1)
    return s
