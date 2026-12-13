"""YM-278 layer (a): rigorous certificates with exact rationals and Arb intervals.

Run:  python verify/verify_zero_float.py
Prints ALL_PASS and AST (float_literals, float_calls, float_modules) = (0,0,0).
Writes certs/certificates.json (rational data re-checked by Lean, lean/YM278/Certs.lean).
"""
import ast
import json
import os
import sys
from fractions import Fraction as Q

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from engine import (A, C, zeta1, PI, ONE, arb, to_q_upper, to_q_lower, J01, J12,  # noqa: E402
                    I01, I12, G_upper_cell)

RESULTS = {}
LEAN = {"pairs": []}   # (label, lhs_num, lhs_den, rhs_num, rhs_den) meaning lhs < rhs


def record(name, ok, info=""):
    RESULTS[name] = (bool(ok), info)
    print(("PASS " if ok else "FAIL ") + name + ("  " + info if info else ""), flush=True)
    assert ok, name


def qround_up(x, D=10 ** 15):
    q = to_q_upper(x)
    n = -((-q.numerator * D) // q.denominator)
    return Q(n, D)


def qround_down(x, D=10 ** 15):
    q = to_q_lower(x)
    n = (q.numerator * D) // q.denominator
    return Q(n, D)


def lean_lt(label, upper_of_lhs, lower_of_rhs):
    """Record a decisive rational inequality U < L (both rationals) for Lean."""
    assert upper_of_lhs < lower_of_rhs, label
    LEAN["pairs"].append([label, upper_of_lhs.numerator, upper_of_lhs.denominator,
                          lower_of_rhs.numerator, lower_of_rhs.denominator])


def cover(lo, hi, test, min_w, max_cells=200000):
    """Cover [lo,hi] (rationals) by cells on which test(a,b) holds; bisect on failure."""
    stack = [(Q(lo), Q(hi))]
    cells = []
    while stack:
        a, b = stack.pop()
        if test(a, b):
            cells.append((a, b))
        else:
            assert b - a > min_w, "cell too small at [%s,%s]" % (a, b)
            mid = (a + b) / 2
            stack.append((mid, b))
            stack.append((a, mid))
        assert len(cells) < max_cells
    cells.sort()
    return cells


# ---------------------------------------------------------------------------
# C1. The zeta-cosecant threshold v0: D(v) = C(v) - zeta(1+v)
# ---------------------------------------------------------------------------
def D(v):
    return C(v) - zeta1(v)


def neg_zeta_prime_lower(b, N=2000):
    """Lower bound of -zeta'(1+b) = sum_{n>=2} log(n) n^(-1-b) (b>0)."""
    bb = A(b)
    s = arb(0)
    for n in range(2, N):
        s += arb(n).log() * arb(n) ** (-1 - bb)
    Nn = arb(N)
    s += Nn ** (-bb) * (Nn.log() / bb + 1 / (bb * bb))
    return s


def c1():
    # (a) analytic region (0,1/5]: zeta(1+v) >= 1/v + 1/2 and C(v) <= 1/v + kappa, kappa <= 5/14
    record("C1a pi^2 < 10", PI * PI < 10)
    kappa = Q(10, 30) / (1 - Q(10, 150))
    record("C1a kappa = 5/14 < 1/2 (exact Q)", kappa == Q(5, 14) and kappa < Q(1, 2))
    LEAN["kappa"] = [kappa.numerator, kappa.denominator]
    pi2u = qround_up(PI * PI)
    lean_lt("pi_sq_lt_10", pi2u, Q(10))
    # (b) derivative positivity on [3/10, 17/50]
    VL, VR = Q(3, 10), Q(17, 50)

    def dtest(a, b):
        aa = A(a)
        lhs = PI * PI * (PI * aa).cos() / ((PI * aa).sin() ** 2)
        rhs = neg_zeta_prime_lower(b)
        return bool(rhs - lhs > 0)
    dcells = cover(VL, VR, dtest, Q(1, 10 ** 6))
    record("C1b D' > 0 on [3/10,17/50]", True, "%d cells" % len(dcells))
    # (c) bracket of v0
    lo, hi = VL, VR
    for _ in range(45):
        mid = (lo + hi) / 2
        if D(mid).mid() < 0:
            lo = mid
        else:
            hi = mid
    vlo = Q(int(lo * 10 ** 12), 10 ** 12)
    vhi = vlo + Q(1, 10 ** 12)
    record("C1c D(v_lo) < 0", D(vlo) < 0, "v_lo=%s" % vlo)
    record("C1c D(v_hi) > 0", D(vhi) > 0, "v_hi=%s" % vhi)
    record("C1c D(3/10) < 0 and D(17/50) > 0", D(VL) < 0 and D(VR) > 0)
    # (d) left cells [1/5, 3/10]: D <= C(a) - zeta(1+b) < 0
    lcells = cover(Q(1, 5), VL, lambda a, b: bool(C(a) - zeta1(b) < 0), Q(1, 10 ** 7))
    record("C1d D < 0 on [1/5,3/10]", True, "%d cells" % len(lcells))
    # (e) right cells [17/50, 1/2]: D >= C(b) - zeta(1+a) > 0
    rcells = cover(VR, Q(1, 2), lambda a, b: bool(C(b) - zeta1(a) > 0), Q(1, 10 ** 7))
    record("C1e D > 0 on [17/50,1/2]", True, "%d cells" % len(rcells))
    # (f) [1/2,1): zeta(1+v) <= zeta(3/2) < pi <= C(v)
    record("C1f zeta(3/2) < pi", zeta1(Q(1, 2)) < PI)
    lean_lt("zeta_3_2_lt_pi", qround_up(zeta1(Q(1, 2))), qround_down(PI))
    LEAN["v0"] = [vlo.numerator, vlo.denominator, vhi.numerator, vhi.denominator]
    for (a, b) in lcells[::max(1, len(lcells) // 40)]:
        lean_lt("C1d_cell_%s" % a, qround_up(C(a)), qround_down(zeta1(b)))
    return vlo, vhi


# ---------------------------------------------------------------------------
# C2. G_v(n) <= C(v) for v in [v_lo, 1), n >= 2
# ---------------------------------------------------------------------------
def c2(vlo):
    W = Q(2, 5)
    two = arb(2)
    # (a) [2/5,1/2]: 2^v/v <= 2^a/a < C(b); [1/2,1): 2^v/v <= 2 sqrt 2 < pi
    acells = cover(W, Q(1, 2), lambda a, b: bool(two ** A(a) / A(a) < C(b)), Q(1, 10 ** 7))
    record("C2a 2^v/v < C(v) on [2/5,1/2]", True, "%d cells" % len(acells))
    record("C2a 2 sqrt 2 < pi", 2 * two.sqrt() < PI)
    lean_lt("two_sqrt_two_lt_pi", qround_up(2 * two.sqrt()), qround_down(PI))
    # (b) n >= 10 (y <= 1/20), v in [v_lo, 2/5]: analytic bracket < 0
    y0 = A(Q(1, 20))

    def btest(a, b):
        aa, bb = A(a), A(b)
        t1 = two ** (1 - aa)
        t2 = arb(3) ** (1 - aa) / ((1 - aa) * (1 + 3 * y0))
        t3 = 2 * PI * bb / (PI * bb).sin() * y0 ** aa / (1 - 2 * y0)
        return bool(t1 - t2 + t3 < 0)
    bcells = cover(vlo, W, btest, Q(1, 10 ** 7))
    record("C2b bracket < 0 for n >= 10, v in [v_lo,2/5]", True, "%d cells" % len(bcells))
    # (c) 2 <= n <= 9, v in [v_lo, 2/5]: cellwise upper bound of G_v(n) below C(b)
    total = 0
    for n in range(2, 10):
        ccells = cover(vlo, W, lambda a, b: bool(G_upper_cell(n, a, b, M=1500) < C(b)),
                       Q(1, 10 ** 6))
        total += len(ccells)
        record("C2c G_v(%d) < C(v) on [v_lo,2/5]" % n, True, "%d cells" % len(ccells))
    return total


# ---------------------------------------------------------------------------
# C3. Window p in [5/4,5]: split Schur weights with J(v,a) <= C(v)
# ---------------------------------------------------------------------------
def c3():
    US = Q(1, 50)
    BS = Q(2, 5)
    AS = 5 - 4 * BS
    lhs = I01(BS) + I12(US, BS)
    record("C3a small u: I01(2/5)+I12(1/50,2/5) < log(3/2)", lhs < (arb(3) / 2).log(),
           "lhs=%s" % lhs.mid().str(8))
    lean_lt("C3a_small_u", qround_up(lhs), qround_down((arb(3) / 2).log()))
    rhs2 = J01(1 - US, AS) + J12(1, AS)
    record("C3a small u: J(1-u, 17/5) < C(1/50)", rhs2 < C(US), "J=%s C=%s" % (
        rhs2.mid().str(8), C(US).mid().str(8)))
    lean_lt("C3a_dual", qround_up(rhs2), qround_down(C(US)))
    chosen = []

    def wtest(a, b):
        Cb = C(b)
        # largest beta on grid k/400 with J01(a,beta)+J12(b,beta) < C(b)
        lo, hi = 0, 400
        if not (J01(a, Q(0)) + J12(b, Q(0)) < Cb):
            return False
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if J01(a, Q(mid, 400)) + J12(b, Q(mid, 400)) < Cb:
                lo = mid
            else:
                hi = mid
        beta = Q(lo, 400)
        alpha = 5 - 4 * beta
        ok = bool(J01(1 - b, alpha) + J12(1 - a, alpha) < Cb)
        if ok:
            chosen.append((a, b, beta))
        return ok
    wcells = cover(US, Q(2, 5), wtest, Q(1, 10 ** 5))
    record("C3b window cells on [1/50,2/5] at p=5", True, "%d cells" % len(wcells))
    LEAN["window_cells"] = [[str(a), str(b), str(be)] for (a, b, be) in sorted(chosen)]
    return len(wcells)


# ---------------------------------------------------------------------------
# C4. Failure for p >= 58 at u = 19/100 (inside the strip 0 <= beta <= p-2)
# ---------------------------------------------------------------------------
def c4():
    u1, eps, p1 = Q(19, 100), Q(1, 5), Q(58)
    lhs = A(p1) * (zeta1(u1 + eps / p1) / C(u1)).log()
    rhs = zeta1(eps).log()
    record("C4 58 log(zeta(1+u1+eps/58)/C(u1)) > log zeta(6/5)", lhs > rhs,
           "lhs=%s rhs=%s" % (lhs.mid().str(10), rhs.mid().str(10)))
    lean_lt("C4_failure_p58", qround_up(rhs), qround_down(lhs))
    record("C4 zeta(1+u1+eps/58) > C(u1)", zeta1(u1 + eps / p1) > C(u1))
    beta = u1 * p1 - 1
    record("C4 beta = u p - 1 in [0, p-2] (exact Q)", 0 <= beta <= p1 - 2, "beta=%s" % beta)


# ---------------------------------------------------------------------------
# AST audit: no float literals, no float() calls, no float modules
# ---------------------------------------------------------------------------
def ast_audit(paths):
    fl = fc = fm = 0
    for pth in paths:
        with open(pth, encoding="utf-8") as fh:
            tree = ast.parse(fh.read())
        for node in ast.walk(tree):
            if isinstance(node, ast.Constant) and isinstance(node.value, float):
                fl += 1
            if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
                fc += 1
            if isinstance(node, (ast.Import, ast.ImportFrom)):
                names = [a.name for a in node.names] + ([node.module] if isinstance(node, ast.ImportFrom) and node.module else [])
                for nm in names:
                    if nm.split(".")[0] in ("math", "numpy", "cmath", "decimal", "mpmath", "scipy"):
                        fm += 1
    return fl, fc, fm


def main():
    vlo, vhi = c1()
    c2(vlo)
    c3()
    c4()
    audit = ast_audit([os.path.abspath(__file__), os.path.join(HERE, "engine.py")])
    record("AST audit (0,0,0)", audit == (0, 0, 0), str(audit))
    out = os.path.join(HERE, "..", "certs")
    os.makedirs(out, exist_ok=True)
    with open(os.path.join(out, "certificates.json"), "w", encoding="utf-8") as fh:
        json.dump(LEAN, fh, indent=1)
    print("AST", audit)
    print("v0 in [%s, %s]" % (vlo, vhi))
    print("ALL_PASS" if all(ok for ok, _ in RESULTS.values()) else "SOME_FAIL")


if __name__ == "__main__":
    main()
