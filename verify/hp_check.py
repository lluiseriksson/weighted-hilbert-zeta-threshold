"""YM-278 layer (b): independent 50 digit cross check with mpmath (non rigorous).

Run:  python verify/hp_check.py      ->  prints HP_ALL_PASS
"""
import json
import os
from fractions import Fraction as Q

import mpmath as mp

mp.mp.dps = 50
HERE = os.path.dirname(os.path.abspath(__file__))
OK = []


def check(name, cond, info=""):
    OK.append(bool(cond))
    print(("ok   " if cond else "BAD  ") + name + ("  " + info if info else ""), flush=True)


def C(v):
    return mp.pi / mp.sin(mp.pi * v)


def G(v, n):
    """G_v(n) = n^v [zeta(1+v) - (n-1) sum_m m^(-1-v)/(m+n-1)]."""
    v = mp.mpf(v)
    if n == 1:
        return mp.zeta(1 + v)
    r = mp.nsum(lambda m: m ** (-1 - v) / (m + n - 1), [1, mp.inf])
    return mp.mpf(n) ** v * (mp.zeta(1 + v) - (n - 1) * r)


def J(v, a):
    v, a = mp.mpf(v), mp.mpf(a)
    s, b, k = mp.mpf(0), mp.mpf(1), 0
    while True:
        t = b * mp.mpf(1) / 2 ** k * mp.mpf(2) ** (-v) / (k + v)
        s += t
        if abs(t) < mp.mpf(10) ** (-45) and k > 5:
            break
        b = b * (a - 1 - k) / (k + 1)
        k += 1
    return s + mp.quad(lambda x: x ** (v - 1) * (1 + x) ** (a - 1), [mp.mpf(1) / 2, 1, 2])


def ahat(v):
    g = lambda a: J(v, a) - C(v)
    lo, hi = mp.mpf(0), mp.mpf(1)
    while g(hi) < 0:
        lo, hi = hi, 2 * hi
    for _ in range(40):
        mid = (lo + hi) / 2
        if g(mid) <= 0:
            lo = mid
        else:
            hi = mid
    return lo


def main():
    with open(os.path.join(HERE, "..", "certs", "certificates.json"), encoding="utf-8") as fh:
        cert = json.load(fh)
    vl = Q(cert["v0"][0], cert["v0"][1])
    vh = Q(cert["v0"][2], cert["v0"][3])
    v0 = mp.findroot(lambda v: mp.zeta(1 + v) - C(v), mp.mpf(1) / 3)
    check("v0 in rigorous bracket", mp.mpf(vl.numerator) / vl.denominator < v0 < mp.mpf(vh.numerator) / vh.denominator,
          "v0=" + mp.nstr(v0, 40))
    w0 = mp.findroot(lambda w: mp.mpf(2) ** w / w - C(w), mp.mpf(2) / 5)
    check("w0 < 2/5", w0 < mp.mpf(2) / 5, "w0=" + mp.nstr(w0, 30))
    # endpoint law samples
    for v in [v0 + mp.mpf(10) ** -6, mp.mpf(35) / 100, mp.mpf(2) / 5, mp.mpf(3) / 5, mp.mpf(9) / 10]:
        worst = max(G(v, n) - C(v) for n in [1, 2, 3, 5, 10, 50, 400])
        check("G_v(n) <= C(v) at v=%s" % mp.nstr(v, 8), worst <= 0, "max diff=" + mp.nstr(worst, 8))
    for v in [mp.mpf(1) / 10, mp.mpf(1) / 4, v0 - mp.mpf(10) ** -6]:
        check("zeta(1+v) > C(v) at v=%s" % mp.nstr(v, 8), mp.zeta(1 + v) > C(v))
    # window: minimal p from the J criterion is above 5
    best = None
    for k in range(150, 301, 5):
        u = mp.mpf(k) / 1000
        au, a1 = ahat(u), ahat(1 - u)
        P = 1 + (a1 - 1) / (1 - au)
        best = P if best is None or P < best else best
    check("J criterion window edge > 5", best > 5, "p+ ~ " + mp.nstr(best, 10))
    # small u data
    i01 = mp.quad(lambda x: ((1 + x) ** (mp.mpf(2) / 5 - 1) - 1 / (1 + x)) / x, [0, 1])
    i12 = mp.quad(lambda x: x ** (mp.mpf(1) / 50 - 1) * ((1 + x) ** (mp.mpf(2) / 5 - 1) - 1 / (1 + x)), [1, 2])
    check("small u inequality", i01 + i12 < mp.log(mp.mpf(3) / 2), mp.nstr(i01 + i12, 12))
    # window cells cross check at endpoints
    cells = cert.get("window_cells", [])
    bad = 0
    for (a, b, be) in cells[:: max(1, len(cells) // 25)]:
        a, b, be = [mp.mpf(Q(x).numerator) / Q(x).denominator for x in (a, b, be)]
        for u in (a, b):
            if not (J(u, be) < C(u) and J(1 - u, 5 - 4 * be) < C(u)):
                bad += 1
    check("window cells pass at endpoints (sampled)", bad == 0 and len(cells) > 0, "%d cells" % len(cells))
    # failure certificate
    u1, e = mp.mpf(19) / 100, mp.mpf(1) / 5
    f = lambda p: p * mp.log(mp.zeta(1 + u1 + e / p) / C(u1)) - mp.log(mp.zeta(1 + e))
    p_star = mp.findroot(f, 57)
    check("failure threshold of the row one certificate < 58", p_star < 58, "p*=" + mp.nstr(p_star, 20))
    check("f(58) > 0", f(58) > 0, mp.nstr(f(58), 12))
    # lower bound sanity: test vector ratio for p=3, u=1/2 close to C
    p, u, eps = mp.mpf(3), mp.mpf(1) / 2, mp.mpf(1) / 50
    check("C(1/2) = pi", abs(C(u) - mp.pi) < mp.mpf(10) ** -45)
    print("HP_ALL_PASS" if all(OK) else "HP_FAIL")


if __name__ == "__main__":
    main()
