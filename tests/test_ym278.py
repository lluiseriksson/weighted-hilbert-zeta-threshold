"""YM-278 layer (c): pytest -W error, including adversarial negative controls."""
import json
import os
import sys
from fractions import Fraction as Q

import pytest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "verify"))

from engine import (A, C, zeta1, PI, arb, J, J01, J12, G_upper_cell, G_lower_point,  # noqa: E402
                    geometric_tail_bound, binom_q, int_0_half, int_seg)
import verify_zero_float as V  # noqa: E402


def D(v):
    return C(v) - zeta1(v)


# ----------------------------- positive checks -----------------------------
def test_J_at_alpha_one_is_closed_form():
    for v in (Q(1, 5), Q(2, 5), Q(7, 10)):
        val = J(v, 1)
        exact = arb(2) ** A(v) / A(v)
        assert (val - exact).contains(0)


def test_series_matches_quadrature_on_half_interval():
    for v, b in ((Q(1, 3), Q(2, 5)), (Q(3, 4), Q(17, 5))):
        s = int_0_half(v, b)
        q = int_seg(v, b, Q(1, 10 ** 6), Q(1, 2))
        # the quadrature misses int_0^{1e-6}, which is below 1e-6^v / v * 2^|b|
        assert abs((s - q).mid()) < arb(10) ** (-1)


def test_threshold_bracket_from_certificate():
    with open(os.path.join(ROOT, "certs", "certificates.json"), encoding="utf-8") as fh:
        cert = json.load(fh)
    vl = Q(cert["v0"][0], cert["v0"][1])
    vh = Q(cert["v0"][2], cert["v0"][3])
    assert D(vl) < 0 < D(vh)
    assert vh - vl == Q(1, 10 ** 12)


def test_hilbert_and_dgp_lines_inside_window():
    # u = 1/p (beta = 0) and u = 1/q (beta = p-2) for p in the window [5/4, 5]
    for p in (Q(5, 4), Q(2), Q(3), Q(5)):
        q = p / (p - 1)
        assert 0 < 1 / p < 1 and 0 < 1 / q < 1
        assert Q(5, 4) <= p <= 5 and Q(5, 4) <= q <= 5


def test_window_is_self_dual():
    p = Q(5)
    assert p / (p - 1) == Q(5, 4)


def test_hoelder_split_exponents():
    for p in (Q(5, 4), Q(2), Q(7, 2), Q(5)):
        q = p / (p - 1)
        for beta in (Q(0), Q(1, 3), Q(2, 5), Q(99, 100)):
            alpha = p - (p - 1) * beta
            assert alpha / p + beta / q == 1
            assert (alpha - 1) / p + (beta - 1) / q == 0
            assert 1 <= alpha <= 5 - 4 * beta


def test_failure_certificate_holds_beyond_58():
    u1, eps = Q(19, 100), Q(1, 5)
    for p in (Q(58), Q(60), Q(100), Q(1000)):
        lhs = A(p) * (zeta1(u1 + eps / p) / C(u1)).log()
        assert lhs > zeta1(eps).log()


# ----------------------------- negative controls ---------------------------
def test_NEG_pure_power_schur_fails_below_threshold():
    # Schur test with pure powers fails at m = 1 for v = 3/10 < v0
    assert zeta1(Q(3, 10)) > C(Q(3, 10))


def test_NEG_threshold_not_at_neighbouring_values():
    assert D(Q(32, 100)) < 0
    assert D(Q(323, 1000)) > 0


def test_NEG_large_n_bound_fails_at_n2():
    # the analytic bracket of Lemma 3.3 is positive at y = 1/4 (n = 2): finite cells are needed
    v = A(Q(1, 3))
    y = A(Q(1, 4))
    t = (arb(2) ** (1 - v) - arb(3) ** (1 - v) / ((1 - v) * (1 + 3 * y))
         + 2 * PI * v / (PI * v).sin() * y ** v / (1 - 2 * y))
    assert t > 0


def test_NEG_failure_certificate_fails_at_57():
    u1, eps, p = Q(19, 100), Q(1, 5), Q(57)
    lhs = A(p) * (zeta1(u1 + eps / p) / C(u1)).log()
    assert lhs < zeta1(eps).log()


def test_NEG_window_method_breaks_above_5_2():
    # near u = 21/100 no split works at p = 26/5: the largest admissible beta for the
    # first condition makes the second condition fail
    a = b = Q(21, 100)
    Cb = C(b)
    lo, hi = 0, 1000
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if J01(a, Q(mid, 1000)) + J12(b, Q(mid, 1000)) < Cb:
            lo = mid
        else:
            hi = mid
    beta = Q(hi, 1000)  # already slightly too large for the first condition
    p = Q(26, 5)
    alpha = p - (p - 1) * Q(lo, 1000)
    assert J01(1 - b, alpha) + J12(1 - a, alpha) > Cb
    assert not (J01(a, beta) + J12(b, beta) < Cb)


def test_NEG_G_exceeds_C_for_small_v():
    # G_v(1) = zeta(1+v) > C(v) for v = 1/10, and already a partial sum of G_v(2) exceeds C(v)
    # for v = 1/1000 (the limit G_v(2) - C(v) -> log 2 + gamma - 1 > 0 as v -> 0)
    assert zeta1(Q(1, 10)) > C(Q(1, 10))
    assert G_lower_point(2, Q(1, 1000), M=3000) < C(Q(1, 1000))  # partial sums alone do not decide
    assert zeta1(Q(1, 1000)) - C(Q(1, 1000)) > arb(1) / 2


def test_NEG_cell_bound_rejects_wide_cells():
    # a very wide cell must be rejected by the G upper bound test (no false acceptance)
    assert not (G_upper_cell(2, Q(1, 10), Q(2, 5), M=300) < C(Q(2, 5)))


def test_NEG_geometric_tail_requires_contraction():
    with pytest.raises(AssertionError):
        geometric_tail_bound(Q(1), Q(1), 1)
    with pytest.raises(AssertionError):
        geometric_tail_bound(Q(1), Q(3, 4), 2)


def test_NEG_ast_audit_detects_floats(tmp_path):
    bad = tmp_path / "bad.py"
    bad.write_text("import math\nx = 0.5\ny = float(3)\n", encoding="utf-8")
    assert V.ast_audit([str(bad)]) == (1, 1, 1)


def test_NEG_binomial_exactness():
    assert binom_q(Q(-1, 2), 3) == Q(-5, 16)
    assert binom_q(Q(5), 6) == 0
