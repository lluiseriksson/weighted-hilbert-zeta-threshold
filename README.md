# Hilbert's inequality with unshifted power weights: a zeta cosecant threshold

[![CI](https://github.com/lluiseriksson/weighted-hilbert-zeta-threshold/actions/workflows/ci.yml/badge.svg)](https://github.com/lluiseriksson/weighted-hilbert-zeta-threshold/actions/workflows/ci.yml)

Companion repository of the note `paper/main.pdf` (YM 278).

For `1 < p < oo` and `0 < u < 1` consider

    sum_{m,n>=1} (n/m)^(u-1/p) a_m b_n / (m+n-1)  <=  pi/sin(pi u) |a|_p |b|_q ,

equivalently: the Hilbert matrix `(1/(j+k+1))` has norm `pi/sin(pi(1+beta)/p)` on `l^p` with weight `(k+1)^beta`, `beta = up - 1`.
The line `u = 1/p` is Hilbert's inequality (Hardy, Littlewood and Polya, Theorem 323); the line `u = 1/q` is the
"nontrivial variant" of Daskalogiannis, Galanopoulos and Papadimitrakis (Publ. Mat. 69 (2025)).

## Main results

| Result | Statement | Certificate |
|---|---|---|
| Theorem A | holds for every `p` iff `v0 <= u <= 1 - v0`, `zeta(1+v0) = pi/sin(pi v0)`, `v0 = 0.32183556219371148763...`; same threshold for `l^1`, `l^oo` | `verify/verify_zero_float.py` blocks C1, C2; Lean `cert_000..`, `kappa_*`, `split_exponents` |
| Theorem C | holds for all `u` when `5/4 <= p <= 5`; e.g. norm `pi/cos(pi beta/2)` on weighted `l^2`, all `abs(beta) < 1` | block C3 (586 cells), Lean `window_alpha_bounds`, `window_dual` |
| Theorem D | fails for every `p >= 58` at `u = 19/100` (inside the strip `0 <= beta <= p-2`) | block C4, Lean `C4_failure_p58`, `strip_member` |

## Verification layers

* (a) `python verify/verify_zero_float.py`: exact `Fraction` + Arb balls (python-flint), AST audit `(0,0,0)`, prints `ALL_PASS`, writes `certs/certificates.json`.
* (b) `python verify/hp_check.py`: independent 50 digit mpmath cross check, prints `HP_ALL_PASS`.
* (c) `python -m pytest -W error tests`: positive checks and adversarial negative controls.
* (d) `lean -DwarningAsError=true lean/YM278.lean` (Lean 4.36.0, core only, no `sorry`/`admit`/`native_decide`, axioms within `propext`, `Quot.sound`); `lean/gen_lean.py` regenerates it from the certificates.

License: MIT.
