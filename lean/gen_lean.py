"""Generate lean/YM278.lean (Init only) from certs/certificates.json."""
import json
import os
import re

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

HEADER = r'''/-
  YM-278 Lean layer (Lean 4.36.0, Init only, no Mathlib).

  Hilbert's inequality with unshifted power weights.  This file checks
  (1) the exact algebra used in the split Schur test and the window choice,
  (2) the elementary inequalities used in the logarithmic convexity arguments, and
  (3) every decisive rational inequality exported by verify/verify_zero_float.py
      (outward rounded enclosures produced by Arb), by kernel evaluation (`decide`).
  No placeholder proofs and no compiled evaluation shortcuts are used.
-/

namespace YM278

/-- Hoelder bookkeeping: if alpha/p + beta/q = 1 and 1/p + 1/q = 1 (written with r = 1/p,
    s = 1/q after clearing denominators), then (alpha-1)/p + (beta-1)/q = 0. -/
theorem split_exponents (a b r s : Int) (h1 : a * r + b * s = 1) (h2 : r + s = 1) :
    (a - 1) * r + (b - 1) * s = 0 := by
  rw [Int.sub_mul, Int.sub_mul, Int.one_mul, Int.one_mul]
  omega

/-- The window choice alpha = p - (p-1) beta, with p = P/N and beta = B/N, satisfies
    alpha >= 1 because alpha N^2 - N^2 = (P-N)(N-B). -/
theorem window_alpha_ge_one (P N B : Int) :
    (P * N - (P - N) * B) - N * N = (P - N) * (N - B) := by
  simp only [Int.sub_mul, Int.mul_sub]
  omega

/-- and alpha <= 5 - 4 beta because (5N^2 - 4BN) - alpha N^2 = (5N - P)(N - B). -/
theorem window_alpha_le (P N B : Int) :
    (5 * N * N - 4 * B * N) - (P * N - (P - N) * B) = (5 * N - P) * (N - B) := by
  have h : 4 * B * N = 4 * (N * B) := by rw [Int.mul_assoc, Int.mul_comm B N]
  rw [h]
  simp only [Int.sub_mul, Int.mul_sub, Int.mul_assoc]
  omega

theorem window_alpha_bounds (P N B : Int) (hP1 : N ≤ P) (hP5 : P ≤ 5 * N)
    (hB1 : B ≤ N) :
    N * N ≤ P * N - (P - N) * B ∧ P * N - (P - N) * B ≤ 5 * N * N - 4 * B * N := by
  have e1 := window_alpha_ge_one P N B
  have e2 := window_alpha_le P N B
  have n1 : 0 ≤ (P - N) * (N - B) := Int.mul_nonneg (by omega) (by omega)
  have n2 : 0 ≤ (5 * N - P) * (N - B) := Int.mul_nonneg (by omega) (by omega)
  constructor <;> omega

/-- Logarithmic convexity core: (a+y)^2 >= a^2 for naturals, used for
    1/(1+t-y)^2 >= 1/(1+t+y)^2. -/
theorem sq_mono (a y : Nat) : a * a ≤ (a + y) * (a + y) :=
  Nat.mul_le_mul (Nat.le_add_right a y) (Nat.le_add_right a y)

/-- kappa = (10/30)/(1 - 10/150) = 5/14 and 5/14 < 1/2 (Proposition 4.1, region (0,1/5]). -/
theorem kappa_value : 10 * 150 * 14 = 5 * 30 * (150 - 10) := by decide
theorem kappa_lt_half : 5 * 2 < 1 * 14 := by decide

/-- Window self duality: the conjugate exponent of 5 is 5/4. -/
theorem window_dual : (5 : Nat) * 4 = 5 * (5 - 1) := by decide

/-- Failure point inside the strip: beta = (19/100) 58 - 1 = 501/50 lies in [0, 56]. -/
theorem strip_member : 19 * 58 - 100 = 1002 ∧ 0 < 1002 ∧ 1002 ≤ 56 * 100 := by decide

'''

FOOTER = r'''
end YM278

#print axioms YM278.split_exponents
#print axioms YM278.window_alpha_bounds
#print axioms YM278.sq_mono
#print axioms YM278.kappa_value
#print axioms YM278.cert_all
'''


def main():
    cert = json.load(open(os.path.join(ROOT, "certs", "certificates.json")))
    lines = [HEADER]
    lines.append("/-! ## Rational certificates exported by the Arb layer (U < L, cross multiplied). -/\n")
    names = []
    for i, (label, a, b, c, d) in enumerate(cert["pairs"]):
        nm = "cert_%03d" % i
        names.append(nm)
        safe = re.sub(r"[^A-Za-z0-9_/ ]", "_", label)
        lines.append("/-- %s -/\ntheorem %s : %d * %d < %d * %d := by decide\n" % (safe, nm, a, d, c, b))
    v = cert["v0"]
    lines.append("/-- the bracket of v0 has width 10^(-12): (v_hi - v_lo) 10^12 = 1 after clearing denominators -/\n"
                 "theorem v0_bracket_width : (%d * %d - %d * %d) * 1000000000000 = %d * %d := by decide\n"
                 % (v[2], v[1], v[0], v[3], v[1], v[3]))
    lines.append("theorem cert_all : " + " ∧ ".join(
        "(%d * %d < %d * %d)" % (a, d, c, b) for (_, a, b, c, d) in cert["pairs"]) + " :=\n  ⟨" +
        ", ".join(names) + "⟩\n")
    lines.append(FOOTER)
    out = os.path.join(ROOT, "lean", "YM278.lean")
    with open(out, "w", encoding="utf-8") as fh:
        fh.write("\n".join(lines))
    print("wrote", out, len(names), "certificates")


if __name__ == "__main__":
    main()
