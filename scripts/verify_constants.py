#!/usr/bin/env python3
"""Exact rational verification of all proof constants in Sections S1 and S2.

Zero third-party dependencies (standard-library fractions.Fraction only).
Checks the scalar certificate for Theorem 1 (Proposition S8) and the
numerical margins used by Theorem 2 (Lemmas S9-S14, Proposition S15), matching
both the Supplemental Material and the unified 77-module Lean 4 formalization.

Run:
    python3 verify_constants.py
"""

from fractions import Fraction as Q


def poly_integral(poly, lo, hi, shift=0):
    """Exact integral of sum_j c_j * x^(j + shift) dx over [lo, hi]."""
    return sum(
        c * (hi ** (j + shift + 1) - lo ** (j + shift + 1)) / (j + shift + 1)
        for j, c in poly.items()
    )


def poly_eval(poly, x):
    """Exact evaluation of Laurent polynomial sum_j c_j * x^j at x."""
    return sum(c * (x**j) for j, c in poly.items())


def atan_bracket(x, terms):
    """Alternating-series bracket [lo, hi] for arctan(x), 0 < x <= 1."""
    partial = sum(((-1) ** i) * (x ** (2 * i + 1)) / (2 * i + 1) for i in range(terms))
    nxt = partial + ((-1) ** terms) * (x ** (2 * terms + 1)) / (2 * terms + 1)
    return (partial, nxt) if partial < nxt else (nxt, partial)


def check_section_s1():
    """Verify Proposition S8 (alpha = 199/200 concavity certificate and Theorem 1)."""
    zero, one, join = Q(0), Q(1), Q(1, 4)
    alpha = Q(199, 200)

    # Coordinate T(u) on [0, 1/64] and [1/64, 1], pulled back to w = s^(1/3) in [0, 1].
    # f_0(s) ds = (3/2)(1 - w^2) dw.
    t_left_f0 = {3: Q(1, 8), 5: -Q(1, 8)}  # (w^3 / 12) * (3/2)(1 - w^2)
    t_right_f0 = {
        0: Q(1, 2048),
        2: -Q(1, 2048),
        4: Q(3, 8),
        6: -Q(3, 8),
    }  # (1/3072 + w^4/4) * (3/2)(1 - w^2)

    # Continuity and C^1 match at u = 1/64 (w = 1/4)
    assert Q(1, 64) / 12 == Q(1, 768)
    assert Q(1, 3072) + (Q(1, 4) ** 4) / 4 == Q(1, 768)
    assert Q(1, 4) / 3 == Q(1, 12)

    # Proof of Prop. S8: mean coordinate mu
    mu = poly_integral(t_left_f0, zero, join) + poly_integral(t_right_f0, join, one)
    assert mu == Q(149197, 6881280)

    # Weight W(z^3) = (6/5) z - (9/4) z^2 + (3/2) z^4 - (9/20) z^6
    #               = (3/20) z (1 - z)^3 (8 + 9 z + 3 z^2)
    w_poly = {1: Q(6, 5), 2: -Q(9, 4), 4: Q(3, 2), 6: -Q(9, 20)}
    # Check factorization W(z^3) = (3/20) z (1 - z)^3 (8 + 9 z + 3 z^2)
    for k_test in range(1, 8):
        z = Q(k_test, 10)
        lhs = poly_eval(w_poly, z)
        rhs = Q(3, 20) * z * ((1 - z) ** 3) * (8 + 9 * z + 3 * z * z)
        assert lhs == rhs

    # Proof of Prop. S8: strict positivity of p'(z) on (0, 1/4]
    assert Q(81, 160) * alpha == Q(16119, 32000)
    assert 18 * mu == Q(447591, 1146880)
    assert Q(81, 160) * alpha > 18 * mu

    # Exact K(z^3) on [0, 1/4] and [1/4, 1]
    k_left = {1: 18 * mu, 3: -6 * mu, 4: -Q(3, 8), 6: Q(1, 4)}
    k_right = {
        -1: 3 * (poly_integral(t_right_f0, zero, one) - mu),
        0: Q(9, 2) * (mu - Q(1, 3072)),
        2: -Q(3, 2) * (mu - Q(1, 3072)),
        4: -Q(9, 40),
        6: Q(9, 56),
    }

    # Proof of Prop. S8: explicit Laurent polynomial R_*(z) satisfying
    #   alpha * W(z^3) - K(z^3) = (1 - z)^2 * R_*(z)
    r_star = {
        -1: -Q(499, 2293760),
        0: -Q(442867, 4587520),
        1: Q(876, 875),
        2: -Q(3021, 28000),
        3: -Q(17037, 14000),
        4: -Q(17037, 28000),
    }
    for deg in range(-1, 7):
        lhs = r_star.get(deg, 0) - 2 * r_star.get(deg - 1, 0) + r_star.get(deg - 2, 0)
        rhs = alpha * w_poly.get(deg, 0) - k_right.get(deg, 0)
        assert lhs == rhs, f"Mismatch at z^{deg}: {lhs} != {rhs}"

    # Proof of Prop. S8: R_*''(z) = -499/(1146880 z^3) - 3021/14000 - (51111/7000) z (1 + z) < 0
    assert r_star[-1] * (-1) * (-2) == -Q(499, 1146880)
    assert r_star[2] * 2 * 1 == -Q(3021, 14000)
    assert r_star[3] * 3 * 2 == -Q(51111, 7000)
    assert r_star[4] * 4 * 3 == -Q(51111, 7000)
    assert all(c * j * (j - 1) < 0 for j, c in r_star.items() if j not in (0, 1))

    # Endpoint signs of R_* on [1/4, 1]
    r_quarter = poly_eval(r_star, join)
    r_one = poly_eval(r_star, one)
    assert r_quarter == Q(14306589, 114688000) > 0
    assert r_one == -Q(4720089, 4587520) < 0

    # Proof of Prop. S8: endpoint values p(1/4) > 0 and p(1) > 0
    p_quarter = 3 * (
        alpha * poly_integral(w_poly, zero, join, shift=4)
        - poly_integral(k_left, zero, join, shift=4)
    )
    p_one = p_quarter + 3 * (
        alpha * poly_integral(w_poly, join, one, shift=4)
        - poly_integral(k_right, join, one, shift=4)
    )
    assert p_quarter == Q(7048206309, 165356240896000) > 0
    assert p_one == Q(217133139, 46299747450880) > 0

    print("[PASS] Section S1 (Proposition S8 / Theorem 1 & remainder):")
    print(f"       mu       = {mu}")
    print(f"       R_*(1/4) = {r_quarter} > 0")
    print(f"       R_*(1)   = {r_one} < 0")
    print(f"       p(1/4)   = {p_quarter} > 0")
    print(f"       p(1)     = {p_one} > 0")
    return w_poly


def check_section_s2(w_poly):
    """Verify Lemmas S9-S14 and Proposition S15 (Theorem 2 uniform gap)."""
    # Lemma S9: Global averaging test on I = [(39/40)^3, (993/1000)^3]
    z_min, z_max = Q(39, 40), Q(993, 1000)
    s_mid, d_step = Q(99, 100), Q(9, 1000)
    assert z_min**3 > Q(25, 27)
    assert s_mid - d_step == Q(981, 1000) > z_max**3
    assert s_mid + d_step == Q(999, 1000) < 1
    # proof of Lemma S9: integral_{0.99}^{0.995} (1 - u)/2 du = (1/2) * 0.005 * 0.0075 > 1/80000
    assert Q(1, 200) * Q(1, 400) == Q(1, 80000)
    # proof of Lemma S9: 1 - 9 * 8e-8 / (9/1000)^2 = 1 - 8/900 > 0.99
    assert 1 - 9 * Q(8, 10**8) / (d_step**2) == 1 - Q(8, 900) > Q(99, 100)

    # Geometric parameters (Sections S2.4-S2.6)
    a = Q(199, 200)
    eps = Q(1, 500)
    beta = Q(2, 499)
    ell = Q(9, 10000)
    assert beta == 2 * eps / (1 - eps)

    # Lemma S11 (Blichfeldt packing): factor (1 + beta)^7 / (1 - beta)^3 < 6/5
    assert ((1 + beta) ** 7) / ((1 - beta) ** 3) < Q(6, 5)
    # Separation condition in Lemma S12: (3/2)(1 + eps) + sqrt(2) a (1 - eps) + 1 < 4
    sqrt2_hi = Q(57, 40)  # 57/40 = 1.425, (57/40)^2 = 3249/1600 > 2
    assert sqrt2_hi**2 > 2
    assert Q(3, 2) * (1 + eps) + sqrt2_hi * a * (1 - eps) + 1 < 4

    # Lemma S12 (Weight-ratio inequality): kappa = (4 sqrt(2) / 5) a^3 ((1-eps)/(1+eps))^7 > 27/25
    kappa_sq = 2 * ((Q(4, 5) * (a**3) * (((1 - eps) / (1 + eps)) ** 7)) ** 2)
    assert kappa_sq > Q(27, 25) ** 2

    # Lemma S13 (Smoothed clamp + radial-averaging bound, matching LO_T2O_GEO_{Clamp,Lines,Averages,Variation}.lean)
    rho1 = Q(3, 5)
    # proof of Lemma S13: (4 sqrt(eps))^2 = 4/125 < 108/3125 = (2/5)^2 * rho1^3
    assert 16 * eps == Q(4, 125)
    assert (Q(2, 5) ** 2) * (rho1**3) == Q(108, 3125)
    assert 16 * eps < (Q(2, 5) ** 2) * (rho1**3)
    # proof of Lemma S13: 2 sqrt(2) + 2/5 <= 2*(57/40) + 2/5 = 13/4
    assert 2 * sqrt2_hi + Q(2, 5) == Q(13, 4)
    # Exact gap in the proof of Lemma S13: 499 / (500 (1 + eps)) - 1 / (3 (1 - eps)^2) > 33/50
    margin = Q(499, 500) / (1 + eps) - Q(1, 3) / ((1 - eps) ** 2)
    assert margin > Q(33, 50)
    assert Q(33, 50) / Q(13, 4) == Q(66, 325) > Q(1, 5)
    # Volume-ratio integral in Tonelli step: [(23/5)(1 + eps)/(1 - eps)]^3 < 100
    assert (Q(23, 5) * (1 + eps) / (1 - eps)) ** 3 < 100
    # Final Lemma S13 constant: 25 * 100 * eps^(-3) = 3.125e11
    c_var = 25 * 100 * (eps ** (-3))
    assert c_var == Q(312500000000)

    # Proposition S15: Window integrals (proof of Prop. S15)
    # u = z^3, du = 3 z^2 dz, W(u) du = 3 z^2 W(z^3) dz
    w_int = 3 * poly_integral(w_poly, z_min, z_max, shift=2)
    # W(u) (1 - 25/(27 u)) du = 3 z^2 W(z^3) dz - (25/9) z^(-1) W(z^3) dz
    m_val = w_int - Q(25, 9) * poly_integral(w_poly, z_min, z_max, shift=-1)
    assert m_val > Q(125, 10**10)  # > 1.25e-8
    assert w_int < Q(1, 10**6)

    # Packing coefficient bound on I: g(u) >= (1 - z_max)^2 and (1+beta)^7/(1-beta)^3 < 6/5
    c_pref = 6 * (Q(3, 2) ** 3) * ((1 + beta) ** 7) / ((ell**3) * ((1 - beta) ** 3))
    c_sup_exact = c_pref / ((Q(1, 2) * ((1 - z_max) ** 2) * (2 + z_max)) ** 2)
    c_sup_6_5 = 6 * (Q(3, 2) ** 3) * Q(6, 5) / ((ell**3) * ((1 - z_max) ** 4))
    assert c_sup_exact < c_sup_6_5 < Q(139, 10) * (10**18) < Q(15, 1) * (10**18)

    # Case 1 and Case 2 gap assembly (proof of Prop. S15)
    assert Q(1, 20000) * Q(1, 10**12) == Q(5, 10**17) > Q(3, 10**23)
    assert c_var * Q(120000, 99) < Q(4 * 10**14)
    assert Q(15, 1) * (10**18) * Q(1, 10**6) == Q(15 * 10**12) < Q(4 * 10**14)
    gap_norm = Q(99, 100) * Q(125, 10**10) / Q(4 * 10**14)
    assert gap_norm == Q(309375, 10**28) > Q(3, 10**23)

    # Machin enclosure for pi and c = (3 / (4 pi))^(1/3), matching LO_T2_A_Arith.lean
    a_lo, a_hi = atan_bracket(Q(1, 5), 28)
    b_lo, b_hi = atan_bracket(Q(1, 239), 12)
    pi_lo = 16 * a_lo - 4 * b_hi
    pi_hi = 16 * a_hi - 4 * b_lo
    c_plus = Q("0.620350490899400017")
    delta = Q(4835975862049408, 10**38)

    assert c_plus**3 > Q(3) / (4 * pi_lo)
    assert delta * c_plus < Q(3, 10**23)
    # Sanity checks for quoted decimal values in the Letter (C0^3 = (9/10)^3 * (4 pi / 3))
    assert (Q(9, 10) ** 3) * (4 * pi_hi / 3) < Q("1.4508") ** 3
    assert (Q(9, 10) ** 3) * (4 * pi_lo / 3) > Q("1.45079") ** 3
    assert (Q(6, 5) ** 3) * (4 * (pi_hi**2) / 9) < Q("1.9644") ** 3
    assert Q(4513, 5000) > Q(9, 10)  # weaker monotone export liebOxford_1454984

    print("[PASS] Section S2 (Lemmas S9-S14, Proposition S15 / Theorem 2):")
    print(f"       C_var    = {c_var}")
    print(f"       m        = {float(m_val):.10e} (> 1.25e-8)")
    print(f"       int_I W  = {float(w_int):.10e} (< 1e-6)")
    print(f"       sup C(u) = {float(c_sup_exact):.6e} (6/5 bound {float(c_sup_6_5):.6e} < 1.39e19 < 1.5e19)")
    print(f"       c_plus   = 0.620350490899400017 (> (3/(4 pi))^(1/3))")
    print(f"       delta    = 4835975862049408e-38 (delta * c_plus < 3e-23)")


def main():
    if not __debug__:
        raise SystemExit("Run without Python optimization so that assertions are checked.")
    w_poly = check_section_s1()
    check_section_s2(w_poly)
    print("\nALL EXACT RATIONAL CHECKS PASSED.")


if __name__ == "__main__":
    main()
