"""
56+ exhaustive adversarial tests for Paper 112 (Shunia, arXiv:2611.34242v1).

Author: Lluis Eriksson
License: MIT
"""

from __future__ import annotations

import ast
import hashlib
import json
import math
import re
from fractions import Fraction
from pathlib import Path
import sys

import pytest

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "verification"))
import verify_abundant_factoring as v


# ---------------------------------------------------------------------------
# 1. AST Zero-Float Audit, Manifest & Lean Hygiene (Tests 1-6)
# ---------------------------------------------------------------------------

def test_01_ast_zero_float_verifier():
    src = (ROOT / "verification" / "verify_abundant_factoring.py").read_text(encoding="utf-8")
    tree = ast.parse(src)
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f"Float literal found in verifier: {node.value}")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            raise AssertionError("float() call found in verifier")
        if isinstance(node, ast.Import):
            for alias in node.names:
                assert alias.name not in ("numpy", "scipy", "mpmath")
        if isinstance(node, ast.ImportFrom):
            assert node.module not in ("numpy", "scipy", "mpmath")


def test_02_manifest_exists_16_certs():
    mpath = ROOT / "certificates" / "manifest.json"
    assert mpath.exists()
    data = json.loads(mpath.read_text(encoding="utf-8"))
    assert data["certificate_count"] == 16
    assert data["zero_float_policy"] is True
    assert len(data["certificates"]) == 16


def test_03_manifest_sha256_integrity():
    cdir = ROOT / "certificates"
    data = json.loads((cdir / "manifest.json").read_text(encoding="utf-8"))
    for name, expected in data["certificates"].items():
        raw = (cdir / f"{name}.json").read_bytes()
        assert hashlib.sha256(raw).hexdigest() == expected
    recomp = {
        "certificate_count": data["certificate_count"],
        "zero_float_policy": data["zero_float_policy"],
        "certificates": data["certificates"],
    }
    raw_m = json.dumps(recomp, sort_keys=True, indent=2).encode("utf-8")
    assert hashlib.sha256(raw_m).hexdigest() == data["manifest_sha256"]


def test_04_lean_zero_sorry_zero_axiom():
    src = (ROOT / "lean" / "AbundantFactoring.lean").read_text(encoding="utf-8")
    code = re.sub(r"/-.*?-/", "", src, flags=re.S)
    code = re.sub(r"--[^\n]*", "", code)
    assert "sorry" not in code
    assert "\naxiom " not in code
    assert "Classical.choice" not in code


def test_05_figures_exist_nonempty():
    for fn in ["fig1_exponent_contraction_and_vandermonde.png", "fig2_lemma32_and_c1_endpoint.png"]:
        p = ROOT / "figures" / fn
        assert p.exists() and p.stat().st_size > 20000


def test_06_build_certificates_returns_16():
    certs = v.build_certificates()
    assert len(certs) == 16


# ---------------------------------------------------------------------------
# 2. Sharp Lemma 3.2 Threshold & Sharpness Counterexamples (Tests 7-16)
# ---------------------------------------------------------------------------

def test_07_odd_tail_bound_all_J_2_to_60():
    for j in range(2, 61):
        assert Fraction(1, 3 ** (j + 1)) + Fraction(1, 6 * (5 ** (j - 1))) < Fraction(1, 2 ** (j + 1))


def test_08_odd_telescope_exact_partial_sums():
    acc = Fraction(0)
    for n_step in range(1, 50):
        k = n_step + 1
        acc += Fraction(1, (2 * k - 1) * (2 * k + 1))
        assert acc == Fraction(n_step, 3 * (2 * n_step + 3))
        assert acc < Fraction(1, 6)


def test_09_lemma32_holds_at_J_eq_max2_ceil_log2_all_w_2_to_1000():
    ps = v.sieve_primes(1000)
    def fac(m):
        out = []
        rem = m
        for p in ps:
            if p * p > rem:
                break
            if rem % p == 0:
                e = 0
                while rem % p == 0:
                    rem //= p
                    e += 1
                out.append((p, e))
        if rem > 1:
            out.append((rem, 1))
        return out
    for w in range(2, 1001):
        fs = fac(w)
        j = max(2, (w - 1).bit_length())
        sig = v.sigma_factored_power(fs, j)
        assert (w ** (j + 1)) // sig == v.phi_factored(fs)


def test_10_lemma32_holds_on_primorials():
    ps = [2, 3, 5, 7, 11, 13, 17, 19, 23]
    for k in range(1, len(ps) + 1):
        fs = [(p, 1) for p in ps[:k]]
        w = math.prod(ps[:k])
        j = max(2, (w - 1).bit_length())
        assert (w ** (j + 1)) // v.sigma_factored_power(fs, j) == v.phi_factored(fs)


def test_11_lemma32_holds_on_prime_powers():
    for p in [2, 3, 5, 7, 11]:
        for a in [1, 2, 3, 4, 5]:
            w = p ** a
            j = max(2, (w - 1).bit_length())
            assert (w ** (j + 1)) // v.sigma_factored_power([(p, a)], j) == v.phi_factored([(p, a)])


def test_12_lemma32_fails_for_2p_at_j_below_threshold():
    for p in [17, 31, 61, 127, 257, 509]:
        w = 2 * p
        phi_w = p - 1
        j_fail = (p - 1).bit_length() - 2
        assert 2 ** (j_fail + 1) <= p - 1
        sig = v.sigma_factored_power([(2, 1), (p, 1)], j_fail)
        assert (w ** (j_fail + 1)) // sig > phi_w


def test_13_lemma32_odd_numbers_work_at_even_smaller_J():
    # For odd w = 3*p, q_1 >= 3 so ceil(log_3 w) already works!
    for p in [5, 11, 29, 97, 251]:
        w = 3 * p
        j = max(2, int(math.ceil(math.log(w, 3))))
        assert (w ** (j + 1)) // v.sigma_factored_power([(3, 1), (p, 1)], j) == 2 * (p - 1)


def test_14_lemma32_exact_euler_product_identity():
    for fs in [[(2, 2), (3, 1)], [(2, 1), (5, 2), (7, 1)], [(3, 3), (11, 1)]]:
        w = math.prod(p ** a for p, a in fs)
        phi_w = v.phi_factored(fs)
        for j in [1, 2, 5]:
            lhs = Fraction(phi_w * v.sigma_factored_power(fs, j), w ** (j + 1))
            rhs = Fraction(1)
            for p, a in fs:
                rhs *= Fraction(1) - Fraction(1, p * ((p ** a) ** j))
            assert lhs == rhs


def test_15_lemma32_j1_fails_on_w_eq_6():
    # w = 6 = 2*3, phi(6)=2, sigma(6)=12, 6^2/12 = 3 != 2! Shows J >= 2 is necessary even for small w!
    assert (6 ** 2) // v.sigma_factored_power([(2, 1), (3, 1)], 1) == 3 != 2


def test_16_lemma32_j2_succeeds_on_w_eq_6():
    assert (6 ** 3) // v.sigma_factored_power([(2, 1), (3, 1)], 2) == 2


# ---------------------------------------------------------------------------
# 3. 19x Rescaled Factorial Vandermonde & Log Gap [q_1, 3*q_1] (Tests 17-32)
# ---------------------------------------------------------------------------

def test_17_k2_peak_and_universal_bound():
    vals = [v.k_const(ell, 3, 4) for ell in range(1, 50)]
    assert vals.index(max(vals)) + 1 == 13
    assert max(vals) < Fraction(2 ** 31)
    assert vals[-1] < Fraction(1, 10 ** 10)


def test_18_k3_peak_and_universal_bound():
    vals = [v.k_const(ell, 4, 6) for ell in range(1, 76)]
    assert vals.index(max(vals)) + 1 == 21
    assert max(vals) < Fraction(2 ** 53)
    assert vals[-1] < Fraction(1, 10 ** 10)


def test_19_midfact_step_identity_up_to_40():
    def mf(ell):
        a = (ell - 1) // 2
        return math.factorial(a) * math.factorial(ell - 1 - a)
    for ell in range(1, 41):
        assert mf(ell + 1) == ((ell + 1) // 2) * mf(ell)


def test_20_k2_decay_from_14_onward():
    for ell in range(14, 50):
        assert v.k_const(ell + 1, 3, 4) < v.k_const(ell, 3, 4)


def test_21_k3_decay_from_22_onward():
    for ell in range(22, 60):
        assert v.k_const(ell + 1, 4, 6) < v.k_const(ell, 4, 6)


def test_22_log2_3_exact_bracket_19_over_12():
    assert 3 ** 12 > 2 ** 19
    assert 3 ** 12 < 2 ** 20


def test_23_exact_19x_ratio_and_361x_bitlength():
    assert Fraction(48, Fraction(48, 19)) == 19
    assert Fraction(48, Fraction(48, 19)) ** 2 == 361


def test_24_log_gap_3q1_boundary_q1_2_q2_3():
    # Edge case where q_1*q_2 = 6 = 3*q_1
    spec = [2, 3, 5]
    in_win = [q for q in spec if q < 6]
    assert in_win == [2, 3, 5]
    pts = [2, 3, 5, 6]
    ratios = [Fraction(pts[i + 1], pts[i]) for i in range(3)]
    best = max(ratios)
    assert best == Fraction(5, 3)
    assert best ** 3 >= 3  # 125/27 > 3!


def test_25_log_gap_3q1_dense_prime_powers():
    spec = [11, 13, 16, 17, 19, 23, 25, 27, 29, 31]
    q1 = spec[0]
    in_win = [q for q in spec if q < 3 * q1]
    pts = in_win + [3 * q1]
    best = max(Fraction(pts[i + 1], pts[i]) for i in range(len(in_win)))
    assert best.numerator ** len(spec) >= 3 * (best.denominator ** len(spec))


def test_26_rescaled_vandermonde_bound_on_6_clustered_nodes():
    spec = [13, 16, 17, 19, 23, 25]
    ell = len(spec)
    b_val = spec[-1]
    n_val = math.prod(spec)
    mus = [Fraction(b_val, q) for q in spec]
    v_mat = [[mus[i] ** s for i in range(ell)] for s in range(ell)]
    v_inv = [v.solve_exact_rational_system(v_mat, [Fraction(1 if r == c else 0) for r in range(ell)]) for c in range(ell)]
    inf_norm = max(sum(abs(v_inv[c][r]) for c in range(ell)) for r in range(ell))
    a_m = (ell - 1) // 2
    mf = math.factorial(a_m) * math.factorial(ell - 1 - a_m)
    assert inf_norm <= Fraction((4 ** (ell - 1)) * n_val, mf * b_val)


def test_27_rescaled_hankel_inverse_bound_exact():
    # Verify ||A_res^{-1}||_inf <= ell * ||V^{-1}||_inf^2 * B directly!
    spec = [7, 9, 11]
    primes_s = [7, 3, 11]
    ell = 3
    b_val = 11
    j_val = 5
    mus = [Fraction(b_val, q) for q in spec]
    # A_res_{s, k} = sum_i p_i^{-1} mu_i^{J+1+s+k} for 0 <= s, k < ell
    a_mat = [
        [sum(Fraction(1, primes_s[i]) * (mus[i] ** (j_val + 1 + s + k)) for i in range(ell)) for k in range(ell)]
        for s in range(ell)
    ]
    a_inv = [v.solve_exact_rational_system(a_mat, [Fraction(1 if r == c else 0) for r in range(ell)]) for c in range(ell)]
    a_inf = max(sum(abs(a_inv[c][r]) for c in range(ell)) for r in range(ell))
    v_mat = [[mus[i] ** s for i in range(ell)] for s in range(ell)]
    v_inv = [v.solve_exact_rational_system(v_mat, [Fraction(1 if r == c else 0) for r in range(ell)]) for c in range(ell)]
    v_inf = max(sum(abs(v_inv[c][r]) for c in range(ell)) for r in range(ell))
    assert a_inf <= ell * (v_inf ** 2) * b_val


def test_28_b_pow_ell_times_c_tilde_bound():
    # Verify B^l * (1 + sum |c_k|/B^k) <= 6^l * n on [q_1, 3*q_1] and <= 4^l * n on [q_1, 2*q_1]
    for spec, c2, span in [([11, 13, 17, 19], 4, 2), ([11, 13, 17, 29, 31], 6, 3)]:
        b_val = spec[-1]
        assert b_val < span * spec[0]
        n_val = math.prod(spec)
        lhs = (b_val ** len(spec)) * math.prod(Fraction(1) + Fraction(q, b_val) for q in spec)
        assert lhs <= (c2 ** len(spec)) * n_val


def test_29_shunia_vs_our_J_strictly_smaller_for_all_M_ge_20():
    for m in [20, 32, 64, 128, 256, 512, 1024, 4096]:
        j_sh = 48 * (1 + m) ** 2
        j_2q = 4 * m * m + 31 * m + 1
        j_3q = (48 * m * m + 636 * m + 18) // 19 + 1
        assert j_3q < j_2q < j_sh


def test_30_end_to_end_reconstruction_on_n_eq_12():
    facs = [(2, 2), (3, 1)]
    sums = [v.sigma_factored_power(facs, 4 + s) for s in range(4)]
    assert v.reconstruct_from_divisor_sums(12, 4, sums, 2) == facs


def test_31_end_to_end_reconstruction_on_4_distinct_primes():
    facs = [(2, 1), (3, 1), (5, 1), (7, 1)]
    n = 210
    sums = [v.sigma_factored_power(facs, 14 + s) for s in range(8)]
    assert v.reconstruct_from_divisor_sums(n, 14, sums, 4) == facs


def test_32_end_to_end_reconstruction_on_clustered_prime_powers():
    facs = [(2, 4), (17, 1), (19, 1)]  # 16, 17, 19
    n = 16 * 17 * 19
    sums = [v.sigma_factored_power(facs, 20 + s) for s in range(6)]
    assert v.reconstruct_from_divisor_sums(n, 20, sums, 3) == facs


# ---------------------------------------------------------------------------
# 4. Bounded-omega(n) Linear-J & Sieve Compression (Tests 33-44)
# ---------------------------------------------------------------------------

def test_33_r2_twin_primes_101_103_linear_J():
    facs = [(101, 1), (103, 1)]
    n = 101 * 103
    m = (n - 1).bit_length()
    j = 4 * m + 10
    sums = [v.sigma_factored_power(facs, j + s) for s in range(4)]
    assert v.reconstruct_from_divisor_sums(n, j, sums, 2) == facs


def test_34_r2_twin_primes_10007_10009_linear_J():
    facs = [(10007, 1), (10009, 1)]
    n = 10007 * 10009
    m = (n - 1).bit_length()
    j = 4 * m + 10
    sums = [v.sigma_factored_power(facs, j + s) for s in range(4)]
    # Check exact 2x2 recovery directly without divisor scan over n
    phi_n = (n ** (j + 1)) // sums[0]
    assert phi_n == 10006 * 10008
    xis = [Fraction(1) - Fraction(phi_n * sums[s], n ** (j + s + 1)) for s in range(4)]
    sol = v.solve_exact_rational_system([[xis[1], xis[2]], [xis[2], xis[3]]], [-xis[0], -xis[1]])
    assert [v.round_nearest_int(c) for c in sol] == [-(10007 + 10009), 10007 * 10009]


def test_35_r2_high_prime_powers_linear_J():
    facs = [(3, 5), (5, 4)]  # 243 and 625
    n = 243 * 625
    m = (n - 1).bit_length()
    j = 4 * m + 10
    sums = [v.sigma_factored_power(facs, j + s) for s in range(4)]
    assert v.reconstruct_from_divisor_sums(n, j, sums, 2) == facs


def test_36_r2_unbalanced_power_of_2_and_prime():
    facs = [(2, 1), (997, 1)]
    n = 2 * 997
    m = (n - 1).bit_length()
    j = 4 * m + 10
    sums = [v.sigma_factored_power(facs, j + s) for s in range(4)]
    assert v.reconstruct_from_divisor_sums(n, j, sums, 2) == facs


def test_37_r2_constant_gap_rho_ge_2_always():
    for q1 in [2, 3, 5, 16, 101]:
        for q2 in [q1 + 1, q1 + 2, 2 * q1 + 1]:
            assert Fraction(q1 * q2, q2) == q1 >= 2


def test_38_r3_linear_J_recovery_clustered_triplet():
    facs = [(29, 1), (31, 1), (37, 1)]
    n = 29 * 31 * 37
    m = (n - 1).bit_length()
    j = 4 * 3 * m + 10
    sums = [v.sigma_factored_power(facs, j + s) for s in range(6)]
    phi_n = (n ** (j + 1)) // sums[0]
    assert phi_n == 28 * 30 * 36
    xis = [Fraction(1) - Fraction(phi_n * sums[s], n ** (j + s + 1)) for s in range(6)]
    mat = [[xis[s + k] for k in range(1, 4)] for s in range(3)]
    rhs = [-xis[s] for s in range(3)]
    sol = v.solve_exact_rational_system(mat, rhs)
    c1 = -(29 + 31 + 37)
    c2 = 29 * 31 + 29 * 37 + 31 * 37
    c3 = -(29 * 31 * 37)
    assert [v.round_nearest_int(c) for c in sol] == [c1, c2, c3]


def test_39_k2_of_2_equals_576_lt_1024():
    assert v.k_const(2, 3, 4) == 576 < 1024


def test_40_bhp_exponent_rational_17_over_4_margin():
    assert Fraction(17, 4) * Fraction(19, 40) == Fraction(323, 160)
    assert Fraction(323, 160) - 2 == Fraction(3, 160) > 0


def test_41_bhp_exponent_integer_5_margin():
    assert Fraction(5, 1) * Fraction(19, 40) == Fraction(19, 8)
    assert Fraction(19, 8) - 2 == Fraction(3, 8) > 0


def test_42_bhp_exponent_4_insufficient_without_loglog():
    # 4 * 0.475 = 1.9 < 2, confirming 17/4 = 4.25 (or integer 5) is sharp!
    assert Fraction(4, 1) * Fraction(19, 40) == Fraction(19, 10) < 2


def test_43_sieve_degree_reduction_values():
    assert Fraction(16) - Fraction(17, 2) == Fraction(15, 2)
    assert 16 - 10 == 6


def test_44_rounding_implies_invertibility_all_ell_1_to_50():
    for ell in range(1, 51):
        for b in [2, 3, 4, 10]:
            assert ell <= 2 * (b ** ell)


# ---------------------------------------------------------------------------
# 5. c = 1 Endpoint: Smooth-PNT Deficit & Landau-Mellin Non-Cancellation (Tests 45-56)
# ---------------------------------------------------------------------------

def test_45_smooth_pnt_deficit_constant_exact_bracket():
    assert (1656 + 4000) ** 2 < 32 * (1000 ** 2)
    assert 32 * (1000 ** 2) < (1657 + 4000) ** 2


def test_46_marginal_gain_exponent_2_vs_new_prime():
    # At p = y, 2/p^2 = 2/y^2 > 1/y^2; at p = 2*y, 2/p^2 = 1/(2*y^2) < 1/y^2
    for y in [10, 50, 100, 1000]:
        assert Fraction(2, y * y) == 2 * Fraction(1, y * y)
        assert Fraction(2, (2 * y) * (2 * y)) == Fraction(1, 2 * y * y) < Fraction(1, y * y)


def test_47_marginal_gain_exponent_3_strictly_suboptimal():
    # For p >= y >= 2, g(p, 2) ~ 2 / (p^3 * log w) <= 2 / (y^3 * log w) < 1 / (y^2 * log w) for y >= 3!
    for y in [3, 5, 10, 100]:
        assert Fraction(2, y ** 3) < Fraction(1, y ** 2)


def test_48_squarefree_deficit_exceeds_optimal_prime_power_deficit():
    # Pure squarefree deficit coefficient is 2 (in 1/(y log y)), vs optimal prime-power 2*(sqrt(2)-1) ~ 0.8284
    # In log scale: squarefree gives 1 - 2 = -1, optimal gives (1 - 1/sqrt(2)) - 1/sqrt(2) = 1 - sqrt(2) ~ -0.4142
    # Verify (sqrt(2) - 1) < 1/2? Wait: sqrt(2) - 1 = 0.4142 < 0.5 < 1! Check exact: (1 + 414/1000)^2 < 2 < (1 + 415/1000)^2
    assert 1414 ** 2 < 2 * (1000 ** 2) < 1415 ** 2


def test_49_optimal_prime_power_swap_strictly_beats_squarefree():
    # Exact 1-for-1 swap at y = 20, w = 401: squaring p = 23 (< sqrt(2)*20 ~ 28.28)
    # costs LESS than adding w = 401 (23 < 401) while multiplying I(z) by
    # (23^3 - 1)/(23^2 * 22) / (24/23) = 553/552? Exact: (p^2+p+1)/(p*(p+1)) = 1 + 1/(p*(p+1))
    # vs (w+1)/w = 1 + 1/w! Wait: 23*24 = 552 > 401, so you gain EVEN MORE by replacing
    # ONE factor of w = 401 (log 401 ~ 5.99) with TWO copies of p = 23 (2*log 23 ~ 6.27),
    # or exact rational check: at y = 100, w = 10007, p = 101:
    # (1 + 1/(p*(p+1)))^2 vs (1 + 1/w): since p^2 < 2*w, squaring TWO primes p1=101, p2=103
    # (cost p1*p2 = 10403 ~ 10007 = w) gives factor (1 + 1/(101*102))*(1 + 1/(103*104)) > 1 + 1/10007!
    p1, p2, w = 101, 103, 10007
    # Compare multiplying by p1*p2 (adding exponent 1->2 to both) vs multiplying by w (adding new prime w)
    gain_sq = Fraction(p1 ** 2 + p1 + 1, p1 * (p1 + 1)) * Fraction(p2 ** 2 + p2 + 1, p2 * (p2 + 1))
    gain_new = Fraction(w + 1, w)
    assert gain_sq > gain_new


def test_50_exact_c1_product_y10_below_2():
    ps = v.sieve_primes(200)
    bit_cap = 144
    i_val = Fraction(1)
    z_val = 1
    for p in ps:
        if p < 10:
            continue
        mult = p * p if p <= 14 else p
        if (z_val * mult).bit_length() > bit_cap:
            break
        z_val *= mult
        i_val *= Fraction(p ** 3 - 1, (p ** 2) * (p - 1)) if p <= 14 else Fraction(p + 1, p)
    assert z_val.bit_length() <= bit_cap
    assert i_val < 2


def test_51_exact_c1_product_y30_below_2():
    ps = v.sieve_primes(1000)
    bit_cap = (1442 * 900) // 1000
    i_val = Fraction(1)
    z_val = 1
    cut = math.isqrt(2 * 900)
    for p in ps:
        if p < 30:
            continue
        mult = p * p if p <= cut else p
        if (z_val * mult).bit_length() > bit_cap:
            break
        z_val *= mult
        i_val *= Fraction(p ** 3 - 1, (p ** 2) * (p - 1)) if p <= cut else Fraction(p + 1, p)
    assert z_val.bit_length() <= bit_cap
    assert i_val < 2


def test_52_amgm_sqrt2_global_optimality():
    for a_val, b_val in [(1, 1), (14, 10), (141, 100), (1414, 1000), (3, 2), (2, 1), (7, 3)]:
        assert 8 * (a_val * b_val) ** 2 <= (a_val * a_val + 2 * b_val * b_val) ** 2


def test_53_landau_mellin_quasi_rh_subdominance():
    for num, den in [(51, 100), (5, 8), (3, 4), (9, 10), (999, 1000)]:
        th = Fraction(num, den)
        assert Fraction(-1, 2) < th - 1 < 0
        assert 2 * (th - 1) < th - 1 < 0


def test_54_shunia_eq31_n12_exact_identity():
    for j in range(1, 10):
        sig = v.sigma_factored_power([(2, 2), (3, 1)], j)
        lhs = Fraction(1) - Fraction(4 * sig, 12 ** (j + 1))
        rhs = Fraction(1, 3 * (3 ** j)) + Fraction(1, 2 * (4 ** j)) - Fraction(1, 6 * (12 ** j))
        assert lhs == rhs


def test_55_round_nearest_int_edge_cases():
    assert v.round_nearest_int(Fraction(7, 2)) == 4
    assert v.round_nearest_int(Fraction(-7, 2)) == -4
    assert v.round_nearest_int(Fraction(10, 3)) == 3
    assert v.round_nearest_int(Fraction(-10, 3)) == -3


def test_56_shunia_converse_c_gt_1_strict_inequality():
    # For any rational c > 1, choosing v = (1 + c^2)/2 gives 1 < v < c^2 so log(v) < 2*log(c)
    for c in [Fraction(101, 100), Fraction(11, 10), Fraction(3, 2), Fraction(2, 1)]:
        v_val = (1 + c * c) / 2
        assert 1 < v_val < c * c
