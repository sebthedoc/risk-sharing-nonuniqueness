#!/usr/bin/env python3
"""
check_corner.py — Exact symbolic + 80-digit mpmath asymptotic analysis of
det(A_r), D(A_r, B_r), and det(B_r) as delta = (eps_0, eps_1, 1 - eps_0 - eps_1) -> (0, 0, 1)
for Anthropelos & Kardaras (2017), n = 3.

Covers:
  1. Regular regime: w_0, w_1 = Theta(1), w_2 = eps * y (exact 3-CS theorem!)
  2. Asymmetric scaling: eps_0 << eps_1 (alpha -> 0) and eps_1 << eps_0 (beta -> 0)
  3. Collapse regime: w_0 = eps_0 * x_0 on a subset of states (and/or w_1 = eps_1 * x_1)
  4. Exact verification of the negative D(A_r, B_r) / det(A_r) phenomenon and cancellation
"""

import mpmath as mp
import numpy as np

mp.mp.dps = 80


def mp_eval(d_list, q_list, w_list):
    """Exact 80-digit evaluation from (d, q, w)."""
    with mp.workdps(80):
        d = [mp.mpf(x) for x in d_list]
        q = [mp.mpf(x) for x in q_list]
        m = len(q)
        w = [[mp.mpf(w_list[i][s]) for s in range(m)] for i in range(3)]
        dneg = [mp.mpf(1) - d[i] for i in range(3)]
        C = [[w[i][s] - dneg[i] for s in range(m)] for i in range(3)]
        b = [[w[i][s] / (w[i][s] + d[i]) for s in range(m)] for i in range(3)]
        S = [sum(d[i] * b[i][s] for i in range(3)) for s in range(m)]
        E = [[sum(q[s] * b[i][s] * b[j][s] / S[s] for s in range(m)) for j in range(3)] for i in range(3)]
        B = [[sum(q[s] * C[i][s] * b[j][s] / S[s] for s in range(m)) for j in range(3)] for i in range(3)]
        detA = d[0] * E[2][0] * E[0][1] + d[1] * E[0][1] * E[1][2] + d[2] * E[1][2] * E[2][0]
        DAB = E[1][2] * B[0][0] + E[2][0] * B[1][1] + E[0][1] * B[2][2]
        detB = (B[0][0] * B[1][1] - B[0][1] * B[1][0]) / d[2]
        DB = DAB + detB
        return {
            "E": E, "B": B, "S": S, "b": b,
            "detA": detA, "DAB": DAB, "detB": detB, "DB": DB,
            "R": DB / detA, "DAB_r": DAB / detA, "detB_r": detB / detA,
            "detJ_r": (detA + DB) / detA,
        }


def test_regular_regime():
    print("=" * 72)
    print("1. REGULAR REGIME: w_0 = 1 + z + eps*w01, w_1 = 1 - z + eps*w11, w_2 = eps*y")
    print("=" * 72)
    q = [mp.mpf("0.2"), mp.mpf("0.3"), mp.mpf("0.5")]
    y = [mp.mpf("0.2"), mp.mpf("0.6"), mp.mpf("1.56")]
    z = [mp.mpf("0.8"), mp.mpf("-0.5"), mp.mpf("-0.02")]
    alpha = mp.mpf("0.3")
    beta = mp.mpf("0.7")
    w01 = [mp.mpf("-0.5"), mp.mpf("0.1"), mp.mpf("-0.46")]
    w11 = [-y[s] - w01[s] for s in range(3)]

    h = [1 / (1 + y[s]) for s in range(3)]
    mu = sum(q[s] * h[s] for s in range(3))
    w00 = [1 + z[s] for s in range(3)]
    w10 = [1 - z[s] for s in range(3)]
    K = sum(q[s] * z[s] * h[s] for s in range(3))
    psi = [alpha / w00[s] - beta / w10[s] for s in range(3)]

    lim_detA = 1 - mu
    lim_DAB = (
        (2 * mu - 1)
        - (1 - mu) * sum(q[s] * h[s] * z[s] * psi[s] for s in range(3))
        + K * sum(q[s] * h[s] * y[s] * psi[s] for s in range(3))
    )
    lim_detB = (
        -(2 * mu - 1) * sum(q[s] * h[s] * z[s] * psi[s] for s in range(3))
        - K * sum(q[s] * (y[s] - 1) * h[s] * psi[s] for s in range(3))
    )
    # Exact 3-Cauchy-Schwarz formula for lim (DAB + detB):
    cs2 = 2 * mu - 1
    cs0 = sum(q[s] * h[s] * w00[s] for s in range(3)) * sum(q[s] * h[s] / w00[s] for s in range(3)) - mu ** 2
    cs1 = sum(q[s] * h[s] * w10[s] for s in range(3)) * sum(q[s] * h[s] / w10[s] for s in range(3)) - mu ** 2
    lim_DB_cs = cs2 + alpha * cs0 + beta * cs1

    print(f"lim detA         = {mp.nstr(lim_detA, 20)}")
    print(f"lim DAB          = {mp.nstr(lim_DAB, 20)}")
    print(f"lim detB         = {mp.nstr(lim_detB, 20)}")
    print(f"lim DAB + detB   = {mp.nstr(lim_DAB + lim_detB, 20)}")
    print(f"3-CS formula     = {mp.nstr(lim_DB_cs, 20)}")
    print(f"  diff           = {mp.nstr(abs((lim_DAB + lim_detB) - lim_DB_cs), 5)}")
    print(f"  CS_2 = {mp.nstr(cs2, 12)}, alpha*CS_0 = {mp.nstr(alpha*cs0, 12)}, beta*CS_1 = {mp.nstr(beta*cs1, 12)}")
    print()

    for exp in [4, 8, 12, 18]:
        eps = mp.mpf(10) ** (-exp)
        d = [alpha * eps, beta * eps, 1 - eps]
        w = [
            [w00[s] + eps * w01[s] for s in range(3)],
            [w10[s] + eps * w11[s] for s in range(3)],
            [eps * y[s] for s in range(3)],
        ]
        res = mp_eval(d, q, w)
        print(
            f"eps=1e-{exp:2d} | detA err={mp.nstr(abs(res['detA']-lim_detA), 3)} "
            f"| DAB err={mp.nstr(abs(res['DAB']-lim_DAB), 3)} "
            f"| detB err={mp.nstr(abs(res['detB']-lim_detB), 3)} "
            f"| D+B err={mp.nstr(abs(res['DB']-lim_DB_cs), 3)}"
        )


def test_asymmetric_scaling():
    print("\n" + "=" * 72)
    print("2. ASYMMETRIC SCALING: eps_0 << eps_1 (alpha -> 0, beta -> 1)")
    print("=" * 72)
    q = [mp.mpf("0.2"), mp.mpf("0.3"), mp.mpf("0.5")]
    y = [mp.mpf("0.2"), mp.mpf("0.6"), mp.mpf("1.56")]
    z = [mp.mpf("0.8"), mp.mpf("-0.5"), mp.mpf("-0.02")]
    h = [1 / (1 + y[s]) for s in range(3)]
    mu = sum(q[s] * h[s] for s in range(3))
    w00 = [1 + z[s] for s in range(3)]
    w10 = [1 - z[s] for s in range(3)]
    cs2 = 2 * mu - 1
    cs1 = sum(q[s] * h[s] * w10[s] for s in range(3)) * sum(q[s] * h[s] / w10[s] for s in range(3)) - mu ** 2
    lim_DB = cs2 + cs1
    lim_detA = 1 - mu
    print(f"Predicted lim detA = {mp.nstr(lim_detA, 18)}")
    print(f"Predicted lim D+B  = {mp.nstr(lim_DB, 18)}")

    for e1_exp, e0_exp in [(6, 12), (6, 18), (8, 16), (8, 24)]:
        e1 = mp.mpf(10) ** (-e1_exp)
        e0 = mp.mpf(10) ** (-e0_exp)
        eps = e0 + e1
        alpha = e0 / eps
        w01 = [-alpha for _ in range(3)]
        w11 = [-y[s] - w01[s] for s in range(3)]
        d = [e0, e1, 1 - eps]
        w = [
            [w00[s] + eps * w01[s] for s in range(3)],
            [w10[s] + eps * w11[s] for s in range(3)],
            [eps * y[s] for s in range(3)],
        ]
        res = mp_eval(d, q, w)
        print(
            f"e0=1e-{e0_exp:2d}, e1=1e-{e1_exp:2d} | "
            f"detA={mp.nstr(res['detA'], 12)} (err={mp.nstr(abs(res['detA']-lim_detA), 3)}) | "
            f"D+B={mp.nstr(res['DB'], 12)} (err={mp.nstr(abs(res['DB']-lim_DB), 3)})"
        )


def test_collapse_regime():
    print("\n" + "=" * 72)
    print("3. COLLAPSE REGIME: w_0(s) = eps_0 * x_0(s) on a state subset (b_0 < 1)")
    print("=" * 72)
    # State 0 has w_0 = eps_0 * x0 (so b_0 -> x0 / (1 + x0) < 1), states 1, 2 have w_0 = Theta(1)
    q = [mp.mpf("0.2"), mp.mpf("0.3"), mp.mpf("0.5")]
    y = [mp.mpf("0.5"), mp.mpf("1.0"), mp.mpf("1.2")]  # 0.1 + 0.3 + 0.6 = 1.0
    alpha = mp.mpf("0.4")
    beta = mp.mpf("0.6")
    x0_0 = mp.mpf("2.0")  # so b_0(0) -> 2/3
    # w_0(0) = eps_0 * x0_0, w_0(1) = 1.5, w_0(2) = (1 - q_1 * 1.5) / q_2 = 0.55 / 0.5 = 1.1
    # Adjust w_0(2) by O(eps) so E[w_0] = 1 - eps_0
    w0_base = [mp.mpf("0"), mp.mpf("1.5"), mp.mpf("1.1")]
    # exact w_0(2) = (1 - eps_0 - q_0 * eps_0 * x0_0 - q_1 * 1.5) / q_2
    # w_1(s) = 2 - w_0(s) - eps * y(s)
    # Check E[w_1] = 2 - (1 - eps_0) - eps = 1 - eps_1! Automatically exact!

    # Analytic limit of eps * DAB and eps * detB:
    b0_lim = [x0_0 / (1 + x0_0), mp.mpf(1), mp.mpf(1)]
    b1_lim = [mp.mpf(1), mp.mpf(1), mp.mpf(1)]
    S_lim = [alpha * b0_lim[s] + beta * b1_lim[s] + y[s] for s in range(3)]
    z_lim = [w0_base[s] - 1 for s in range(3)]  # [-1, 0.5, 0.1], E[z] = -0.2 + 0.15 + 0.05 = 0!
    E12_lim = sum(q[s] * b1_lim[s] * y[s] / S_lim[s] for s in range(3))
    E20_lim = sum(q[s] * b0_lim[s] * y[s] / S_lim[s] for s in range(3))
    E01_eps_lim = sum(q[s] * b0_lim[s] * b1_lim[s] / S_lim[s] for s in range(3))
    detA_lim = alpha * E20_lim * E01_eps_lim + beta * E01_eps_lim * E12_lim + E12_lim * E20_lim
    B00_eps = sum(q[s] * z_lim[s] * b0_lim[s] / S_lim[s] for s in range(3))
    B11_eps = sum(q[s] * (-z_lim[s]) * b1_lim[s] / S_lim[s] for s in range(3))
    DAB_eps_lim = E12_lim * B00_eps + E20_lim * B11_eps

    # Exact eps * detB limit:
    # Since B00 = K0/eps + ..., B11 = -K1/eps + ..., B01 = K1/eps + ..., B10 = -K0/eps + ...
    # where K0 = E[z * b0 / S_lim], K1 = E[z * b1 / S_lim]
    # Use row-sum trick: B00+B10 = -B20 = -E[(y-1)*b0/S_lim] + O(eps)
    #                    B01+B11 = -B21 = -E[(y-1)*b1/S_lim] + O(eps)
    # det(B00, B01; -B20, -B21) = (1/eps) * (-K0 * E[(y-1)*b1/S_lim] + K1 * E[(y-1)*b0/S_lim]) + O(1)
    K0 = sum(q[s] * z_lim[s] * b0_lim[s] / S_lim[s] for s in range(3))
    K1 = sum(q[s] * z_lim[s] * b1_lim[s] / S_lim[s] for s in range(3))
    B20_lim = sum(q[s] * (y[s] - 1) * b0_lim[s] / S_lim[s] for s in range(3))
    B21_lim = sum(q[s] * (y[s] - 1) * b1_lim[s] / S_lim[s] for s in range(3))
    detB_eps_lim = -K0 * B21_lim + K1 * B20_lim

    print(f"b0_lim = {[float(x) for x in b0_lim]}")
    print(f"K0 = E[z b0 / S_lim] = {mp.nstr(K0, 12)}, K1 = E[z b1 / S_lim] = {mp.nstr(K1, 12)}")
    print(f"Predicted lim detA       = {mp.nstr(detA_lim, 18)}")
    print(f"Predicted lim eps * DAB  = {mp.nstr(DAB_eps_lim, 18)}")
    print(f"Predicted lim eps * detB = {mp.nstr(detB_eps_lim, 18)}")
    print(f"Predicted lim eps * (D+B)= {mp.nstr(DAB_eps_lim + detB_eps_lim, 18)}")
    print()

    # WAIT A SECOND! SIMPLIFY DAB_eps_lim + detB_eps_lim:
    # DAB_eps_lim  = E12 * K0 - E20 * K1
    # detB_eps_lim = -B21 * K0 + B20 * K1
    # ADD THEM:
    #   (E12 - B21) * K0 - (E20 - B20) * K1
    # And E12 - B21 = E[y*b1/S] - E[(y-1)*b1/S] = E[b1/S]!!
    # And E20 - B20 = E[y*b0/S] - E[(y-1)*b0/S] = E[b0/S]!!
    # SO:
    #   lim eps * (DAB + detB) = E[b1/S] * E[z*b0/S] - E[b0/S] * E[z*b1/S]!!
    # Since z = w0 - 1:
    #   = E[b1/S] * E[w0*b0/S] - E[b0/S] * E[w0*b1/S]
    # And on the collapsed state w0 = 0 while b0 < 1, on non-collapsed states w0 > 0 while b0 = 1!
    # CHECK: b1 = 1 everywhere, w0 = 0 where b0 < 1, b0 = 1 where w0 > 0!
    # So E[w0*b0/S] = E[w0/S] = E[w0*b1/S]!!
    # THEREFORE:
    #   lim eps * (DAB + detB) = (E[1/S] - E[b0/S]) * E[w0/S]
    #                          = E[(1 - b0)/S] * E[w0/S] >= 0!!!!!!
    simple_DB = (
        sum(q[s] * b1_lim[s] / S_lim[s] for s in range(3)) * K0
        - sum(q[s] * b0_lim[s] / S_lim[s] for s in range(3)) * K1
    )
    print(f"E[(1-b0)/S]*E[w0/S]      = {mp.nstr(sum(q[s]*(1-b0_lim[s])/S_lim[s] for s in range(3)) * sum(q[s]*w0_base[s]/S_lim[s] for s in range(3)), 18)}")
    print(f"Simple formula           = {mp.nstr(simple_DB, 18)}")
    print()

    for exp in [4, 8, 12, 18]:
        eps = mp.mpf(10) ** (-exp)
        e0 = alpha * eps
        e1 = beta * eps
        d = [e0, e1, 1 - eps]
        w0 = [e0 * x0_0, mp.mpf("1.5"), (1 - e0 - q[0] * e0 * x0_0 - q[1] * mp.mpf("1.5")) / q[2]]
        w1 = [2 - w0[s] - eps * y[s] for s in range(3)]
        w2 = [eps * y[s] for s in range(3)]
        res = mp_eval(d, q, [w0, w1, w2])
        print(
            f"eps=1e-{exp:2d} | detA err={mp.nstr(abs(res['detA']-detA_lim), 3)} "
            f"| eps*DAB={mp.nstr(eps*res['DAB'], 10)} (err={mp.nstr(abs(eps*res['DAB']-DAB_eps_lim), 3)}) "
            f"| eps*detB={mp.nstr(eps*res['detB'], 10)} (err={mp.nstr(abs(eps*res['detB']-detB_eps_lim), 3)}) "
            f"| eps*(D+B)={mp.nstr(eps*res['DB'], 10)}"
        )


def test_double_collapse_scan():
    print("\n" + "=" * 72)
    print("4. GENERAL COLLAPSE REGIME: BOTH b_0, b_1 in (0, 1] (arbitrary subsets!)")
    print("=" * 72)
    # EXACT general formula:
    #   lim eps * (DAB + detB) = E[b1/S] * E[z*b0/S] - E[b0/S] * E[z*b1/S]
    # Because z = w0 - 1 = 1 - w1:
    #   Notice w0 = 0 wherever b0 < 1, and w1 = 0 wherever b1 < 1!
    #   And w0 + w1 = 2!
    #   So b0 = 1 whenever w0 > 0, and b1 = 1 whenever w1 > 0!
    #   Therefore:
    #     E[b1/S] * E[(w0-1)*b0/S] - E[b0/S] * E[(w0-1)*b1/S]
    #   = E[b1/S] * E[w0/S] - E[b0/S] * E[w0*b1/S]
    #   Wait: split w0 = 2 - w1 on the second term?
    #   NO, EVEN SIMPLER! Write w0 * b0 = w0 (since b0=1 wherever w0>0)!
    #   Write (1 - b0) and (1 - b1): since w0*(1-b0)=0 and w1*(1-b1)=0 and w0+w1=2:
    #     w0 * (1 - b1) = 2 * (1 - b1)   (since w1=0 where b1<1, so w0=2 there!)
    #   Check that!!
    #     E[b1/S] * E[w0*b0/S] - E[b0/S] * E[w0*b1/S]
    #   = E[b1/S] * E[w0/S] - E[b0/S] * E[w0/S] + E[b0/S] * E[w0*(1-b1)/S]
    #   = E[(b1 - b0)/S] * E[w0/S] + 2 * E[b0/S] * E[(1-b1)/S]
    #   = E[(1-b0)/S] * E[w0/S] - E[(1-b1)/S] * E[w0/S] + 2 * E[b0/S] * E[(1-b1)/S]
    #   Wait: since w0 = 2 - w1:
    #   = E[(1-b0)/S] * E[w0/S] + E[(1-b1)/S] * (2*E[b0/S] - E[w0/S])
    #   = E[(1-b0)/S] * E[w0/S] + E[(1-b1)/S] * (E[w1/S] - 2*E[(1-b0)/S])!
    #   WHOA!! THAT'S:
    #     E[(1-b0)/S] * E[w0/S] + E[(1-b1)/S] * E[w1/S] - 2 * E[(1-b0)/S] * E[(1-b1)/S]!!
    #   AND IS THAT >= 0?
    #   Since w0 >= 2*(1-b1) (pointwise! Because if b1<1 then w0=2 >= 2*(1-b1); if b1=1 then 1-b1=0 <= w0):
    #     E[w0/S] >= 2 * E[(1-b1)/S]
    #   AND w1 >= 2*(1-b0) pointwise!
    #     E[w1/S] >= 2 * E[(1-b0)/S]
    #   THEREFORE:
    #     E[(1-b0)/S] * E[w0/S] + E[(1-b1)/S] * E[w1/S] - 2 * E[(1-b0)/S] * E[(1-b1)/S]
    #     >= 2 * E[(1-b0)/S] * E[(1-b1)/S] >= 0
    #   **WAIT A SECOND. CHECK WITH RANDOM DOUBLE-COLLAPSE SAMPLES!**
    rng = np.random.default_rng(7)
    min_val = float("inf")
    min_identity_err = 0.0
    for trial in range(50000):
        # State 0: w0=0, w1=2, b0 in (0,1), b1=1
        # State 1: w0=2, w1=0, b0=1, b1 in (0,1)
        # State 2: w0 in (0,2), w1=2-w0, b0=1, b1=1
        # Choose q so E[w0] = 1
        q = rng.dirichlet([1.0, 1.0, 1.0])
        if np.min(q) < 1e-6:
            continue
        w0_2 = (1.0 - 2.0 * q[1]) / q[2]
        if not (0.0 < w0_2 < 2.0):
            continue
        w0 = np.array([0.0, 2.0, w0_2])
        w1 = 2.0 - w0
        z = w0 - 1.0
        b0 = np.array([rng.uniform(0.0, 1.0), 1.0, 1.0])
        b1 = np.array([1.0, rng.uniform(0.0, 1.0), 1.0])
        y = rng.exponential(1.0, size=3)
        y /= np.dot(q, y)
        alpha = rng.uniform(1e-4, 1.0 - 1e-4)
        beta = 1.0 - alpha
        S = alpha * b0 + beta * b1 + y

        val = np.dot(q, b1 / S) * np.dot(q, z * b0 / S) - np.dot(q, b0 / S) * np.dot(q, z * b1 / S)
        # Exact symmetric decomposition:
        u0 = np.dot(q, (1.0 - b0) / S)
        u1 = np.dot(q, (1.0 - b1) / S)
        W0 = np.dot(q, w0 / S)
        W1 = np.dot(q, w1 / S)
        sym = u0 * W0 + u1 * W1 - 2.0 * u0 * u1
        # Check residual after subtracting 2*u0*u1:
        #   sym = u0 * (W0 - 2*u1) + u1 * (W1 - 2*u0) + 2 * u0 * u1
        #   where W0 - 2*u1 = E[(w0 - 2*(1-b1))/S] >= 0 pointwise!!
        #         W1 - 2*u0 = E[(w1 - 2*(1-b0))/S] >= 0 pointwise!!
        err = abs(val - sym)
        min_identity_err = max(min_identity_err, err)
        if val < min_val:
            min_val = val
    print(f"  max |val - (u0*W0 + u1*W1 - 2*u0*u1)| = {min_identity_err:.3e}")
    print(f"  min lim eps*(D+B) over 50k double-collapse = {min_val:+.12e}")


def test_negative_dab_cancellation():
    print("\n" + "=" * 72)
    print("5. EXACT CANCELLATION OF HUGE NEGATIVE D(A_r, B_r) / det(A_r)")
    print("=" * 72)
    # Near-collapse in the REGULAR regime: w_0(0) = t small, q_0 > 0, K < 0
    # Wait: if w_0(0) = t << 1, w_0(1) = 1.9, w_0(2) chosen so E[w_0] = 1:
    q = [mp.mpf("0.1"), mp.mpf("0.4"), mp.mpf("0.5")]
    y = [mp.mpf("4.0"), mp.mpf("0.5"), mp.mpf("0.8")]  # E[y] = 0.4 + 0.2 + 0.4 = 1.0
    alpha = mp.mpf("0.5")
    beta = mp.mpf("0.5")
    h = [1 / (1 + y[s]) for s in range(3)]
    mu = sum(q[s] * h[s] for s in range(3))
    print(f"mu = {mp.nstr(mu, 10)}, lim detA = 1 - mu = {mp.nstr(1 - mu, 10)}")
    # Test t = w_0(0) -> 0+ in regular regime (with eps << t):
    for t_str in ["1e-1", "1e-2", "1e-3", "1e-4"]:
        t = mp.mpf(t_str)
        w00 = [t, mp.mpf("1.8"), (1 - q[0] * t - q[1] * mp.mpf("1.8")) / q[2]]
        w10 = [2 - w00[s] for s in range(3)]
        z = [w00[s] - 1 for s in range(3)]
        K = sum(q[s] * z[s] * h[s] for s in range(3))
        psi = [alpha / w00[s] - beta / w10[s] for s in range(3)]
        lim_DAB = (
            (2 * mu - 1)
            - (1 - mu) * sum(q[s] * h[s] * z[s] * psi[s] for s in range(3))
            + K * sum(q[s] * h[s] * y[s] * psi[s] for s in range(3))
        )
        lim_detB = (
            -(2 * mu - 1) * sum(q[s] * h[s] * z[s] * psi[s] for s in range(3))
            - K * sum(q[s] * (y[s] - 1) * h[s] * psi[s] for s in range(3))
        )
        lim_A = 1 - mu
        print(
            f"  t={t_str:4s} | K={mp.nstr(K, 5):>8s} | "
            f"DAB/A={mp.nstr(lim_DAB/lim_A, 7):>12s} | "
            f"detB/A={mp.nstr(lim_detB/lim_A, 7):>12s} | "
            f"(D+B)/A={mp.nstr((lim_DAB+lim_detB)/lim_A, 7):>12s}"
        )


def test_random_regular_3cs():
    print("\n" + "=" * 72)
    print("6. RANDOM 3-STATE REGULAR-REGIME CHECK OF 3-CS FORMULA (50k samples)")
    print("=" * 72)
    rng = np.random.default_rng(2026)
    min_DB = float("inf")
    min_DAB = float("inf")
    max_err = 0.0
    neg_DAB = 0
    for _ in range(50000):
        q = rng.dirichlet([1.0, 1.0, 1.0])
        if np.min(q) < 1e-6:
            continue
        y = rng.exponential(1.0, size=3)
        y /= np.dot(q, y)
        p0 = rng.dirichlet([0.5, 0.5, 0.5])
        w00 = p0 / q
        if np.min(w00) < 1e-8 or np.max(w00) >= 2.0 - 1e-8:
            continue
        w10 = 2.0 - w00
        z = w00 - 1.0
        alpha = rng.uniform(0.0, 1.0)
        beta = 1.0 - alpha
        h = 1.0 / (1.0 + y)
        mu = np.dot(q, h)
        K = np.dot(q, z * h)
        psi = alpha / w00 - beta / w10
        A = 1.0 - mu
        DAB = (2 * mu - 1) - (1 - mu) * np.dot(q, h * z * psi) + K * np.dot(q, h * y * psi)
        detB = -(2 * mu - 1) * np.dot(q, h * z * psi) - K * np.dot(q, (y - 1.0) * h * psi)
        cs2 = 2 * mu - 1
        cs0 = np.dot(q, h * w00) * np.dot(q, h / w00) - mu ** 2
        cs1 = np.dot(q, h * w10) * np.dot(q, h / w10) - mu ** 2
        DB_cs = cs2 + alpha * cs0 + beta * cs1
        scale = max(1.0, abs(DAB), abs(detB))
        max_err = max(max_err, abs((DAB + detB) - DB_cs) / scale)
        if DAB / A < 0:
            neg_DAB += 1
        min_DAB = min(min_DAB, DAB / A)
        min_DB = min(min_DB, (DAB + detB) / A)
    print(f"  max rel |DAB+detB - 3CS| = {max_err:.3e}")
    print(f"  negative DAB count       = {neg_DAB} / 50000")
    print(f"  min DAB/A                = {min_DAB:+.6f}")
    print(f"  min (D+B)/A              = {min_DB:+.12e}")


if __name__ == "__main__":
    test_regular_regime()
    test_asymmetric_scaling()
    test_collapse_regime()
    test_double_collapse_scan()
    test_negative_dab_cancellation()
    test_random_regular_3cs()
