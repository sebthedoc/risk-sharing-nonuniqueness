#!/usr/bin/env python3
"""
probe_db.py — Deep 80-digit mpmath hunt for the minimum of
    R = (D(A_r, B_r) + det(B_r)) / det(A_r)
in the exact u-simplex for n = 3, |Omega| = 3 (and checks |Omega| = 4).

In the u-parametrization (u_{i,s} = w_{i,s} + delta_i):
  u_{i,s} > delta_i > 0,  sum_i u_{i,s} = 3,  sum_s q_s u_{i,s} = 1,
  b_{i,s} = 1 - delta_i / u_{i,s},  S_s = 1 - sum_k delta_k^2 / u_{k,s}.
"""

import numpy as np
import mpmath as mp
from scipy.optimize import minimize

mp.mp.dps = 80


def build_eq(d, p):
    """Build equilibrium from d (shape 3) and p (shape 3 x m, row-stochastic)."""
    n, m = p.shape
    dneg = 1.0 - d
    W = dneg[:, None] * p
    q = W.sum(axis=0) / (n - 1.0)
    w = W / q[None, :]
    u = w + d[:, None]
    C = w - dneg[:, None]
    b = w / (w + d[:, None])
    S = (d[:, None] * b).sum(axis=0)
    E = (b * (q / S)[None, :]) @ b.T
    B = (C * (q / S)[None, :]) @ b.T
    E01, E12, E20 = float(E[0, 1]), float(E[1, 2]), float(E[2, 0])
    detA = float(d[0] * E20 * E01 + d[1] * E01 * E12 + d[2] * E12 * E20)
    DAB = float(E12 * B[0, 0] + E20 * B[1, 1] + E01 * B[2, 2])
    detB = float((B[0, 0] * B[1, 1] - B[0, 1] * B[1, 0]) / d[2])
    return q, w, u, b, S, E, B, detA, DAB, detB


def mp_eval(d_list, p_list):
    """Exact 80-digit mpmath evaluation of (detA, DAB, detB, D+B, R=(D+B)/A, detJ)."""
    with mp.workdps(80):
        d = [mp.mpf(str(x)) for x in d_list]
        sd = sum(d)
        d = [x / sd for x in d]
        p = []
        for row in p_list:
            r = [mp.mpf(str(x)) for x in row]
            sr = sum(r)
            p.append([x / sr for x in r])
        m = len(p[0])
        dneg = [mp.mpf(1) - x for x in d]
        W = [[dneg[i] * p[i][s] for s in range(m)] for i in range(3)]
        q = [sum(W[i][s] for i in range(3)) / 2 for s in range(m)]
        w = [[W[i][s] / q[s] for s in range(m)] for i in range(3)]
        u = [[w[i][s] + d[i] for s in range(m)] for i in range(3)]
        C = [[w[i][s] - dneg[i] for s in range(m)] for i in range(3)]
        b = [[w[i][s] / (w[i][s] + d[i]) for s in range(m)] for i in range(3)]
        S = [sum(d[i] * b[i][s] for i in range(3)) for s in range(m)]
        E = [[sum(q[s] * b[i][s] * b[j][s] / S[s] for s in range(m)) for j in range(3)] for i in range(3)]
        B = [[sum(q[s] * C[i][s] * b[j][s] / S[s] for s in range(m)) for j in range(3)] for i in range(3)]
        detA = d[0] * E[2][0] * E[0][1] + d[1] * E[0][1] * E[1][2] + d[2] * E[1][2] * E[2][0]
        DAB = E[1][2] * B[0][0] + E[2][0] * B[1][1] + E[0][1] * B[2][2]
        detB = (B[0][0] * B[1][1] - B[0][1] * B[1][0]) / d[2]
        DB = DAB + detB
        R = DB / detA
        detJ = detA + DB
        return d, q, w, u, detA, DAB, detB, DB, R, detJ


def softmax(x, axis=-1):
    xm = x - np.max(x, axis=axis, keepdims=True)
    e = np.exp(np.clip(xm, -50, 50))
    return e / e.sum(axis=axis, keepdims=True)


def report_cfg(label, d, p):
    dd, q, w, u, detA, DAB, detB, DB, R, detJ = mp_eval(d.tolist(), p.tolist())
    print(f"\n[{label}]")
    print(f"  d = {[float(x) for x in dd]}")
    print(f"  q = {[float(x) for x in q]}")
    print(f"  p = {[[float(x) for x in row] for row in p]}")
    print(f"  u = {[[round(float(x), 8) for x in row] for row in u]}")
    print(f"  detA   = {mp.nstr(detA, 15)}")
    print(f"  DAB    = {mp.nstr(DAB, 15)}")
    print(f"  detB   = {mp.nstr(detB, 15)}")
    print(f"  D+B    = {mp.nstr(DB, 15)}")
    print(f"  (D+B)/A= {mp.nstr(R, 15)}")
    print(f"  detJ/A = {mp.nstr(detJ / detA, 15)}")
    print(f"  DAB/A  = {mp.nstr(DAB / detA, 15)}")
    print(f"  detB/A = {mp.nstr(detB / detA, 15)}")
    return float(R)


def optimize_fixed_delta(label, d_fixed, m=3, n_trials=60, seed=0):
    rng = np.random.default_rng(seed)
    d = np.array(d_fixed, dtype=float)
    d /= d.sum()
    best_val = float("inf")
    best_p = None
    for t in range(n_trials):
        scale = rng.uniform(0.5, 12.0)
        x0 = rng.normal(0.0, scale, size=3 * m)

        def obj(x):
            pp = softmax(x.reshape(3, m), axis=1)
            pp = np.maximum(pp, 1e-18)
            pp /= pp.sum(axis=1, keepdims=True)
            try:
                _, _, _, _, _, _, _, detA, DAB, detB = build_eq(d, pp)
                if detA <= 0 or not np.isfinite(detA + DAB + detB):
                    return 1e9
                return (DAB + detB) / detA
            except Exception:
                return 1e9

        res = minimize(obj, x0, method="L-BFGS-B", bounds=[(-25, 25)] * (3 * m), options={"maxiter": 250})
        if res.fun < best_val:
            best_val = float(res.fun)
            pp = softmax(res.x.reshape(3, m), axis=1)
            pp = np.maximum(pp, 1e-18)
            pp /= pp.sum(axis=1, keepdims=True)
            best_p = pp
    print(f"  {label:38s} | min (D+B)/A = {best_val:+.10f}")
    return d, best_p, best_val


def optimize_free_delta(label, m=3, n_trials=80, seed=42):
    rng = np.random.default_rng(seed)
    best_val = float("inf")
    best_cfg = None
    for t in range(n_trials):
        if t % 3 == 0:
            # near (0,0,1)
            eps = 10.0 ** rng.uniform(-6, -1)
            d0 = eps * rng.uniform(0.1, 1.0)
            d1 = eps * rng.uniform(0.1, 1.0)
            d = np.array([d0, d1, 1.0 - d0 - d1])
        elif t % 3 == 1:
            # near (0, 1/2, 1/2)
            eps = 10.0 ** rng.uniform(-6, -1)
            d1 = 0.5 * (1.0 - eps)
            d = np.array([eps, d1, 1.0 - eps - d1])
        else:
            alpha = 10.0 ** rng.uniform(-2.0, 0.5)
            d = rng.dirichlet([alpha, alpha, alpha])
        d = np.maximum(d, 1e-10)
        d /= d.sum()
        x0 = np.concatenate([np.log(d), rng.normal(0.0, rng.uniform(0.5, 12.0), size=3 * m)])

        def obj(x):
            dd = softmax(x[:3])
            dd = np.maximum(dd, 1e-10)
            dd /= dd.sum()
            pp = softmax(x[3:].reshape(3, m), axis=1)
            pp = np.maximum(pp, 1e-18)
            pp /= pp.sum(axis=1, keepdims=True)
            try:
                _, _, _, _, _, _, _, detA, DAB, detB = build_eq(dd, pp)
                if detA <= 0 or not np.isfinite(detA + DAB + detB):
                    return 1e9
                return (DAB + detB) / detA
            except Exception:
                return 1e9

        res = minimize(obj, x0, method="L-BFGS-B", bounds=[(-25, 25)] * len(x0), options={"maxiter": 250})
        if res.fun < best_val:
            best_val = float(res.fun)
            dd = softmax(res.x[:3])
            dd = np.maximum(dd, 1e-10)
            dd /= dd.sum()
            pp = softmax(res.x[3:].reshape(3, m), axis=1)
            pp = np.maximum(pp, 1e-18)
            pp /= pp.sum(axis=1, keepdims=True)
            best_cfg = (dd, pp)
    return best_cfg[0], best_cfg[1], best_val


def random_corner_scan(n_samples=60000, m=3, seed=7):
    rng = np.random.default_rng(seed)
    min_R = float("inf")
    min_cfg = None
    neg_count = 0
    neg_detJ = 0
    min_DAB_r = float("inf")
    min_detB_r = float("inf")
    for k in range(n_samples):
        mode = k % 4
        if mode == 0:
            # general extreme Dirichlet
            alpha = 10.0 ** rng.uniform(-2.5, 0.5)
            d = rng.dirichlet([alpha, alpha, alpha])
        elif mode == 1:
            # delta -> (0, 0, 1)
            eps = 10.0 ** rng.uniform(-8, -1)
            d0 = eps * rng.uniform(0.05, 1.0)
            d1 = eps * rng.uniform(0.05, 1.0)
            d = np.array([d0, d1, 1.0 - d0 - d1])
        elif mode == 2:
            # delta -> (0, a, 1-a)
            eps = 10.0 ** rng.uniform(-8, -1)
            a = rng.uniform(0.05, 0.95)
            d = np.array([eps, (1.0 - eps) * a, (1.0 - eps) * (1.0 - a)])
        else:
            d = np.array([1.0 / 3, 1.0 / 3, 1.0 / 3])
        if np.min(d) < 1e-12:
            continue
        p_alpha = 10.0 ** rng.uniform(-2.5, 0.5)
        p = rng.dirichlet([p_alpha] * m, size=3)
        if np.min(p) < 1e-18:
            continue
        _, _, _, _, _, _, _, detA, DAB, detB = build_eq(d, p)
        if detA <= 0 or not np.isfinite(detA + DAB + detB):
            continue
        R = (DAB + detB) / detA
        if R < 0:
            neg_count += 1
        if 1.0 + R < 0:
            neg_detJ += 1
        if R < min_R:
            min_R = R
            min_cfg = (d.copy(), p.copy())
        min_DAB_r = min(min_DAB_r, DAB / detA)
        min_detB_r = min(min_detB_r, detB / detA)
    print(f"\n=== RANDOM CORNER SCAN (m={m}, {n_samples} samples) ===")
    print(f"  violations D+B < 0 : {neg_count}")
    print(f"  violations detJ < 0: {neg_detJ}")
    print(f"  min DAB/detA       = {min_DAB_r:+.10f}")
    print(f"  min detB/detA      = {min_detB_r:+.10f}")
    print(f"  min (D+B)/detA     = {min_R:+.10f}")
    return min_cfg


def main():
    min_cfg3 = random_corner_scan(60000, m=3, seed=7)
    if min_cfg3 is not None:
        report_cfg("Random corner worst m=3", min_cfg3[0], min_cfg3[1])

    print("\n=== FIXED-DELTA L-BFGS-B SWEEP (m=3) ===")
    fixed_deltas = [
        ("symmetric (1/3,1/3,1/3)", [1/3, 1/3, 1/3]),
        ("(1e-1, 1e-1, 0.8)", [0.1, 0.1, 0.8]),
        ("(1e-2, 1e-2, 0.98)", [1e-2, 1e-2, 0.98]),
        ("(1e-3, 1e-3, 0.998)", [1e-3, 1e-3, 0.998]),
        ("(1e-4, 1e-4, 0.9998)", [1e-4, 1e-4, 0.9998]),
        ("(1e-5, 1e-5, 0.99998)", [1e-5, 1e-5, 0.99998]),
        ("(1e-6, 1e-6, 0.999998)", [1e-6, 1e-6, 0.999998]),
        ("(1e-4, 2e-4, 1-3e-4)", [1e-4, 2e-4, 1 - 3e-4]),
        ("(1e-4, 0.5, 0.5-1e-4)", [1e-4, 0.5, 0.5 - 1e-4]),
        ("(1e-4, 0.1, 0.9-1e-4)", [1e-4, 0.1, 0.9 - 1e-4]),
        ("(0.05, 0.25, 0.70)", [0.05, 0.25, 0.70]),
        ("(0.2, 0.3, 0.5)", [0.2, 0.3, 0.5]),
    ]
    best_fixed = (None, None, float("inf"))
    for idx, (lbl, dd) in enumerate(fixed_deltas):
        d, p, val = optimize_fixed_delta(lbl, dd, m=3, n_trials=45, seed=100 + idx)
        if val < best_fixed[2]:
            best_fixed = (lbl, (d, p), val)

    report_cfg(f"Best fixed delta: {best_fixed[0]}", best_fixed[1][0], best_fixed[1][1])

    print("\n=== FREE-DELTA L-BFGS-B (m=3, 120 trials) ===")
    d3, p3, v3 = optimize_free_delta("free m=3", m=3, n_trials=120, seed=42)
    report_cfg("Free-delta worst m=3 (80-dps)", d3, p3)

    print("\n=== FREE-DELTA L-BFGS-B (m=4, 60 trials) ===")
    d4, p4, v4 = optimize_free_delta("free m=4", m=4, n_trials=60, seed=99)
    report_cfg("Free-delta worst m=4 (80-dps)", d4, p4)


if __name__ == "__main__":
    main()
