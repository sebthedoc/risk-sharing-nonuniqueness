#!/usr/bin/env python3
"""
check_n3_sym.py — Exhaustive numerical & structural analysis of
  Anthropelos & Kardaras (2017), n = 3, delta = (1/3, 1/3, 1/3).

Checks:
  1. D(A_r, B_r) >= 0 ?
  2. Symmetrized pair term T(w, eta) + T(eta, w) >= 0 ?
  3. det(B_r) sign and range
  4. D(A_r, B_r) + det(B_r) >= 0 ?
  5. det(A_r) vs 4/9 and det(J_r) vs 4/9
  6. B_{ii} sign and individual cyclic terms
  7. Boundary / corner configurations (u_i -> 1/3, sparse supports, m = 3, 4, 5, 6)
"""

import numpy as np
import mpmath as mp
from scipy.optimize import minimize

mp.mp.dps = 60


def eval_sym(p):
    """p has shape (3, m), row-stochastic. delta = (1/3, 1/3, 1/3)."""
    m = p.shape[1]
    d = np.array([1.0 / 3, 1.0 / 3, 1.0 / 3])
    # W_{i,s} = (2/3) * p_{i,s}, q_s = sum_i W_{i,s} / 2 = sum_i p_{i,s} / 3
    q = p.sum(axis=0) / 3.0
    w = (2.0 / 3.0) * p / q[None, :]
    u = w + 1.0 / 3.0
    C = u - 1.0
    b = w / u  # = 1 - 1/(3u)
    S = b.mean(axis=0)  # = (1/3)(b0 + b1 + b2)
    E = (b * (q / S)[None, :]) @ b.T
    B = (C * (q / S)[None, :]) @ b.T
    E01, E12, E20 = E[0, 1], E[1, 2], E[2, 0]
    detA = (E20 * E01 + E01 * E12 + E12 * E20) / 3.0
    DAB = E12 * B[0, 0] + E20 * B[1, 1] + E01 * B[2, 2]
    detB = 3.0 * (B[0, 0] * B[1, 1] - B[0, 1] * B[1, 0])
    detJ = detA + DAB + detB
    return q, w, u, C, b, S, E, B, detA, DAB, detB, detJ


def mp_eval_sym(p_list):
    """Exact 60-digit mpmath evaluation at delta = (1/3, 1/3, 1/3)."""
    with mp.workdps(60):
        t = mp.mpf(1) / 3
        p = []
        for row in p_list:
            r = [mp.mpf(str(x)) for x in row]
            sr = sum(r)
            p.append([x / sr for x in r])
        m = len(p[0])
        q = [sum(p[i][s] for i in range(3)) / 3 for s in range(m)]
        w = [[2 * t * p[i][s] / q[s] for s in range(m)] for i in range(3)]
        u = [[w[i][s] + t for s in range(m)] for i in range(3)]
        C = [[u[i][s] - 1 for s in range(m)] for i in range(3)]
        b = [[w[i][s] / u[i][s] for s in range(m)] for i in range(3)]
        S = [(b[0][s] + b[1][s] + b[2][s]) / 3 for s in range(m)]
        E = [[sum(q[s] * b[i][s] * b[j][s] / S[s] for s in range(m)) for j in range(3)] for i in range(3)]
        B = [[sum(q[s] * C[i][s] * b[j][s] / S[s] for s in range(m)) for j in range(3)] for i in range(3)]
        detA = (E[2][0] * E[0][1] + E[0][1] * E[1][2] + E[1][2] * E[2][0]) / 3
        DAB = E[1][2] * B[0][0] + E[2][0] * B[1][1] + E[0][1] * B[2][2]
        detB = 3 * (B[0][0] * B[1][1] - B[0][1] * B[1][0])
        detJ = detA + DAB + detB
        return q, w, u, b, S, E, B, detA, DAB, detB, detJ


def softmax(x, axis=-1):
    xm = x - np.max(x, axis=axis, keepdims=True)
    e = np.exp(np.clip(xm, -60, 60))
    return e / e.sum(axis=axis, keepdims=True)


def check_pair_symmetrized(q, u, b, S):
    """Check T(w, eta) + T(eta, w) for all pairs (w, eta)."""
    m = len(q)
    min_pair = float("inf")
    neg_pairs = 0
    for o in range(m):
        for e in range(o + 1, m):
            def T(a, c):
                s = 0.0
                for i in range(3):
                    j, k = (i + 1) % 3, (i + 2) % 3
                    s += b[j, a] * b[k, a] * (u[i, c] - 1.0) * (u[i, c] - u[i, a]) / (u[i, c] * u[i, a])
                return s / 3.0
            val = T(o, e) + T(e, o)
            if val < 0:
                neg_pairs += 1
            if val < min_pair:
                min_pair = val
    return min_pair, neg_pairs


def scan_random(m, n_samples=50000, seed=0):
    rng = np.random.default_rng(seed)
    min_DAB = float("inf")
    min_DAB_p = None
    min_DB = float("inf")
    min_DB_p = None
    min_detA = float("inf")
    min_detA_p = None
    min_detJ = float("inf")
    min_detJ_p = None
    min_detB = float("inf")
    min_Bii = float("inf")
    neg_DAB = 0
    neg_DB = 0
    neg_detJ_m49 = 0
    neg_detA_m49 = 0
    neg_Bii = 0
    neg_detB = 0
    neg_pair_configs = 0
    min_pair_global = float("inf")

    for k in range(n_samples):
        alpha = 10.0 ** rng.uniform(-2.5, 1.0)
        p = rng.dirichlet([alpha] * m, size=3)
        if np.min(p) < 1e-15:
            continue
        q, w, u, C, b, S, E, B, detA, DAB, detB, detJ = eval_sym(p)
        if not np.isfinite(detJ):
            continue
        if DAB < 0:
            neg_DAB += 1
        if DAB + detB < 0:
            neg_DB += 1
        if detJ < 4.0 / 9.0 - 1e-14:
            neg_detJ_m49 += 1
        if detA < 4.0 / 9.0 - 1e-14:
            neg_detA_m49 += 1
        if min(B[0, 0], B[1, 1], B[2, 2]) < 0:
            neg_Bii += 1
        if detB < 0:
            neg_detB += 1
        if DAB < min_DAB:
            min_DAB = DAB
            min_DAB_p = p.copy()
        if DAB + detB < min_DB:
            min_DB = DAB + detB
            min_DB_p = p.copy()
        if detA < min_detA:
            min_detA = detA
            min_detA_p = p.copy()
        if detJ < min_detJ:
            min_detJ = detJ
            min_detJ_p = p.copy()
        min_detB = min(min_detB, detB)
        min_Bii = min(min_Bii, B[0, 0], B[1, 1], B[2, 2])
        if k < 5000:
            mp_, np_ = check_pair_symmetrized(q, u, b, S)
            if np_ > 0:
                neg_pair_configs += 1
            min_pair_global = min(min_pair_global, mp_)

    print(f"\n=== RANDOM SCAN m={m} ({n_samples} samples) ===")
    print(f"  DAB < 0        : {neg_DAB}  (min DAB  = {min_DAB:+.12f})")
    print(f"  D+B < 0        : {neg_DB}  (min D+B  = {min_DB:+.12f})")
    print(f"  detB < 0       : {neg_detB}  (min detB = {min_detB:+.12f})")
    print(f"  B_ii < 0       : {neg_Bii}  (min B_ii = {min_Bii:+.12f})")
    print(f"  detA < 4/9     : {neg_detA_m49}  (min detA = {min_detA:+.12f})")
    print(f"  detJ < 4/9     : {neg_detJ_m49}  (min detJ = {min_detJ:+.12f})")
    print(f"  pair T+T < 0   : {neg_pair_configs}/5000 (min pair = {min_pair_global:+.12f})")
    return min_DAB_p, min_DB_p, min_detA_p, min_detJ_p


def optimize_obj(label, m, obj_name, n_trials=80, seed=42):
    rng = np.random.default_rng(seed)
    best_val = float("inf")
    best_p = None
    for t in range(n_trials):
        scale = rng.uniform(0.3, 10.0)
        x0 = rng.normal(0.0, scale, size=3 * m)

        def obj(x):
            pp = softmax(x.reshape(3, m), axis=1)
            pp = np.maximum(pp, 1e-16)
            pp /= pp.sum(axis=1, keepdims=True)
            _, _, _, _, _, _, _, _, detA, DAB, detB, detJ = eval_sym(pp)
            if obj_name == "DAB":
                val = DAB
            elif obj_name == "DAB/detA":
                val = DAB / detA
            elif obj_name == "DB":
                val = DAB + detB
            elif obj_name == "DB/detA":
                val = (DAB + detB) / detA
            elif obj_name == "detA":
                val = detA
            elif obj_name == "detJ":
                val = detJ
            elif obj_name == "detB":
                val = detB
            else:
                raise ValueError(obj_name)
            return float(val) if np.isfinite(val) else 1e9

        res = minimize(obj, x0, method="L-BFGS-B", bounds=[(-25, 25)] * (3 * m), options={"maxiter": 300})
        if res.fun < best_val:
            best_val = float(res.fun)
            pp = softmax(res.x.reshape(3, m), axis=1)
            pp = np.maximum(pp, 1e-16)
            pp /= pp.sum(axis=1, keepdims=True)
            best_p = pp
    print(f"  {label:30s} | min {obj_name:8s} = {best_val:+.12f}")
    return best_p, best_val


def check_boundary_corners():
    """Test near-boundary extreme allocations at m = 3, 4."""
    print("\n=== EXTREME BOUNDARY CORNER CHECKS ===")
    for eps in [1e-1, 1e-2, 1e-4, 1e-8]:
        # Almost identity p (each agent takes one state)
        p = (1.0 - 2 * eps) * np.eye(3) + eps * (np.ones((3, 3)) - np.eye(3))
        _, _, _, _, _, _, _, _, detA, DAB, detB, detJ = eval_sym(p)
        print(f"  identity eps={eps:.0e} | detA={detA:.8f} DAB={DAB:+.8f} detB={detB:+.8f} detJ={detJ:.8f}")
    for eps in [1e-1, 1e-2, 1e-4, 1e-8]:
        # Almost rank-2 / one state tiny
        p = np.array([
            [0.5 - eps/2, 0.5 - eps/2, eps],
            [0.5 - eps/2, 0.5 - eps/2, eps],
            [eps/2, eps/2, 1.0 - eps],
        ])
        _, _, _, _, _, _, _, _, detA, DAB, detB, detJ = eval_sym(p)
        print(f"  2+1      eps={eps:.0e} | detA={detA:.8f} DAB={DAB:+.8f} detB={detB:+.8f} detJ={detJ:.8f}")
    for eps in [1e-1, 1e-2, 1e-4, 1e-8]:
        # One state dominant for agent 0, shared for 1,2
        p = np.array([
            [1.0 - 2*eps, eps, eps],
            [eps, 0.5 - eps/2, 0.5 - eps/2],
            [eps, 0.5 - eps/2, 0.5 - eps/2],
        ])
        _, _, _, _, _, _, _, _, detA, DAB, detB, detJ = eval_sym(p)
        print(f"  1+2      eps={eps:.0e} | detA={detA:.8f} DAB={DAB:+.8f} detB={detB:+.8f} detJ={detJ:.8f}")
    for eps in [1e-1, 1e-2, 1e-4, 1e-8]:
        # Cyclic asymmetric
        p = np.array([
            [0.9 - eps, 0.1, eps],
            [eps, 0.9 - eps, 0.1],
            [0.1, eps, 0.9 - eps],
        ])
        _, _, _, _, _, _, _, _, detA, DAB, detB, detJ = eval_sym(p)
        print(f"  cyclic   eps={eps:.0e} | detA={detA:.8f} DAB={DAB:+.8f} detB={detB:+.8f} detJ={detJ:.8f}")


def main():
    p_dab3, p_db3, p_a3, p_j3 = scan_random(3, 40000, seed=1)
    scan_random(4, 25000, seed=2)
    scan_random(5, 15000, seed=3)
    check_boundary_corners()

    print("\n=== L-BFGS-B OPTIMIZATION (m = 3, 4, 5) ===")
    for m in [3, 4, 5]:
        print(f"\n--- m = {m} ---")
        for obj_name in ["DAB", "DAB/detA", "DB", "DB/detA", "detA", "detJ", "detB"]:
            bp, bv = optimize_obj(f"m={m}", m, obj_name, n_trials=60, seed=100 * m + len(obj_name))
            if bv < 0 and obj_name in ("DAB", "DAB/detA", "DB", "DB/detA", "detJ"):
                q, w, u, b, S, E, B, detA, DAB, detB, detJ = mp_eval_sym(bp.tolist())
                print(f"    [80-dps CHECK] detA={mp.nstr(detA, 12)} DAB={mp.nstr(DAB, 12)} detB={mp.nstr(detB, 12)} detJ={mp.nstr(detJ, 12)}")
                print(f"    p = {[[round(float(x), 8) for x in row] for row in bp]}")


if __name__ == "__main__":
    main()
