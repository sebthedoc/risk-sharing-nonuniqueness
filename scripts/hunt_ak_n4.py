#!/usr/bin/env python3
"""
Multi-core critical delta threshold hunter for Anthropelos & Kardaras (2017)
uniqueness of Nash risk-sharing equilibrium.

Tasks:
1. Check equal risk tolerances delta = (1/n, ..., 1/n) for:
   - n = 4, m in {3, 4, 5}
   - n = 5, m in {3, 4}
   - n = 6, m in {3, 4}
2. Hunt for the smallest delta_max = max_i delta_i that still yields det(J_r) < 0
   for n = 4, m = 3 (both continuation from the known witness and global capped hunts).
3. Verify every candidate hit (det(J_r) < 0) in 60-digit mpmath arithmetic,
   including exact feasibility, market clearing, zero mean, and eigenvalue spectrum.
"""

import json
import math
import time
from concurrent.futures import ProcessPoolExecutor, as_completed

import mpmath as mp
import numpy as np
from scipy.optimize import minimize

mp.mp.dps = 60

# Known exact witness for n=4, m=3 (delta_max = 0.97)
WITNESS_DELTA = np.array([0.01, 0.01, 0.97, 0.01], dtype=np.float64)
WITNESS_P = np.array(
    [
        [4.0 / 5.0, 1.0 / 10.0, 1.0 / 10.0],
        [1.0 / 10.0, 1.0 / 500.0, 449.0 / 500.0],
        [249.0 / 250.0, 1.0 / 500.0, 1.0 / 500.0],
        [1.0 / 10.0, 449.0 / 500.0, 1.0 / 500.0],
    ],
    dtype=np.float64,
)


def softmax(x, axis=-1):
    xm = x - np.max(x, axis=axis, keepdims=True)
    e = np.exp(np.clip(xm, -50.0, 50.0))
    return e / e.sum(axis=axis, keepdims=True)


def params_to_eq(delta, p):
    n, m = p.shape
    delta_neg = 1.0 - delta
    W = delta_neg[:, None] * p
    q = W.sum(axis=0) / (n - 1.0)
    C = W / q[None, :] - delta_neg[:, None]
    return C, q, W


def jacobian_at_eq(delta, C, q):
    n, _ = C.shape
    delta_sum = delta.sum()
    delta_neg = delta_sum - delta
    b = (C + delta_neg[:, None]) / (C + delta_sum)
    S = (delta[:, None] * b).sum(axis=0)
    A = C - delta[:, None] * b
    U = b / S[None, :]
    J = (A * q[None, :]) @ U.T
    J[np.arange(n), np.arange(n)] += b @ q
    Jr = J[: n - 1, : n - 1] - J[: n - 1, n - 1 : n]
    det_r = float(np.linalg.det(Jr))
    return J, Jr, det_r


def mp_verify(delta_list, p_list):
    """60-digit mpmath verification of equilibrium conditions and det(J_r)."""
    n = len(delta_list)
    m = len(p_list[0])
    d = [mp.mpf(str(x)) for x in delta_list]
    dsum = sum(d)
    d = [x / dsum for x in d]
    dsum = mp.mpf(1)
    dneg = [dsum - x for x in d]

    p = []
    for i in range(n):
        row = [mp.mpf(str(x)) for x in p_list[i]]
        rsum = sum(row)
        p.append([x / rsum for x in row])

    W = [[dneg[i] * p[i][w] for w in range(m)] for i in range(n)]
    q = [sum(W[i][w] for i in range(n)) / (n - 1) for w in range(m)]
    C = [[W[i][w] / q[w] - dneg[i] for w in range(m)] for i in range(n)]

    min_feas = min(C[i][w] + dneg[i] for i in range(n) for w in range(m))
    max_mc = max(abs(sum(C[i][w] for i in range(n))) for w in range(m))
    max_zm = max(abs(sum(q[w] * C[i][w] for w in range(m))) for i in range(n))

    b = [[(C[i][w] + dneg[i]) / (C[i][w] + dsum) for w in range(m)] for i in range(n)]
    S = [sum(d[i] * b[i][w] for i in range(n)) for w in range(m)]

    J = mp.matrix(n, n)
    for i in range(n):
        for j in range(n):
            val = sum(q[w] * (C[i][w] - d[i] * b[i][w]) * b[j][w] / S[w] for w in range(m))
            if i == j:
                val += sum(q[w] * b[i][w] for w in range(m))
            J[i, j] = val

    max_col = max(abs(sum(J[i, j] for i in range(n))) for j in range(n))

    Jr = mp.matrix(n - 1, n - 1)
    for i in range(n - 1):
        for j in range(n - 1):
            Jr[i, j] = J[i, j] - J[i, n - 1]

    det_r = mp.det(Jr)
    try:
        eigs = [complex(ev) for ev in mp.eig(Jr)[0]]
        eigs_str = [f"{ev.real:.6g}{ev.imag:+.6g}j" if abs(ev.imag) > 1e-12 else f"{ev.real:.6g}" for ev in eigs]
    except Exception:
        eigs_str = []

    return {
        "n": n,
        "m": m,
        "delta_max": float(max(d)),
        "delta_min": float(min(d)),
        "det_r_str": mp.nstr(det_r, 20),
        "det_r": float(det_r),
        "det_r_neg": bool(det_r < 0),
        "min_feas": float(min_feas),
        "max_mc": float(max_mc),
        "max_zm": float(max_zm),
        "max_col": float(max_col),
        "eigs": eigs_str,
        "delta": [float(x) for x in d],
        "p": [[float(x) for x in row] for row in p],
        "q": [float(x) for x in q],
    }


def eval_p_obj(x, delta, n, m, mode="det"):
    p = softmax(x.reshape(n, m), axis=1)
    p = np.clip(p, 1e-15, 1.0)
    p /= p.sum(axis=1, keepdims=True)
    C, q, _ = params_to_eq(delta, p)
    _, Jr, det_r = jacobian_at_eq(delta, C, q)
    if not np.isfinite(det_r):
        return 1e9
    if mode == "det":
        return det_r
    elif mode == "ratio":
        b_bar = ((C + (1.0 - delta)[:, None]) / (C + 1.0)) @ q
        sc = float(np.prod(b_bar[: n - 1])) + 1e-30
        if det_r <= 0:
            return det_r * 1e3 - 1.0
        return det_r / sc
    elif mode == "mineig":
        if det_r <= 0:
            return det_r * 1e3 - 10.0
        eigs = np.linalg.eigvals(Jr)
        return float(np.min(eigs.real))
    return det_r


def worker_equal_delta(args):
    n, m, seed, n_rand, n_opt = args
    rng = np.random.default_rng(seed)
    delta = np.full(n, 1.0 / n, dtype=np.float64)

    best_det = float("inf")
    best_mineig = float("inf")
    best_ratio = float("inf")
    best_rec = None
    best_eig_rec = None
    hits = []

    for k in range(n_rand):
        scale_p = rng.uniform(1.0, 28.0) if k % 2 == 0 else rng.uniform(0.2, 6.0)
        x = rng.normal(0.0, scale_p, size=(n, m))
        # Also inject structured sparse / cyclic patterns
        if k % 10 == 0:
            x = rng.normal(-scale_p, 1.5, size=(n, m))
            for i in range(n):
                x[i, i % m] = scale_p
        p = softmax(x, axis=1)
        p = np.clip(p, 1e-15, 1.0)
        p /= p.sum(axis=1, keepdims=True)
        C, q, _ = params_to_eq(delta, p)
        _, Jr, det_r = jacobian_at_eq(delta, C, q)
        if not np.isfinite(det_r):
            continue
        b_bar = ((C + (1.0 - delta)[:, None]) / (C + 1.0)) @ q
        sc = float(np.prod(b_bar[: n - 1])) + 1e-30
        ratio = det_r / sc
        mineig = float(np.min(np.linalg.eigvals(Jr).real))
        if det_r < best_det:
            best_det = det_r
            best_rec = {"n": n, "m": m, "det": det_r, "ratio": ratio, "mineig": mineig, "delta": delta.tolist(), "p": p.tolist()}
        if ratio < best_ratio:
            best_ratio = ratio
        if mineig < best_mineig:
            best_mineig = mineig
            best_eig_rec = {"n": n, "m": m, "det": det_r, "ratio": ratio, "mineig": mineig, "delta": delta.tolist(), "p": p.tolist()}
        if det_r < 0.0:
            hits.append({"n": n, "m": m, "det": det_r, "delta": delta.tolist(), "p": p.tolist()})
            if len(hits) >= 2:
                break

    if not hits:
        bounds = [(-22.0, 22.0)] * (n * m)
        for k in range(n_opt):
            mode = ("det", "ratio", "mineig")[k % 3]
            scale_p = rng.uniform(2.0, 18.0)
            x0 = rng.normal(0.0, scale_p, size=n * m)
            if k % 4 == 0:
                x0 = rng.normal(-scale_p, 2.0, size=n * m)
                for i in range(n):
                    x0[i * m + (i % m)] = scale_p
            try:
                res = minimize(eval_p_obj, x0, args=(delta, n, m, mode), method="L-BFGS-B", bounds=bounds, options={"maxiter": 150})
            except Exception:
                continue
            p = softmax(res.x.reshape(n, m), axis=1)
            p = np.clip(p, 1e-15, 1.0)
            p /= p.sum(axis=1, keepdims=True)
            C, q, _ = params_to_eq(delta, p)
            _, Jr, det_r = jacobian_at_eq(delta, C, q)
            if not np.isfinite(det_r):
                continue
            b_bar = ((C + (1.0 - delta)[:, None]) / (C + 1.0)) @ q
            sc = float(np.prod(b_bar[: n - 1])) + 1e-30
            ratio = det_r / sc
            mineig = float(np.min(np.linalg.eigvals(Jr).real))
            if det_r < best_det:
                best_det = det_r
                best_rec = {"n": n, "m": m, "det": det_r, "ratio": ratio, "mineig": mineig, "delta": delta.tolist(), "p": p.tolist()}
            if ratio < best_ratio:
                best_ratio = ratio
            if mineig < best_mineig:
                best_mineig = mineig
                best_eig_rec = {"n": n, "m": m, "det": det_r, "ratio": ratio, "mineig": mineig, "delta": delta.tolist(), "p": p.tolist()}
            if det_r < 0.0:
                hits.append({"n": n, "m": m, "det": det_r, "delta": delta.tolist(), "p": p.tolist()})
                if len(hits) >= 2:
                    break

    return {
        "n": n,
        "m": m,
        "best_det": best_det,
        "best_ratio": best_ratio,
        "best_mineig": best_mineig,
        "best_rec": best_rec,
        "best_eig_rec": best_eig_rec,
        "hits": hits,
    }


def worker_delta_cap(args):
    """Hunt for negative det(J_r) for n=4, m=3 with max(delta) <= d_cap."""
    d_cap, seed, n_rand, n_opt, family = args
    rng = np.random.default_rng(seed)
    n, m = 4, 3

    def unpack_capped_delta(xd):
        if family == "sym":
            # delta = (eps, eps, d_val, eps) with d_val <= d_cap, 3*eps + d_val = 1
            # Map xd[0] -> d_val in [1/4, d_cap]
            s = 1.0 / (1.0 + np.exp(-np.clip(xd[0], -30.0, 30.0)))
            d_val = 0.25 + (d_cap - 0.25) * s
            eps = (1.0 - d_val) / 3.0
            return np.array([eps, eps, d_val, eps], dtype=np.float64)
        else:
            # General simplex with soft+hard cap: take weights proportional to softmax,
            # clip excess above d_cap iteratively (exact projection onto {d in Delta, d_i <= d_cap})
            d = softmax(xd)
            d = np.clip(d, 1e-10, 1.0)
            d /= d.sum()
            if np.max(d) <= d_cap:
                return d
            # Water-filling redistribution
            for _ in range(10):
                over = d > d_cap
                if not np.any(over):
                    break
                excess = float(np.sum(d[over] - d_cap))
                d[over] = d_cap
                under = ~over
                w_under = d[under].sum()
                if w_under <= 0:
                    d[:] = 0.25
                    break
                d[under] += excess * (d[under] / w_under)
            d /= d.sum()
            return d

    def obj(x):
        if family == "sym":
            xd = x[:1]
            xp = x[1:]
        else:
            xd = x[:n]
            xp = x[n:]
        delta = unpack_capped_delta(xd)
        if np.max(delta) > d_cap + 1e-9:
            return 1e6 + 1e6 * (np.max(delta) - d_cap)
        p = softmax(xp.reshape(n, m), axis=1)
        p = np.clip(p, 1e-15, 1.0)
        p /= p.sum(axis=1, keepdims=True)
        C, q, _ = params_to_eq(delta, p)
        _, _, det_r = jacobian_at_eq(delta, C, q)
        if not np.isfinite(det_r):
            return 1e9
        return det_r

    best_det = float("inf")
    best_rec = None

    # First check direct witness scaling for d_cap
    if family == "sym":
        d0 = np.array([(1.0 - d_cap) / 3.0, (1.0 - d_cap) / 3.0, d_cap, (1.0 - d_cap) / 3.0])
    else:
        d0 = np.array([(1.0 - d_cap) / 3.0, (1.0 - d_cap) / 3.0, d_cap, (1.0 - d_cap) / 3.0])
    C0, q0, _ = params_to_eq(d0, WITNESS_P)
    _, _, det0 = jacobian_at_eq(d0, C0, q0)
    best_det = det0
    best_rec = {"d_cap": d_cap, "family": family, "det": det0, "delta": d0.tolist(), "p": WITNESS_P.tolist()}

    # Random sampling
    for k in range(n_rand):
        scale_p = rng.uniform(2.0, 24.0)
        xp = rng.normal(0.0, scale_p, size=(n, m))
        if family == "sym":
            d_val = d_cap if k % 2 == 0 else rng.uniform(0.25, d_cap)
            delta = np.array([(1.0 - d_val) / 3.0, (1.0 - d_val) / 3.0, d_val, (1.0 - d_val) / 3.0])
        else:
            delta = unpack_capped_delta(rng.normal(0.0, rng.uniform(0.5, 6.0), size=n))
        p = softmax(xp, axis=1)
        p = np.clip(p, 1e-15, 1.0)
        p /= p.sum(axis=1, keepdims=True)
        C, q, _ = params_to_eq(delta, p)
        _, _, det_r = jacobian_at_eq(delta, C, q)
        if np.isfinite(det_r) and det_r < best_det:
            best_det = det_r
            best_rec = {"d_cap": d_cap, "family": family, "det": det_r, "delta": delta.tolist(), "p": p.tolist()}

    # Multi-start optimization including from WITNESS_P
    d_len = 1 if family == "sym" else n
    bounds = [(-25.0, 25.0)] * (d_len + n * m)
    starts = []
    # Witness start
    xp_w = np.log(np.clip(WITNESS_P, 1e-15, 1.0)).ravel()
    if family == "sym":
        starts.append(np.concatenate([[20.0], xp_w]))
    else:
        xd_w = np.log(np.clip(d0, 1e-10, 1.0))
        starts.append(np.concatenate([xd_w, xp_w]))
    # Perturbed witness starts
    for _ in range(min(6, n_opt)):
        noise = rng.normal(0.0, rng.uniform(0.5, 4.0), size=n * m)
        if family == "sym":
            starts.append(np.concatenate([[rng.uniform(5.0, 20.0)], xp_w + noise]))
        else:
            starts.append(np.concatenate([xd_w + rng.normal(0.0, 1.0, size=n), xp_w + noise]))
    # Fresh random starts
    for _ in range(max(0, n_opt - len(starts))):
        scale_p = rng.uniform(2.0, 18.0)
        if family == "sym":
            starts.append(np.concatenate([[rng.uniform(0.0, 20.0)], rng.normal(0.0, scale_p, size=n * m)]))
        else:
            starts.append(np.concatenate([rng.normal(0.0, 4.0, size=n), rng.normal(0.0, scale_p, size=n * m)]))

    for x0 in starts:
        try:
            res = minimize(obj, x0, method="L-BFGS-B", bounds=bounds, options={"maxiter": 200})
        except Exception:
            continue
        xd = res.x[:d_len]
        xp = res.x[d_len:]
        delta = unpack_capped_delta(xd)
        p = softmax(xp.reshape(n, m), axis=1)
        p = np.clip(p, 1e-15, 1.0)
        p /= p.sum(axis=1, keepdims=True)
        C, q, _ = params_to_eq(delta, p)
        _, _, det_r = jacobian_at_eq(delta, C, q)
        if np.isfinite(det_r) and np.max(delta) <= d_cap + 1e-7 and det_r < best_det:
            best_det = det_r
            best_rec = {"d_cap": d_cap, "family": family, "det": det_r, "delta": delta.tolist(), "p": p.tolist()}

    return best_rec


def main():
    t0 = time.time()
    n_workers = 8

    # ============================================================
    # PART 1: Equal risk tolerances delta = (1/n, ..., 1/n)
    # ============================================================
    print("=== PART 1: Equal risk tolerances delta = (1/n, ..., 1/n) ===")
    eq_configs = []
    seed = 2000
    for (n, m, n_rand, n_opt) in [
        (4, 3, 25000, 40),
        (4, 4, 20000, 30),
        (4, 5, 15000, 24),
        (5, 3, 20000, 30),
        (5, 4, 15000, 24),
        (6, 3, 15000, 24),
        (6, 4, 12000, 20),
    ]:
        # Split across 2 seeds per config for extra thoroughness
        for _ in range(2):
            eq_configs.append((n, m, seed, n_rand // 2, n_opt // 2))
            seed += 1

    eq_summary = {}
    eq_verified_hits = []
    with ProcessPoolExecutor(max_workers=n_workers) as ex:
        futs = [ex.submit(worker_equal_delta, cfg) for cfg in eq_configs]
        for fut in as_completed(futs):
            r = fut.result()
            key = f"n{r['n']}_m{r['m']}"
            if key not in eq_summary or r["best_det"] < eq_summary[key]["best_det"]:
                eq_summary[key] = r
            else:
                eq_summary[key]["best_mineig"] = min(eq_summary[key]["best_mineig"], r["best_mineig"])
                eq_summary[key]["best_ratio"] = min(eq_summary[key]["best_ratio"], r["best_ratio"])
                eq_summary[key]["hits"].extend(r["hits"])

    for key in sorted(eq_summary):
        r = eq_summary[key]
        status = "NEGATIVE HIT!" if r["hits"] else "positive"
        print(
            f"  {key} | min_det={r['best_det']:+.6e} | min_ratio={r['best_ratio']:+.6f} | "
            f"min_re(eig)={r['best_mineig']:+.6e} | {status}"
        )
        for h in r["hits"]:
            v = mp_verify(h["delta"], h["p"])
            eq_verified_hits.append(v)
            print(f"    [60-digit mpmath] det_r={v['det_r_str']} neg={v['det_r_neg']} min_feas={v['min_feas']:.3e}")

    # ============================================================
    # PART 2: Critical delta_max sweep for n=4, m=3
    # ============================================================
    print("\n=== PART 2: Critical delta_max sweep for n=4, m=3 ===")
    d_caps = [0.97, 0.90, 0.80, 0.70, 0.60, 0.50, 0.45, 0.40, 0.35, 0.32, 0.30, 0.28, 0.26, 0.25]
    cap_configs = []
    seed = 5000
    for d_cap in d_caps:
        for family in ("sym", "gen"):
            cap_configs.append((d_cap, seed, 6000, 20, family))
            seed += 1

    cap_results = []
    with ProcessPoolExecutor(max_workers=n_workers) as ex:
        futs = [ex.submit(worker_delta_cap, cfg) for cfg in cap_configs]
        for fut in as_completed(futs):
            cap_results.append(fut.result())

    cap_results.sort(key=lambda r: (-r["d_cap"], r["family"]))
    neg_caps = []
    verified_cap_hits = []
    for r in cap_results:
        tag = "NEG" if r["det"] < 0 else "pos"
        print(
            f"  d_cap={r['d_cap']:.2f} ({r['family']:3s}) | best_det={r['det']:+.6e} | "
            f"delta={[round(x, 4) for x in r['delta']]} [{tag}]"
        )
        if r["det"] < 0:
            v = mp_verify(r["delta"], r["p"])
            if v["det_r_neg"]:
                neg_caps.append(v["delta_max"])
                verified_cap_hits.append(v)

    # ============================================================
    # PART 3: Fine continuation / bisection near smallest negative d_cap
    # ============================================================
    best_neg_d = min(neg_caps) if neg_caps else 0.97
    print(f"\n=== PART 3: Fine continuation around d_max = {best_neg_d:.4f} ===")
    fine_start_rec = min(
        [r for r in cap_results if r["det"] < 0],
        key=lambda r: r["d_cap"],
    )
    # Step down by 0.005 from best_neg_d using warm-start L-BFGS-B
    fine_hits = []
    cur_p = np.array(fine_start_rec["p"], dtype=np.float64)
    cur_d = np.array(fine_start_rec["delta"], dtype=np.float64)

    def optimize_at_fixed_dcap(d_cap, p_init):
        n, m = 4, 3
        xp0 = np.log(np.clip(p_init, 1e-15, 1.0)).ravel()
        d0 = np.array([(1.0 - d_cap) / 3.0, (1.0 - d_cap) / 3.0, d_cap, (1.0 - d_cap) / 3.0])

        def obj_p(xp):
            p = softmax(xp.reshape(n, m), axis=1)
            p = np.clip(p, 1e-15, 1.0)
            p /= p.sum(axis=1, keepdims=True)
            C, q, _ = params_to_eq(d0, p)
            _, _, det_r = jacobian_at_eq(d0, C, q)
            return det_r if np.isfinite(det_r) else 1e9

        bounds = [(-30.0, 30.0)] * (n * m)
        res = minimize(obj_p, xp0, method="L-BFGS-B", bounds=bounds, options={"maxiter": 400})
        p_best = softmax(res.x.reshape(n, m), axis=1)
        p_best = np.clip(p_best, 1e-15, 1.0)
        p_best /= p_best.sum(axis=1, keepdims=True)
        C, q, _ = params_to_eq(d0, p_best)
        _, _, det_r = jacobian_at_eq(d0, C, q)
        return d0, p_best, det_r

    # Try descending grid first from floor to 0.25
    d_try = round(best_neg_d, 3)
    last_good = None
    while d_try >= 0.25:
        d_out, p_out, det_out = optimize_at_fixed_dcap(d_try, cur_p)
        if det_out < 0:
            v = mp_verify(d_out.tolist(), p_out.tolist())
            if v["det_r_neg"]:
                print(f"  [FINE HIT] d_max={d_try:.4f} det_r={v['det_r_str']} min_feas={v['min_feas']:.3e}")
                fine_hits.append(v)
                last_good = v
                cur_p = p_out
                d_try = round(d_try - 0.01, 4)
                continue
        print(f"  [FINE STOP] d_max={d_try:.4f} det_r={det_out:+.6e}")
        break

    # Refine threshold by bisection in [d_try, last_good['delta_max']]
    lo = max(0.25, d_try)
    hi = last_good["delta_max"] if last_good else best_neg_d
    if last_good:
        cur_p = np.array(last_good["p"], dtype=np.float64)
        for _ in range(10):
            mid = 0.5 * (lo + hi)
            d_out, p_out, det_out = optimize_at_fixed_dcap(mid, cur_p)
            if det_out < 0:
                v = mp_verify(d_out.tolist(), p_out.tolist())
                if v["det_r_neg"]:
                    hi = mid
                    cur_p = p_out
                    last_good = v
                    fine_hits.append(v)
                    print(f"  [BISECT HIT] d_max={mid:.6f} det_r={v['det_r_str']}")
                    continue
            lo = mid
            print(f"  [BISECT pos] d_max={mid:.6f} det_r={det_out:+.6e}")

    # ============================================================
    # PART 4: Scale-separated two-small-agent family delta=(e,e,D,1-D-2e)
    #         Exact 80-digit mpmath bisection of critical D* and D=3/4 witness
    # ============================================================
    print("\n=== PART 4: Scale-separated family delta=(e,e,D,1-D-2e) (80-digit mpmath) ===")
    mp.mp.dps = 80

    def limit_det(D_val, t_val, e_val=mp.mpf("1e-30"), r_val=mp.mpf("1e-8"), g_val=mp.mpf("1e-40")):
        d = [e_val, e_val, D_val, 1 - D_val - 2 * e_val]
        dn = [1 - x for x in d]
        p = [
            [1 - r_val - g_val, r_val, g_val],
            [r_val, 1 - 2 * r_val, r_val],
            [1 - 2 * g_val, g_val, g_val],
            [g_val, t_val, 1 - t_val - g_val],
        ]
        W = [[dn[i] * p[i][w] for w in range(3)] for i in range(4)]
        q = [sum(W[i][w] for i in range(4)) / 3 for w in range(3)]
        C = [[W[i][w] / q[w] - dn[i] for w in range(3)] for i in range(4)]
        b = [[(C[i][w] + dn[i]) / (C[i][w] + 1) for w in range(3)] for i in range(4)]
        S = [sum(d[i] * b[i][w] for i in range(4)) for w in range(3)]
        J = mp.matrix(4, 4)
        for i in range(4):
            for j in range(4):
                v = sum(q[w] * (C[i][w] - d[i] * b[i][w]) * b[j][w] / S[w] for w in range(3))
                if i == j:
                    v += sum(q[w] * b[i][w] for w in range(3))
                J[i, j] = v
        Jr = mp.matrix([[J[i, j] - J[i, 3] for j in range(3)] for i in range(3)])
        return mp.det(Jr), min(C[i][w] + dn[i] for i in range(4) for w in range(3))

    def min_over_t(D_val):
        a, b = mp.mpf("0.1"), mp.mpf("0.4")
        phi = (mp.sqrt(5) - 1) / 2
        c = b - phi * (b - a)
        d = a + phi * (b - a)
        fc = limit_det(D_val, c)[0]
        fd = limit_det(D_val, d)[0]
        for _ in range(40):
            if fc < fd:
                b, d, fd = d, c, fc
                c = b - phi * (b - a)
                fc = limit_det(D_val, c)[0]
            else:
                a, c, fc = c, d, fd
                d = a + phi * (b - a)
                fd = limit_det(D_val, d)[0]
        return 0.5 * (a + b), 0.5 * (fc + fd)

    lo_d, hi_d = mp.mpf("0.70"), mp.mpf("0.75")
    for _ in range(35):
        mid_d = 0.5 * (lo_d + hi_d)
        _, fm = min_over_t(mid_d)
        if fm < 0:
            hi_d = mid_d
        else:
            lo_d = mid_d
    t_star, f_star = min_over_t(hi_d)
    print(f"  Exact asymptotic threshold D* = {mp.nstr(hi_d, 16)}, t* = {mp.nstr(t_star, 12)}, det = {mp.nstr(f_star, 8)}")

    # Clean rational witness at D = 3/4 = 0.75
    d75_det, d75_feas = limit_det(
        mp.mpf("0.75"), mp.mpf("0.2"), mp.mpf("1e-5"), mp.mpf("1e-3"), mp.mpf("1e-8")
    )
    print(f"  Clean rational witness D=3/4, e=1e-5, r=1e-3, g=1e-8, t=1/5 | det_r = {mp.nstr(d75_det, 16)} | min_feas = {float(d75_feas):.3e}")

    mp.mp.dps = 60
    elapsed = time.time() - t0
    print(f"\nCompleted in {elapsed:.1f}s")
    if last_good:
        print(f"SMALLEST VERIFIED symmetric delta_max (n=4, m=3): {last_good['delta_max']:.6f}")
        print(f"  det_r (60-digit mpmath) = {last_good['det_r_str']}")
        print(f"  eigs = {last_good['eigs']}")
        print(f"  min_feas = {last_good['min_feas']:.3e}")

    out = {
        "elapsed_s": elapsed,
        "equal_delta_summary": {
            k: {
                "n": v["n"],
                "m": v["m"],
                "best_det": v["best_det"],
                "best_ratio": v["best_ratio"],
                "best_mineig": v["best_mineig"],
                "hits_count": len(v["hits"]),
            }
            for k, v in eq_summary.items()
        },
        "equal_delta_verified_hits": eq_verified_hits,
        "delta_cap_sweep": [
            {
                "d_cap": r["d_cap"],
                "family": r["family"],
                "det": r["det"],
                "delta": r["delta"],
            }
            for r in cap_results
        ],
        "verified_cap_hits": verified_cap_hits,
        "fine_best_hit": last_good,
        "bisect_bracket": [lo, hi],
        "two_small_asymptotic_threshold": {
            "D_star": mp.nstr(hi_d, 16),
            "t_star": mp.nstr(t_star, 12),
            "det_at_D_star": mp.nstr(f_star, 8),
        },
        "clean_rational_D34_witness": {
            "D": "3/4",
            "e": "1/100000",
            "r": "1/1000",
            "g": "1/100000000",
            "t": "1/5",
            "det_r": mp.nstr(d75_det, 16),
            "min_feas": float(d75_feas),
        },
    }
    with open("hunt_ak_n4_results.json", "w") as f:
        json.dump(out, f, indent=2)
    print("Saved hunt_ak_n4_results.json")


if __name__ == "__main__":
    main()
