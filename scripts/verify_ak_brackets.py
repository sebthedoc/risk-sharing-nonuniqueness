#!/usr/bin/env python3
"""
Exact rational bracket computation and verification for the Z2-symmetric
4-agent, 3-state counterexample to uniqueness in Anthropelos & Kardaras (2017)
(Finance and Stochastics 21(3):815-865, arXiv:1412.4208v3, Prop. 3.5-3.6).

Reduces the full equilibrium system F(z) = 0 under Z2-symmetry to a single
1D continuous scalar function g(r) = 0 of r = q_1 / q_0 > 0, and computes
exact rational brackets [a2, b2] and [a3, b3] (disjoint from r1 = 16501/16998)
on which g changes sign, plus rational enclosures for u0, u2, v at each
endpoint suitable for direct Lean 4 certification.
"""

from fractions import Fraction
import mpmath as mp

mp.mp.dps = 60

# Exact rational game data (matching AKUniq.lean)
DELTA_Q = [Fraction(1, 100), Fraction(1, 100), Fraction(97, 100), Fraction(1, 100)]
DELTA_NEG_Q = [1 - d for d in DELTA_Q]
Q1_Q = [Fraction(8499, 25000), Fraction(16501, 50000), Fraction(16501, 50000)]
C1_Q = [
    [Fraction(379533, 283300), Fraction(-1138599, 1650100), Fraction(-1138599, 1650100)],
    [Fraction(-197967, 283300), Fraction(-1623699, 1650100), Fraction(2811501, 1650100)],
    [Fraction(16401, 283300), Fraction(-49203, 1650100), Fraction(-49203, 1650100)],
    [Fraction(-197967, 283300), Fraction(2811501, 1650100), Fraction(-1623699, 1650100)],
]

def q_to_mp(x: Fraction) -> mp.mpf:
    return mp.mpf(x.numerator) / mp.mpf(x.denominator)

delta = [q_to_mp(x) for x in DELTA_Q]
delta_neg = [q_to_mp(x) for x in DELTA_NEG_Q]
q1 = [q_to_mp(x) for x in Q1_Q]
C1 = [[q_to_mp(x) for x in row] for row in C1_Q]

# Exact game parameters (C*, Q*) having z^(1) = 0 as equilibrium
y1 = [[mp.log(1 + C1[i][w] / delta_neg[i]) for w in range(3)] for i in range(4)]
ybar1 = [sum(delta[i] * y1[i][w] for i in range(4)) for w in range(3)]
C_star = [[C1[i][w] + delta[i] * (y1[i][w] - ybar1[w]) for w in range(3)] for i in range(4)]
log_Qratio = mp.log(q1[1] / q1[0]) + (ybar1[1] - ybar1[0])


def solve_u(i, r, d):
    rhs = C_star[i][0] - C_star[i][1] - delta[i] * d
    di = delta[i]
    dni = delta_neg[i]
    a, b = -dni, dni / (2 * r)
    u = (a + b) / 2
    for _ in range(150):
        f = -2 * r * u + di * mp.log(1 - 2 * r * u / dni) - u - di * mp.log(1 + u / dni) - rhs
        if abs(f) < mp.mpf("1e-50"):
            return u
        if f > 0:
            a = u
        else:
            b = u
        fp = -(2 * r + 1) - 2 * r * di / (dni - 2 * r * u) - di / (dni + u)
        un = u - f / fp
        if not (a < un < b):
            un = (a + b) / 2
        u = un
    raise RuntimeError(f"solve_u did not converge for i={i}, r={r}")


def solve_v(S1):
    rhs = C_star[1][1] - C_star[1][2]
    d1 = delta[1]
    dn1 = delta_neg[1]
    # Work in log-slack variable s = log((v + dn1) / dn1) to avoid cancellation near v = -dn1
    # h(s) = dn1*e^s - dn1 + d1*s - (S1 - (dn1*e^s - dn1)) - d1*log(1 + (S1 - (dn1*e^s - dn1))/dn1) - rhs
    # Strictly increasing in s on (-inf, log((S1 + 2*dn1)/dn1))
    s_max = mp.log((S1 + 2 * dn1) / dn1)
    # Find bracket
    a = mp.mpf(-100)
    b = s_max - mp.mpf("1e-30")
    def h(s):
        t = dn1 * mp.exp(s)
        v = t - dn1
        w = S1 - v
        return v + d1 * s - w - d1 * mp.log((w + dn1) / dn1) - rhs
    while h(a) >= 0:
        a -= 50
    while h(b) <= 0:
        b = (b + s_max) / 2
    s = (a + b) / 2
    for _ in range(150):
        hs = h(s)
        if abs(hs) < mp.mpf("1e-50"):
            return dn1 * mp.exp(s) - dn1
        if hs < 0:
            a = s
        else:
            b = s
        t = dn1 * mp.exp(s)
        w = S1 - (t - dn1)
        hp = 2 * t + d1 + d1 * t / (w + dn1)
        sn = s - hs / hp
        if not (a < sn < b):
            sn = (a + b) / 2
        s = sn
    return dn1 * mp.exp(s) - dn1


def eval_state(r):
    d = log_Qratio - mp.log(r)
    u0 = solve_u(0, r, d)
    u2 = solve_u(2, r, d)
    S1 = -(u0 + u2)
    c10 = -r * S1
    assert S1 > -2 * delta_neg[1] and c10 > -delta_neg[1], f"infeasible at r={r}"
    v = solve_v(S1)
    w = S1 - v
    d1 = delta[1]
    dn1 = delta_neg[1]
    g = (c10 + d1 * mp.log(1 + c10 / dn1) - C_star[1][0]) - (
        v + d1 * mp.log(1 + v / dn1) - C_star[1][1]
    ) + d1 * d
    # Check z0 at this point (if g = 0, Phi_{i,0} = Phi_{i,1} = Phi_{i,2})
    y0_act = (
        delta[0] * mp.log(1 - 2 * r * u0 / delta_neg[0])
        + 2 * delta[1] * mp.log(1 + c10 / dn1)
        + delta[2] * mp.log(1 - 2 * r * u2 / delta_neg[2])
    )
    y1_act = (
        delta[0] * mp.log(1 + u0 / delta_neg[0])
        + delta[1] * (mp.log(1 + v / dn1) + mp.log(1 + w / dn1))
        + delta[2] * mp.log(1 + u2 / delta_neg[2])
    )
    z0_s0 = -2 * r * u0 + delta[0] * (mp.log(1 - 2 * r * u0 / delta_neg[0]) - y0_act) - C_star[0][0]
    z0_s1 = u0 + delta[0] * (mp.log(1 + u0 / delta_neg[0]) - y1_act) - C_star[0][1]
    return {
        "r": r,
        "d": d,
        "u0": u0,
        "u2": u2,
        "S1": S1,
        "c10": c10,
        "v": v,
        "w": w,
        "g": g,
        "y_err": (y1_act - y0_act) - d,
        "z0_s0": z0_s0,
        "z0_s1": z0_s1,
        "min_slack": min(
            delta_neg[0] - 2 * r * u0,
            delta_neg[0] + u0,
            delta_neg[2] - 2 * r * u2,
            delta_neg[2] + u2,
            dn1 + c10,
            dn1 + v,
            dn1 + w,
        ),
    }


def rat_floor(x: mp.mpf, denom: int) -> Fraction:
    return Fraction(int(mp.floor(x * denom)), denom)


def rat_ceil(x: mp.mpf, denom: int) -> Fraction:
    return Fraction(int(mp.ceil(x * denom)), denom)


def f_agent(i, r_q, d, u_q):
    r = q_to_mp(r_q)
    u = q_to_mp(u_q)
    di = delta[i]
    dni = delta_neg[i]
    return (
        -2 * r * u
        + di * mp.log(1 - 2 * r * u / dni)
        - u
        - di * mp.log(1 + u / dni)
        - (C_star[i][0] - C_star[i][1] - di * d)
    )


def h_agent1(S1_q, v_q):
    S1 = q_to_mp(S1_q)
    v = q_to_mp(v_q)
    d1 = delta[1]
    dn1 = delta_neg[1]
    return (
        v
        + d1 * mp.log(1 + v / dn1)
        - (S1 - v)
        - d1 * mp.log(1 + (S1 - v) / dn1)
        - (C_star[1][1] - C_star[1][2])
    )


def verify_endpoint(name: str, r_q: Fraction, want_pos: bool, u_den=10**8, v_den=10**8):
    r = q_to_mp(r_q)
    st = eval_state(r)
    sign_ok = (st["g"] > 0) if want_pos else (st["g"] < 0)
    assert sign_ok, f"{name}: wrong sign g={st['g']}"

    # Compute rational brackets around u0, u2
    # Try progressively finer denominators until monotone enclosure proves g's sign
    for mult in (1, 10, 100, 1000, 10000, 100000):
        du = u_den * mult
        u0L, u0U = rat_floor(st["u0"], du), rat_ceil(st["u0"], du)
        u2L, u2U = rat_floor(st["u2"], du), rat_ceil(st["u2"], du)
        assert f_agent(0, r_q, st["d"], u0L) > 0 and f_agent(0, r_q, st["d"], u0U) < 0
        assert f_agent(2, r_q, st["d"], u2L) > 0 and f_agent(2, r_q, st["d"], u2U) < 0
        S1L = -(u0U + u2U)
        S1U = -(u0L + u2L)
        c10L = -r_q * S1U
        c10U = -r_q * S1L
        if not (c10L > -DELTA_NEG_Q[1]):
            continue

        # h(S1, v) is strictly increasing in v and strictly decreasing in S1
        t_v = st["v"] + delta_neg[1]
        if t_v < mp.mpf("1e-6"):
            # Use clean power-of-2 bracket on slack t = v + dn1
            k_lo = int(mp.floor(mp.log(t_v, 2))) - 1
            k_hi = int(mp.ceil(mp.log(t_v, 2))) + 1
            vL = -DELTA_NEG_Q[1] + Fraction(1, 2 ** (-k_lo)) if k_lo < 0 else -DELTA_NEG_Q[1] + Fraction(2 ** k_lo)
            vU = -DELTA_NEG_Q[1] + Fraction(1, 2 ** (-k_hi)) if k_hi < 0 else -DELTA_NEG_Q[1] + Fraction(2 ** k_hi)
        else:
            dv = v_den * mult
            vL, vU = rat_floor(st["v"], dv), rat_ceil(st["v"], dv)
        # Ensure feasibility for h at (S1L, vL) and (S1U, vU)
        if not (vL > -DELTA_NEG_Q[1] and S1L - vL > -DELTA_NEG_Q[1]):
            continue
        if not (vU > -DELTA_NEG_Q[1] and S1U - vU > -DELTA_NEG_Q[1]):
            continue
        if not (h_agent1(S1L, vL) < 0 and h_agent1(S1U, vU) > 0):
            continue

        d1 = delta[1]
        dn1 = delta_neg[1]
        if want_pos:
            # Lower bound on g using c10L and vU
            c_b = q_to_mp(c10L)
            v_b = q_to_mp(vU)
            g_bound = (c_b + d1 * mp.log(1 + c_b / dn1) - C_star[1][0]) - (
                v_b + d1 * mp.log(1 + v_b / dn1) - C_star[1][1]
            ) + d1 * st["d"]
            ok = g_bound > 0
        else:
            # Upper bound on g using c10U and vL
            c_b = q_to_mp(c10U)
            v_b = q_to_mp(vL)
            g_bound = (c_b + d1 * mp.log(1 + c_b / dn1) - C_star[1][0]) - (
                v_b + d1 * mp.log(1 + v_b / dn1) - C_star[1][1]
            ) + d1 * st["d"]
            ok = g_bound < 0
        if ok:
            print(f"=== {name}: r = {r_q} ({float(r_q):.6f}) ===")
            print(f"  g(r)     = {mp.nstr(st['g'], 12)} (monotone bound = {mp.nstr(g_bound, 12)})")
            print(f"  u0       in [{u0L}, {u0U}]")
            print(f"  u2       in [{u2L}, {u2U}]")
            print(f"  c10      in [{float(c10L):.10f}, {float(c10U):.10f}] (slack >= {float(c10L + DELTA_NEG_Q[1]):.3e})")
            print(f"  v        in [{vL}, {vU}] (slack v+dn1 >= {float(vL + DELTA_NEG_Q[1]):.3e})")
            print(f"  z0       ≈ {mp.nstr(st['z0_s0'], 10)}")
            print(f"  f0L={mp.nstr(f_agent(0, r_q, st['d'], u0L), 6)}, f0U={mp.nstr(f_agent(0, r_q, st['d'], u0U), 6)}")
            print(f"  f2L={mp.nstr(f_agent(2, r_q, st['d'], u2L), 6)}, f2U={mp.nstr(f_agent(2, r_q, st['d'], u2U), 6)}")
            print(f"  hL ={mp.nstr(h_agent1(S1L, vL), 6)}, hU ={mp.nstr(h_agent1(S1U, vU), 6)}")
            return (u0L, u0U, u2L, u2U, vL, vU, g_bound)
    raise RuntimeError(f"Could not enclose {name}")


def main():
    print("Verifying exact rational brackets for AK (2017) 4-agent, 3-state counterexample")
    print("=" * 72)

    # Exact z^(1) = 0 equilibrium
    r1 = Q1_Q[1] / Q1_Q[0]
    st1 = eval_state(q_to_mp(r1))
    print(f"Equilibrium 1 (exact): r1 = {r1} ({float(r1):.12f}), g(r1) = {mp.nstr(st1['g'], 6)}, z0 = {mp.nstr(st1['z0_s0'], 6)}")
    print()

    # Bracket [a2, b2] for z^(2)
    a2, b2 = Fraction(84, 100), Fraction(86, 100)
    verify_endpoint("a2 (lower, g > 0)", a2, want_pos=True, u_den=10**4, v_den=10**4)
    print()
    verify_endpoint("b2 (upper, g < 0)", b2, want_pos=False, u_den=10**4, v_den=10**4)
    print()

    # Bracket [a3, b3] for z^(3)
    a3, b3 = Fraction(3327, 1000), Fraction(33276, 10000)
    verify_endpoint("a3 (lower, g > 0)", a3, want_pos=True, u_den=10**5, v_den=10**5)
    print()
    verify_endpoint("b3 (upper, g < 0)", b3, want_pos=False, u_den=10**8, v_den=10**8)
    print()

    # Confirm disjointness of r brackets
    assert a2 < b2 < r1 < a3 < b3
    print(f"Disjoint r-intervals verified: [{a2}, {b2}] < {r1} < [{a3}, {b3}]")

    # Find exact roots r2, r3 and verify z0 separation
    def bisect_root(a, b):
        ga = eval_state(a)["g"]
        for _ in range(120):
            m = (a + b) / 2
            gm = eval_state(m)["g"]
            if (ga > 0) == (gm > 0):
                a, ga = m, gm
            else:
                b = m
        return (a + b) / 2

    r2 = bisect_root(q_to_mp(a2), q_to_mp(b2))
    r3 = bisect_root(q_to_mp(a3), q_to_mp(b3))
    st2 = eval_state(r2)
    st3 = eval_state(r3)
    print()
    print("High-precision verification of all 3 equilibria (60 digits):")
    for k, st in [(1, st1), (2, st2), (3, st3)]:
        print(
            f"  z^({k}): r = {mp.nstr(st['r'], 20)}, "
            f"|g| = {mp.nstr(abs(st['g']), 6)}, "
            f"|y_err| = {mp.nstr(abs(st['y_err']), 6)}, "
            f"z0 = {mp.nstr(st['z0_s0'], 15)}, "
            f"min_slack = {mp.nstr(st['min_slack'], 6)}"
        )


if __name__ == "__main__":
    main()
