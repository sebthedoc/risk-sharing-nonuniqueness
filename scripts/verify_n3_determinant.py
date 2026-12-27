"""Exact verification of the three-agent determinant theorem (finite state space).

Pure Python 3, standard library only, rational arithmetic (no floating point).
Run: python3 verify_n3_determinant.py     (under a minute; ends with ALL CHECKS PASSED,
                                          or stops with "CHECK FAILED" and exit code 1)

Part A: region max delta_i <= 5/6  (coefficients of Tr and e2 on two triangles).
Part B: region delta_2 >= 5/6      (six pointwise inequalities (1A)-(3B)).

The two polynomial identities behind them are tested exactly (as identities of rational functions).
No check uses assert, so python -O does not skip anything.
"""
from fractions import Fraction as F


def require(cond, what):
    if not cond: raise SystemExit('CHECK FAILED: %s' % (what,))

class P(dict):                                    # exponent tuple -> Fraction
    def __add__(s, o):
        if hasattr(o, 'fac'): return NotImplemented
        o = lift(o); r = P(s)
        for k, v in o.items():
            r[k] = r.get(k, 0) + v
            if not r[k]: del r[k]
        return r
    __radd__ = __add__
    def __neg__(s): return P({k: -v for k, v in s.items()})
    def __sub__(s, o): return NotImplemented if hasattr(o, 'fac') else s + (-lift(o))
    def __rsub__(s, o): return lift(o) - s
    def __mul__(s, o):
        if hasattr(o, 'fac'): return NotImplemented
        o = lift(o); r = P()
        for a, u in s.items():
            for b, v in o.items():
                k = tuple(i + j for i, j in zip(a, b))
                r[k] = r.get(k, 0) + u * v
        return P({k: v for k, v in r.items() if v})
    __rmul__ = __mul__
    def __pow__(s, n):
        r = lift(1)
        for _ in range(n): r = r * s
        return r

def lift(c): return c if isinstance(c, P) else (P({(0,) * 6: F(c)}) if c else P())
def var(i): return P({tuple(int(j == i) for j in range(6)): F(1)})
x0, x1, x2, y0, y1, y2 = map(var, range(6))
X = x0 + x1 + x2
Y = y0 + y1 + y2
E = y0 + y1                                       # 6 Y eps
T = 5 * y0 + 5 * y1 + 6 * y2                      # 6 Y delta_2
U0 = 12 * x0 * Y + y0 * X
U1 = 12 * x1 * Y + y1 * X
U2 = 12 * x2 * Y + T * X
S = y0 * x0 * U1 * U2 + y1 * x1 * U0 * U2 + T * x2 * U0 * U1
# kernels times X*S
kP0 = x0 * U1 * (E * X * U2 - 144 * x2**2 * Y**2)
kP1 = x1 * U0 * (E * X * U2 - 144 * x2**2 * Y**2)
k10 = x0 * U2 * ((6*y0 + 5*y1 + 6*y2) * X * U1 - 144 * x1**2 * Y**2)
k01 = x1 * U2 * ((5*y0 + 6*y1 + 6*y2) * X * U0 - 144 * x0**2 * Y**2)
# C_i times 6 X Y
c0 = 12 * x0 * Y - (6 * Y - y0) * X
c1 = 12 * x1 * Y - (6 * Y - y1) * X
c2 = 12 * x2 * Y - E * X
ls = 6 * Y - y1                                   # 12 Y lambda_*
ms = 6 * Y + y1                                   # 12 Y (1 - lambda_*)

# N = (LHS - bound) * D with D > 0 ; each entry is the numerator for the stated D.
def numerators():
    XS = X * S
    a_b = y0 - y1                                 # (alpha - beta) * E
    N = {}
    # D = 1200 X Y E S
    N['1A'] = (1200*Y*E*(kP0 + kP1) + F(1200, 8*6) * a_b * (c0 - c1) * S
               + F(1200, 2*6) * 6 * Y * c2 * S - 636 * XS * Y * E)
    # D = 90 X Y E S
    N['1B'] = 90*Y*E*kP0 - 5 * c0 * E * S + 3 * 6 * Y * c2 * S - 6 * XS * Y * E
    # D = 6 X E^2 S Y ; 1/eps = 6Y/E
    N['2A'] = 6*E**2*Y*k01 + 24 * E * Y**2 * kP1 + 4 * E * Y * c0 * S + 9 * Y**2 * c2 * S
    # D = 72 X Y E S
    N['2B'] = (6 * E * (ls * k10 + ms * k01) - 24 * Y * (ls * kP0 - ms * kP1)
               + (8 * E + 6 * y0) * c0 * S + (24 * Y + 12 * y0) * c2 * S + 9 * XS * Y * E)
    # D = 120 X Y E S
    N['3A'] = 60*Y*E*(k10 + k01) + 5 * a_b * (c0 - c1) * S + 12 * XS * Y * E
    # D = 24 X Y S
    N['3B'] = 2 * (ls * k10 + ms * k01) + (c0 - c1) * S + 3 * XS * Y
    return N

def neg(p): return sum(1 for v in p.values() if v < 0)

def subs(p, V):
    """p at x = t0 V[0] + t1 V[1] + t2 V[2], as a polynomial in (t, y)."""
    lin = [V[0][i]*x0 + V[1][i]*x1 + V[2][i]*x2 for i in range(3)]
    by = {}
    for k, v in p.items(): by.setdefault(k[:3], {})[(0, 0, 0) + k[3:]] = v
    r = P()
    for (a, b, c), yp in by.items(): r = r + lin[0]**a * lin[1]**b * lin[2]**c * P(yp)
    return r

def disc_ok(p):
    """Write p = sum_k Pk x2^k. True if P0,P2,P3,P4 and 4 P0 P2 - m^2 have no negative
    coefficient, where -m is the negative part of P1. Then p >= 0 on the orthant."""
    Pk = {}
    for k, v in p.items(): Pk.setdefault(k[2], {})[k[:2] + (0,) + k[3:]] = v
    require(max(Pk) <= 4, 'degree in x2')
    Q = [P(Pk.get(i, {})) for i in range(5)]
    m = P({k: -v for k, v in Q[1].items() if v < 0})
    return all(neg(Q[i]) == 0 for i in (0, 2, 3, 4)) and neg(4*Q[0]*Q[2] - m*m) == 0

class Q:
    """num / product of named polynomial factors**exponent (exact, no cancellation)."""
    fac = {}                                       # name -> polynomial
    def __init__(s, num, den=None): s.n, s.d = lift(num), dict(den or {})
    @staticmethod
    def inv(name): return Q(1, {name: 1})
    def _num(s, d):                                # numerator over the denominator d
        r = s.n
        for k, e in d.items(): r = r * Q.fac[k]**(e - s.d.get(k, 0))
        return r
    def __add__(s, o):
        o = q(o); d = {k: max(s.d.get(k, 0), o.d.get(k, 0)) for k in {*s.d, *o.d}}
        return Q(s._num(d) + o._num(d), d)
    __radd__ = __add__
    def __neg__(s): return Q(-s.n, s.d)
    def __sub__(s, o): return s + (-q(o))
    def __rsub__(s, o): return q(o) - s
    def __mul__(s, o):
        o = q(o); return Q(s.n * o.n, {k: s.d.get(k, 0) + o.d.get(k, 0) for k in {*s.d, *o.d}})
    __rmul__ = __mul__
    def is_zero(s): return not s.n

def q(c): return c if isinstance(c, Q) else Q(c)

def check_raw():
    """Exact identity: each numerator N equals (inequality, LHS - bound) * D, with D as stated."""
    Q.fac = {'X': X, 'Y': Y, 'E': E, 'U0': U0, 'U1': U1, 'U2': U2, 'S': S}
    iX, iY, iE, iS = map(Q.inv, ('X', 'Y', 'E', 'S'))
    w = [2*x*iX for x in (x0, x1, x2)]
    d = [F(1, 6)*y*iY for y in (y0, y1)]; d.append(1 - d[0] - d[1])
    e = d[0] + d[1]
    ie = 6*Y*iE; require((e*ie - 1).is_zero(), '1/eps')
    b = []
    for i, (xi, Ui) in enumerate(zip((x0, x1, x2), (U0, U1, U2))):
        require((w[i] + d[i] - F(1, 6)*Ui*iX*iY).is_zero(), ('w+delta', i))
        b.append(12*xi*Y*Q.inv('U%d' % i))
        require((b[i]*(w[i] + d[i]) - w[i]).is_zero(), ('b', i))
    Sd = d[0]*b[0] + d[1]*b[1] + d[2]*b[2]
    iSd = F(1, 2)*U0*U1*U2*iS; require((Sd*iSd - 1).is_zero(), '1/S')
    C = [w[i] - (1 - d[i]) for i in range(3)]
    fP0 = b[0]*(e - w[2]*b[2])*iSd; fP1 = b[1]*(e - w[2]*b[2])*iSd
    f10 = b[0]*(1 - d[1] - w[1]*b[1])*iSd; f01 = b[1]*(1 - d[0] - w[0]*b[0])*iSd
    al, be = d[0]*ie, d[1]*ie; l = (1 - d[1])*F(1, 2)
    raw = {'1A': fP0 + fP1 + (al - be)*F(1, 8)*(C[0] - C[1]) + C[2]*ie*F(1, 2) - F(53, 100),
           '1B': fP0 - C[0]*F(1, 3) + C[2]*ie*F(1, 5) - F(1, 15),
           '2A': f01 + F(2, 3)*ie*fP1 + F(2, 3)*ie*C[0] + C[2]*ie*ie*F(1, 4),
           '2B': l*f10 + (1 - l)*f01 - F(2, 3)*ie*(l*fP0 - (1 - l)*fP1)
                 + (F(2, 3) + al*F(1, 2))*C[0] + (ie*F(1, 3) + al)*C[2] + F(1, 8),
           '3A': (f10 + f01)*F(1, 2) + (al - be)*F(1, 4)*(C[0] - C[1]) + F(1, 10),
           '3B': l*f10 + (1 - l)*f01 + (C[0] - C[1])*F(1, 4) + F(1, 8)}
    D = {'1A': 1200*X*Y*E*S, '1B': 90*X*Y*E*S, '2A': 6*X*E**2*S*Y,
         '2B': 72*X*Y*E*S, '3A': 120*X*Y*E*S, '3B': 24*X*Y*S}
    N = numerators()
    require(sorted(N) == sorted(raw) == sorted(D), 'six inequalities')
    for k in N:
        require((raw[k]*D[k] - N[k]).is_zero(), ('numerator identity', k))

def check_corner():
    N = numerators()
    e3 = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    for k in ('1A', '1B', '2A'):
        require(disc_ok(subs(N[k], e3)), k)
        print('B', k, 'discriminant certificate ok', flush=True)
    edge = [(1, 0), (3, 1), (2, 1), (1, 1), (1, 2), (0, 1)]
    for a, b in zip(edge, edge[1:]):
        require(disc_ok(subs(N['2B'], [a + (0,), b + (0,), (0, 0, 1)])), ('2B', a, b))
        print('B 2B piece', a, b, 'ok', flush=True)
    for k, m in (('3A', (1, 1, 0)), ('3B', (7, 5, 0))):
        for V in ([(1, 0, 0), m, (0, 0, 1)], [m, (0, 1, 0), (0, 0, 1)]):
            require(neg(subs(N[k], V)) == 0, k)
        print('B', k, 'all coefficients nonnegative ok', flush=True)

w=[x0,x1,x2]; t=[y0,y1,y2]
def L_polys(d, one_t):
    # raw L_k; homogenised afterwards
    u=[w[i]+d[i] for i in range(3)]
    Pk=[(one_t-d[(k+1)%3])*(one_t-d[(k+2)%3]) for k in range(3)]
    Rk=[F(1,2)*(2*d[k]-one_t) for k in range(3)]
    Ck=[w[k]-(one_t-d[k]) for k in range(3)]
    uuuS=sum((d[k]*w[k]*u[(k+1)%3]*u[(k+2)%3] for k in range(3)),P())
    L=[]
    for k in range(3):
        i,j=[a for a in range(3) if a!=k]
        ui,uj,uk=u[i],u[j],u[k]; wi,wj,wk=w[i],w[j],w[k]; Pi,Pj,Pp=Pk[i],Pk[j],Pk[k]
        L.append(2*Pp*wk*(wk*ui*uj+d[i]*wi*uj+d[j]*wj*ui)+2*Rk[k]*Ck[k]*uuuS
          +(Pi*wi**2*wj*uk+Pj*wj**2*wi*uk-Pp*wk**2*wi*uj-Pi*wi**2*wk*uj-Pp*wk**2*wj*ui-Pj*wj**2*wk*ui))
    return L
def homog(p, dw, dt):
    """multiply each monomial by (sum x/2)^a (sum t)^b to reach degrees dw, dt"""
    hw=F(1,2)*(x0+x1+x2); ht=y0+y1+y2
    r=P(); cw={}; ct={}
    groups={}
    for k,v in p.items():
        groups.setdefault((sum(k[:3]),sum(k[3:])),{})[k]=v
    for (a,b),g in groups.items():
        require(a<=dw and b<=dt, ('degree', a, b))
        r=r+P(g)*cw.setdefault(a,hw**(dw-a))*ct.setdefault(b,ht**(dt-b))
    return r
def check_region():
    T={'T1':[F(1,6)*(2*y0), F(1,6)*(2*y0+3*y1+y2), F(1,6)*(2*y0+3*y1+5*y2)],
       'T2':[F(1,12)*(4*y0+y2), F(1,12)*(4*y0+2*y1+y2), F(1,12)*(4*y0+10*y1+10*y2)]}
    for name,d in T.items():
        require(d[0]+d[1]+d[2]-(y0+y1+y2)==P(), name)
        L=L_polys(d, y0+y1+y2)            # "1" for tolerances is sigma = sum t
        Lh=[homog(l,4,5) for l in L]
        tr=Lh[0]+Lh[1]+Lh[2]
        e2=(Lh[0]*Lh[1]+Lh[1]*Lh[2]+Lh[2]*Lh[0])*(x0+x1+x2)
        for lab,p,wit in (('Tr',tr,[(2,1,1,5,0,0),(2,1,1,0,0,5)]),('E2*(sum w)',e2,[(3,3,3,10,0,0),(3,3,3,0,0,10)])):
            require(neg(p) == 0 and all(p.get(k, 0) > 0 for k in wit), (name, lab))
            print('A', name, lab, 'ok', flush=True)

def check_identity():
    """Exact identity 2 S u0u1u2 Q(w,v) = sum Lambda_k v_k^2 on sum v = 0, where sum w = 2 and
    sum delta = 1. Here w0, w1, delta0, delta1 are x0, x1, y0, y1. A quadratic form in two
    variables is fixed by its values at three vectors."""
    ww = [x0, x1, 2 - x0 - x1]; d = [y0, y1, 1 - y0 - y1]
    u = [ww[i] + d[i] for i in range(3)]
    Suuu = sum((d[k]*ww[k]*u[(k+1) % 3]*u[(k+2) % 3] for k in range(3)), P())
    uuu = u[0]*u[1]*u[2]
    Q.fac = {'u0': u[0], 'u1': u[1], 'u2': u[2], 'Suuu': Suuu}
    b = [ww[i]*Q.inv('u%d' % i) for i in range(3)]
    S_ = d[0]*b[0] + d[1]*b[1] + d[2]*b[2]
    iS = uuu*Q.inv('Suuu'); require((S_*iS - 1).is_zero(), '1/S')
    C = [ww[i] - (1 - d[i]) for i in range(3)]
    Pk = [(1 - d[(k+1) % 3])*(1 - d[(k+2) % 3]) for k in range(3)]
    R = [F(1, 2)*(2*d[k] - 1) for k in range(3)]
    M = [[(b[i] if i == j else 0) + (C[i] - d[i]*b[i])*b[j]*iS for j in range(3)] for i in range(3)]
    # L_polys reads the state from w = [x0, x1, x2]; substitute the dependent third coordinates
    saved = w[:]; w[:] = ww
    try: L = L_polys(d, lift(1))
    finally: w[:] = saved
    for v in ((1, 0, -1), (0, 1, -1), (1, -1, 0)):
        form = sum((v[i]*v[j]*Pk[i]*M[i][j] for i in range(3) for j in range(3)), Q(0))
        form = form + sum((v[k]**2*R[k]*C[k] for k in range(3)), P())
        rhs = sum((v[k]**2*L[k] for k in range(3)), P())
        require((2*S_*uuu*form - rhs).is_zero(), ('Lambda identity', v))
    print('A identity ok')

if __name__ == '__main__':
    check_raw(); print('B numerators match the inequalities (exact identities)')
    check_corner()
    check_region()
    check_identity()
    print('ALL CHECKS PASSED')
