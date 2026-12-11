"""Machine check of every identity and inequality used in the proof of the
one-step inequality 105 H(T) >= 2 B(T).

All numbers are of the form p + q*eps with eps = e^{-2} and p, q exact
rationals; signs are decided rigorously from a rational enclosure of eps.
"""
import sys
from fractions import Fraction as F
from math import factorial
import greedy as G

# rational enclosure of eps = e^{-2}: alternating series, terms decreasing from j >= 2
_ps = [F(0)]
for j in range(0, 81):
    _ps.append(_ps[-1] + F((-2) ** j, factorial(j)))
EPS_LO, EPS_HI = min(_ps[-1], _ps[-2]), max(_ps[-1], _ps[-2])
assert EPS_HI - EPS_LO < F(1, 10 ** 90)


class Lin:
    __slots__ = ("p", "q")

    def __init__(self, p=0, q=0):
        self.p, self.q = F(p), F(q)

    def __add__(self, o):
        o = o if isinstance(o, Lin) else Lin(o)
        return Lin(self.p + o.p, self.q + o.q)
    __radd__ = __add__

    def __neg__(self):
        return Lin(-self.p, -self.q)

    def __sub__(self, o):
        return self + (-(o if isinstance(o, Lin) else Lin(o)))

    def __rsub__(self, o):
        return Lin(o) - self

    def __mul__(self, k):
        return Lin(self.p * k, self.q * k)
    __rmul__ = __mul__

    def lo(self):
        return self.p + self.q * (EPS_LO if self.q >= 0 else EPS_HI)

    def hi(self):
        return self.p + self.q * (EPS_HI if self.q >= 0 else EPS_LO)

    def pos(self):
        return self.lo() > 0

    def nonneg_exact(self):
        return self.lo() > 0 or (self.p == 0 and self.q == 0)

    def __float__(self):
        return float(self.p + self.q * EPS_LO)

    def __repr__(self):
        return "%s + %s*eps (~%.8f)" % (self.p, self.q, float(self))


def gt(x, y):
    return (x - y).pos()


def ge(x, y):
    return (x - y).nonneg_exact()


KAPPA = Lin(F(1, 2), F(-3, 2))          # kappa = lambda - eps = (1 - 3 eps)/2
C = F(2, 105)
_e = {}


def e(s):
    """e_s = a_s - (s+1) lambda + eps,  lambda = (1 - eps)/2."""
    if s not in _e:
        _e[s] = Lin(G.a(s) - F(s + 1, 2), F(s + 3, 2))
    return _e[s]


_E = {0: Lin()}


def E(m):
    if m not in _E:
        _E[m] = E(m - 1) + e(m)
    return _E[m]


def g(d, m):
    return E(m) + (d - 1) * e(m + 1)


def psi(d):
    return KAPPA * ((d - 1) * (d - 2)) - C * (2 * d * d - 2 * d - 2) + d * g(d, 1) + (d - 1) * e(6)


def Phi(d):
    return (KAPPA * ((d - 1) * (d - 2)) + d * g(d, 1) - d * E(3) + (d - 2) * E(4)
            - C * ((d + 1) * (d - 2) + d))


def check(cond, msg):
    if not cond:
        print("FAILED:", msg)
        sys.exit(1)


# ---------------------------------------------------------------- Lemma on e_s
print("e_1..e_7 :", [round(float(e(s)), 8) for s in range(1, 8)])
print("E_1..E_7 :", [round(float(E(s)), 8) for s in range(1, 8)])
for s in range(1, 60):
    sign = 1 if s % 2 == 1 else -1
    check((sign * e(s)).pos(), "sign of e_%d" % s)
    check(gt(sign * e(s), -sign * e(s + 1)), "|e_%d| > |e_%d|" % (s, s + 1))
print("Lemma (alternation, decreasing magnitude of e_s): verified for s < 60")
check(e(1).p == 0 and e(1).q == 2, "e_1 = 2 eps")
check((e(1) + 2 * e(2) - 2 * e(4)).p == 0 and (e(1) + 2 * e(2) - 2 * e(4)).q == 0, "e1+2e2 = 2e4")
print("identities: e_1 = 2 eps,  e_1 + 2 e_2 = 2 e_4 = -(1 - 7 eps):", e(1) + 2 * e(2))
print("kappa + e_2 =", KAPPA + e(2))

# ---------------------------------------------------------------- constants of the proof
print("\n-- constants --")
print("g_3(1) =", g(3, 1)); print("g_3(3) =", g(3, 3))
for d in range(3, 40):
    for m in list(range(0, 30)):
        check(ge(g(d, m), g(d, 1)), "g_d(m) >= g_d(1)  d=%d m=%d" % (d, m))
    check(ge((d - 1) * e(4), g(d, 1)), "(d-1)e_4 >= g_d(1)")
for m in [0, 2] + list(range(4, 40)):
    check(ge(g(3, m), g(3, 3)), "g_3(m) >= g_3(3), m=%d" % m)
for j in range(2, 60):
    check(ge(E(3), E(j)) and ge(E(j), E(2)), "E_2 <= E_j <= E_3")
    if j >= 3:
        check(ge(E(j), E(4)), "E_j >= E_4 for j>=3")
    if j >= 4:
        check(ge(E(5), E(j)), "E_j <= E_5 for j>=4")
print("psi(3) =", psi(3), "   E_5 =", E(5))
check(gt(psi(3), E(5)), "psi(3) > E_5")
for d in range(3, 200):
    check(gt(psi(d + 1), psi(d)), "psi increasing")
    if d >= 4:
        check(gt(Phi(d + 1), Phi(d)), "Phi increasing")
check(Phi(4).pos(), "Phi(4) > 0")
print("Phi(4) =", Phi(4))
# spider d=3, the three cases
caseA = 2 * KAPPA + 2 * g(3, 1) + 2 * e(1) - 2 * E(3)                      # (1,1,0): exact value of H
caseB = 2 * KAPPA + 2 * g(3, 1) + g(3, 3) - 2 * E(5)                       # (1,1,m), m >= 2: lower bound
caseC = 2 * KAPPA + g(3, 1) + 2 * g(3, 3) - 3 * E(3) + E(2)                # at most one m_i = 1
print("spider d=3: H(1,1,0) =", caseA, "| bound (1,1,m>=2):", caseB, "| bound k<=1:", caseC)
check(gt(caseA, Lin(6 * C)) and gt(caseB, Lin(7 * C)) and gt(caseC, Lin(7 * C)), "spider cases")

# ---------------------------------------------------------------- per-tree checks
def tree_checks(par):
    n = len(par)
    adj = G.adjacency(par)
    deg, size = G.degrees_sizes(par)

    def s(u, w):                     # size of the side of w after cutting uw
        return size[w] if par[w] == u else n - size[u]

    H, B = G.HB_formula(par)
    V3 = [u for u in range(n) if deg[u] >= 3]
    # identity (*)
    S = Lin()
    for u in range(n):
        if deg[u] >= 2:
            for w in adj[u]:
                S = S + (deg[u] - 1) * e(s(u, w))
    quad = sum((deg[u] - 1) * (deg[u] - 2) for u in range(n))
    star = KAPPA * quad + S - 2 * E(n - 2)
    check(star.q == 0 and star.p == H, "identity (*) %s" % par)
    if not V3:
        check(H == 0 and B == 0, "path")
        return None
    tot = Lin()
    minPsi = None
    for u in V3:
        d = deg[u]
        nb2 = sum(1 for w in adj[u] if deg[w] == 2)
        nb3 = sum(1 for w in adj[u] if deg[w] >= 3)
        beta = (d + 1) * (d - 2) + nb2 + (d - 1) * nb3
        Psi = KAPPA * ((d - 1) * (d - 2)) - C * beta
        for w in adj[u]:
            # walk the thread u, x_m, ..., x_1, r
            chain = [u]
            prev, cur = u, w
            while deg[cur] == 2:
                chain.append(cur)
                nxt = adj[cur][0] if adj[cur][1] == prev else adj[cur][1]
                prev, cur = cur, nxt
            r = cur
            m = len(chain) - 1
            A = s(prev, r)                       # side of r seen from the thread
            Gin = Lin()
            for k in range(m):
                Gin = Gin + e(A + k)
            Gin = Gin + (d - 1) * e(A + m)
            check(A + m == s(u, w), "thread sizes")
            check(ge(Gin, g(d, 1)), "incoming Gamma >= g_d(1)")
            Psi = Psi + Gin
            if deg[r] == 1:
                check(A == 1, "leaf side")
                A2 = n - m - 1
                Gout = Lin()
                for k in range(m):
                    Gout = Gout + e(A2 + k)
                if len(V3) >= 2:
                    check(A2 >= 5 and ge(Gout, e(6)), "outgoing >= e_6")
                Psi = Psi + Gout
        if len(V3) >= 2:
            check(ge(Psi, psi(d)), "Psi'(u) >= psi(d)")
        tot = tot + Psi
        minPsi = Psi if minPsi is None or gt(minPsi, Psi) else minPsi
    total = tot - 2 * E(n - 2)
    check(total.q == 0 and total.p == H - C * B, "decomposition sums to H - cB")
    check(H - C * B >= 0, "one-step inequality")
    return len(V3), H - C * B


print("\n-- per-tree checks --")
NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 14
for n in range(2, NMAX + 1):
    cnt = 0
    min_multi = None
    eq = 0
    for lay in G.layouts(n):
        par = G.parents_from_layout(lay)
        r = tree_checks(par)
        cnt += 1
        if r is None:
            continue
        nb, slack = r
        if slack == 0:
            eq += 1
        if nb >= 2 and (min_multi is None or slack < min_multi):
            min_multi = slack
    print("n=%2d trees=%6d  equality cases (non-path)=%d  min slack with >=2 branch vertices=%s"
          % (n, cnt, eq, "-" if min_multi is None else "%.6f" % float(min_multi)), flush=True)
print("lower bound proved for >=2 branch vertices: 2(psi(3)-E_5) = %.6f" % float(2 * (psi(3) - E(5))))

# ---------------------------------------------------------------- spiders by formula
print("\n-- spiders --")
def spider_H(ms):
    d = len(ms); n = 1 + sum(m + 1 for m in ms)
    h = KAPPA * ((d - 1) * (d - 2)) + (d - 2) * E(n - 2)
    for m in ms:
        h = h + g(d, m) - E(n - m - 2)
    return h, (d + 1) * (d - 2) + sum(1 for m in ms if m >= 1)

from itertools import combinations_with_replacement as cwr
best = None
for ms in cwr(range(0, 41), 3):
    h, b = spider_H(ms)
    slack = h - C * b
    if ms == (1, 1, 1):
        check(slack.p == 0 and slack.q == 0, "S_3 equality")
        continue
    check(slack.pos(), "spider %s" % (ms,))
    if best is None or gt(best[0], slack):
        best = (slack, ms)
print("3-leg spiders with <= 41 edges per leg: only equality at (1,1,1); next smallest slack %.6f at m=%s" % (float(best[0]), best[1]))
for d in range(4, 9):
    best = None
    for ms in cwr(range(0, 9), d):
        h, b = spider_H(ms)
        slack = h - C * b
        check(slack.pos() and ge(slack, Phi(d)), "spider d=%d %s" % (d, ms))
        if best is None or gt(best[0], slack):
            best = (slack, ms)
    print("d=%d: min slack %.6f at m=%s  (proved bound Phi(d)=%.6f)" % (d, float(best[0]), best[1], float(Phi(d))))
print("\nALL CHECKS PASSED")
