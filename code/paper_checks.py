"""Re-derive every number quoted in the paper text (exactly where possible)."""
from fractions import Fraction as F
from math import factorial
from mpmath import mp, mpf, exp, quad, nstr
import greedy as G
from asymptotics import spider_par

mp.dps = 40
eta = exp(-2)
lam = (1 - eta) / 2
kap = (1 - 3 * eta) / 2


class Lin:                                   # p + q * e^-2, exact
    def __init__(s, p=0, q=0): s.p, s.q = F(p), F(q)
    def __add__(s, o): o = o if isinstance(o, Lin) else Lin(o); return Lin(s.p + o.p, s.q + o.q)
    __radd__ = __add__
    def __neg__(s): return Lin(-s.p, -s.q)
    def __sub__(s, o): return s + (-(o if isinstance(o, Lin) else Lin(o)))
    def __rsub__(s, o): return (-s) + o
    def __mul__(s, k): return Lin(s.p * k, s.q * k)
    __rmul__ = __mul__
    def __eq__(s, o): o = o if isinstance(o, Lin) else Lin(o); return s.p == o.p and s.q == o.q
    def val(s): return mpf(s.p.numerator) / s.p.denominator + mpf(s.q.numerator) / s.q.denominator * eta
    def __repr__(s): return "%s + %s eta = %s" % (s.p, s.q, nstr(s.val(), 10))


ETA, LAM, KAP, C = Lin(0, 1), Lin(F(1, 2), F(-1, 2)), Lin(F(1, 2), F(-3, 2)), F(2, 105)
def e(s): return Lin(G.a(s)) - LAM * s - KAP
def E(m): return sum((e(s) for s in range(1, m + 1)), Lin())
def g(d, m): return E(m) + (d - 1) * e(m + 1)
def psi(d): return KAP * ((d - 1) * (d - 2)) - C * (2 * d * d - 2 * d - 2) + d * g(d, 1) + (d - 1) * e(6)
def Phi(d): return KAP * ((d - 1) * (d - 2)) + d * g(d, 1) - d * E(3) + (d - 2) * E(4) - C * (d * d - 2)
def X(par): return F(G.M_value(par), factorial(len(par)))
def D(par): return X(par) - G.a(len(par))
def ok(cond, what):
    assert cond, what
    print("ok  ", what)


# path numbers
ok([G.a(n) for n in range(1, 8)] == [1, 1, F(5, 3), 2, F(37, 15), F(26, 9), F(349, 105)], "a_1..a_7")
ok(nstr(lam, 8) == "0.43233236" and nstr(kap, 8) == "0.29699708", "lambda, kappa decimals")
# Table of e_s, E_s
tab = {1: ((0, 2), "0.27067057", (0, 2), "0.27067057"),
       2: ((F(-1, 2), F(5, 2)), "-0.16166179", (F(-1, 2), F(9, 2)), "0.10900877"),
       3: ((F(-1, 3), 3), "0.07267252", (F(-5, 6), F(15, 2)), "0.18168129"),
       4: ((F(-1, 2), F(7, 2)), "-0.02632651", (F(-4, 3), 11), "0.15535478"),
       5: ((F(-8, 15), 4), "0.0080078", (F(-28, 15), 15), "0.16336258"),
       6: ((F(-11, 18), F(9, 2)), "-0.00210234", (F(-223, 90), F(39, 2)), "0.16126025")}
for s, (pe, de, pE, dE) in tab.items():
    assert e(s) == Lin(*pe) and E(s) == Lin(*pE), s
    assert abs(e(s).val() - mpf(de)) < 6e-9 and abs(E(s).val() - mpf(dE)) < 6e-9, s
print("ok   Table 1 (e_s, E_s)")
ok(mpf(1) / 9 < eta < mpf(5) / 33 and mpf("0.13533") < eta < mpf("0.13534"), "bounds on eta")
ok(e(4) - e(2) == ETA and e(1) == 2 * ETA and KAP + e(2) == ETA, "e_4-e_2 = eta, e_1 = 2 eta, kappa+e_2 = eta")
ok(e(2) + 2 * ETA == E(2), "e_2 + 2 eta = E_2")
ok(e(4) + 2 * (e(6) - e(4)) == Lin(F(-13, 18), F(11, 2)) and (e(4) + 2 * (e(6) - e(4))).val() > 0, "-13/18 + 11/2 eta > 0")
# psi
for d in range(3, 12):
    assert psi(d + 1) - psi(d) == 2 * d * (ETA - F(4, 105)) + Lin(F(-29, 18), F(19, 2)) and (psi(d + 1) - psi(d)).val() > 0
ok(psi(3) == Lin(F(-215, 63), 27) and nstr(psi(3).val(), 4) == "0.2414", "psi(3)")
t = 2 * psi(3) - 2 * E(5)
ok(t == 2 * Lin(F(-487, 315), 12) and nstr(t.val(), 4) == "0.156" and t.val() > mpf("0.15"), "2 psi(3) - 2 E_5 = %s" % t)
# Phi
for d in range(4, 12):
    assert Phi(d + 1) - Phi(d) == 2 * d * (ETA - F(2, 105)) + Lin(F(-319, 210), F(17, 2)) and (Phi(d + 1) - Phi(d)).val() > 0
ok(Phi(4) == Lin(F(-13, 5), 21) and nstr(Phi(4).val(), 4) == "0.242", "Phi(4)")
# g_3
ok(g(3, 1) == Lin(-1, 7) and g(3, 3) == Lin(F(-11, 6), F(29, 2)) and g(3, 0) == 4 * ETA and g(3, 2) == Lin(F(-7, 6), F(21, 2))
   and E(4) + 2 * e(6) == Lin(F(-23, 9), 20), "g_3 values")
ok(nstr(g(3, 1).val(), 3) == "-0.0527" and nstr(g(3, 3).val(), 4) == "0.129" and nstr(g(3, 2).val(), 4) == "0.2544"
   and nstr((E(4) + 2 * e(6)).val(), 4) == "0.1512", "g_3 decimals")
ok(2 * KAP + 2 * g(3, 1) + 2 * e(1) - 2 * E(3) == Lin(F(2, 3)), "H(S(2,2,1)) = 2/3")
b1 = 2 * KAP + 2 * g(3, 1) + g(3, 3) - 2 * E(5)
b2 = 2 * KAP + g(3, 1) + 2 * g(3, 3) - 3 * E(3) + E(2)
ok(b1 == Lin(F(9, 10), F(-9, 2)) and nstr(b1.val(), 4) == "0.291" and b1.val() > mpf(2) / 15, "t=2 bound")
ok(b2 == Lin(F(-5, 3), 15) and nstr(b2.val(), 4) == "0.3634", "t<=1 bound")
ok(2 * KAP + 3 * g(3, 1) == Lin(-2, 18) and 2 * KAP + 3 * g(3, 1) + 3 * e(5) - 2 * E(5) == Lin(F(2, 15)), "remark on 2/105")
ok(min(t.val(), b1.val() - mpf(2) / 15, b2.val() - mpf(2) / 15, Phi(4).val()) > mpf("0.15"), "slack > 0.15 away from equality cases")
# S(2,2,2)
par = spider_par([2, 2, 2]); H, B = G.HB_formula(par)
ok(X(par) == F(117, 35) and D(par) == F(2, 105) and H == F(2, 15) and B == 7, "S(2,2,2)")
ok(D(spider_par([2, 2, 2, 2])) == F(214, 2835), "D(S(2,2,2,2))")
p2 = lambda x: 1 - x + x * x / 2
ok(abs(3 + quad(lambda x: p2(x) ** 3, [0, 1]) - mpf(117) / 35) < mpf(10) ** -30, "X(S_3) = 3 + int p_2^3")
ok([D(spider_par([2, 2, q])) for q in range(1, 7)] == [F(1, 9), F(2, 105), F(1, 15), F(136, 2835), F(17, 315), F(544, 10395)], "D(F_1..F_6)")
# KC examples
def tree(edges):
    n = max(max(e_) for e_ in edges) + 1
    adj = [[] for _ in range(n)]
    for u, v in edges: adj[u].append(v); adj[v].append(u)
    par = [-1] * n; order = [0]; seen = {0}
    for u in order:
        for v in adj[u]:
            if v not in seen: seen.add(v); par[v] = u; order.append(v)
    # relabel so that parents precede children
    idx = {v: i for i, v in enumerate(order)}
    out = [-1] * n
    for v in order:
        if par[v] >= 0: out[idx[v]] = idx[par[v]]
    return out
T = tree([(0, 1), (1, 2), (2, 3), (3, 4), (0, 5), (0, 6), (4, 7), (4, 8)])
T2 = tree([(0, 1), (1, 2), (2, 3), (1, 4), (0, 5), (0, 6), (4, 7), (4, 8)])
U = tree([(0, 1), (1, 2), (0, 3), (0, 4), (2, 5), (2, 6)])
ok(X(T) == F(73, 15) and X(T2) == F(34, 7) and X(T) - X(T2) == F(1, 105), "KC example: 73/15 -> 34/7")
ok(X(spider_par([1, 1, 1])) == F(5, 2) and X(spider_par([1, 1, 2])) == F(41, 15) and X(spider_par([1, 1, 3])) == F(13, 4)
   and X(U) == F(85, 21), "auxiliary values in the KC table")
ok(4 * F(21, 4) + 2 * F(56, 15) + 2 * F(11, 2) + F(13, 3) == F(219, 5) and 4 * F(21, 4) + 2 * F(11, 3) + 6 + F(13, 3) + F(106, 21) == F(306, 7),
   "sums in the KC proof")
S1115 = spider_par([1, 1, 1, 5])
K = tree([(0, 1), (0, 2), (0, 3), (0, 4), (4, 5), (5, 6), (4, 7), (7, 8)])
ok(X(S1115) == F(139, 28) and X(K) == F(521, 105), "second 9-vertex example")
# Section 6 integrals
em1 = exp(-1)
ok(abs(quad(lambda x: p2(x) ** 2 * exp(-x), [0, 1]) - (3 - mpf(29) / 4 * em1)) < mpf(10) ** -30, "int p_2^2 e^-t")
Sf = lambda x: exp(-x) * (x + 19) - (19 - 18 * x + 8 * x ** 2 - 2 * x ** 3 + x ** 4 / 4)
dS = lambda x: mp.diff(Sf, x)
ok(all(abs(dS(x) + Sf(x) - (exp(-x) - p2(x) ** 2)) < mpf(10) ** -20 for x in (mpf("0.1"), mpf("0.5"), mpf("0.9"))) and abs(Sf(0)) < mpf(10) ** -30, "S solves S' = G_0' - S")
ok(abs(quad(lambda x: exp(-x) * Sf(x), [0, 1]) - (kap / 2 + 19 * lam - 11 + mpf(29) / 4 * em1)) < mpf(10) ** -30, "int e^-t S")
ok(abs(quad(lambda x: x * exp(-2 * x), [0, 1]) - kap / 2) < mpf(10) ** -30 and abs(14 * lam - 6 - (1 - 7 * eta)) < mpf(10) ** -30, "kappa/2 and 14 lambda - 6")
print("     1 - 7 e^-2 =", nstr(1 - 7 * eta, 12))
# limits table
lims = {"2,2": (1 - 7 * eta, "0.05265302"), "2": (2 * eta / 3, "0.09022352"), "": (mpf(1) / 3 - eta - 4 * exp(-3) / 3, "0.13161529"),
        "1": ((1 - eta) / 4, "0.21616618")}
q = 40
for legs, (lim, dec) in lims.items():
    fixed = [int(x) for x in legs.split(",") if x]
    par = spider_par(fixed + [q] * (3 - len(fixed)))
    d = D(par); val = mpf(d.numerator) / d.denominator
    assert abs(val - lim) < mpf(10) ** -25 and abs(lim - mpf(dec)) < 6e-9, legs
for legs, lim, dec in (([2, 3], 2 - 14 * eta, "0.10530603"), ([1, 2], mpf(1) / 2 - 5 * eta / 2, "0.16166179"),
                       ([2, 4], None, "0.08528654"), ([2, 2, 2], None, "0.13574261"), ([1, 1], None, "0.33618248")):
    d = D(spider_par(legs + [q])); val = mpf(d.numerator) / d.denominator
    assert abs(val - mpf(dec)) < 6e-9 and (lim is None or abs(val - lim) < mpf(10) ** -25), legs
print("ok   Table of limits (exact values at q = 40)")
# H(F_q) -> 1/3, B = 7
H, B = G.HB_formula(spider_par([2, 2, 40]))
ok(B == 7 and abs(float(H) - 1 / 3) < 1e-12, "H(F_q) -> 1/3, B(F_q) = 7")
# periodic construction and star
per = 1 + (1 - exp(-mpf(14) / 15)) / 4 - mpf(5) / 2 * lam
ok(nstr(per, 3) == "0.0709", "comb with two pendant 2-paths per vertex: %s per leaf" % nstr(per, 8))
star = [-1] + [0] * 21
ok(D(star) == F(221, 11) - G.a(22) and nstr(mpf(float(D(star))) / 19, 4) == "0.5412", "star on 22 vertices")
print("\nALL PAPER NUMBERS CONFIRMED")
