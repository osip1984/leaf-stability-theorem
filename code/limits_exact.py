"""Exact limiting gains of spiders with fixed legs and r long legs (r = 1, 2, 3), by the method of
the proof of the forked-path theorem, done symbolically.  Usage: python limits_exact.py"""
from fractions import Fraction as F
from math import factorial
import sympy as sp
from mpmath import mp, mpf
import greedy as G
from asymptotics import spider_par

t, x = sp.symbols("t x", real=True)
lam = (1 - sp.exp(-2)) / 2
kap = (1 - 3 * sp.exp(-2)) / 2


def p(j, v=t):
    return sum(sp.Rational((-1) ** i, factorial(i)) * v ** i for i in range(j + 1))


def I0t(f):                       # int_0^t f
    return sp.integrate(f.subs(t, x), (x, 0, t))


def I01(f):                       # int_0^1 f
    return sp.integrate(f, (t, 0, 1))


def limit_gain(legs, r):
    """lim_{q->oo} D(S(legs, q, ..., q)) with r copies of q."""
    prod = sp.Integer(1)
    for l in legs:
        prod *= p(l)
    total = I01(sp.expand(prod * sp.exp(-r * t)))                      # the centre
    for i, l in enumerate(legs):                                        # vertices of the fixed legs
        others = sp.Integer(1)
        for i2, l2 in enumerate(legs):
            if i2 != i:
                others *= p(l2)
        W = 1 - I0t(sp.expand(others * sp.exp(-r * t)))
        for j in range(1, l + 1):
            total += I01(sp.expand(p(l - j) * W))
            W = 1 - I0t(W)
    U0 = 1 - I0t(sp.expand(prod * sp.exp(-(r - 1) * t)))                # survival of the centre without one tail
    G0p = sp.diff(U0 - sp.exp(-t), t)
    Wsum = sp.exp(-t) * I0t(sp.expand(sp.exp(t) * G0p))                 # sum of the corrections G_k
    total += r * (kap / 2 + I01(sp.expand(sp.exp(-t) * Wsum)))
    total -= (1 + sum(legs)) * lam + kap
    return sp.simplify(sp.expand(total))


mp.dps = 50
q = 40
rows = [([2, 2], 1), ([2], 2), ([], 3), ([1], 2), ([2, 3], 1), ([1, 2], 1), ([2, 4], 1), ([2, 2, 2], 1), ([1, 1], 1), ([1, 3], 1), ([3, 3], 1)]
for legs, r in rows:
    val = limit_gain(legs, r)
    par = spider_par(legs + [q] * r)
    d = F(G.M_value(par), factorial(len(par))) - G.a(len(par))
    num = mpf(d.numerator) / mpf(d.denominator)
    diff = abs(num - mpf(sp.N(val, 50)))
    name = "S(%s)" % ",".join([str(l) for l in legs] + ["q"] * r)
    print("%-14s limit = %-52s = %.12f   |exact D at q=%d - limit| = %.1e" % (name, sp.nsimplify(val), float(sp.N(val, 20)), q, float(diff)))
    assert diff < mpf(10) ** -20, name
print("all closed forms agree with the exact gains at q = %d" % q)
