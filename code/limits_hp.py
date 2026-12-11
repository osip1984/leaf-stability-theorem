"""High-precision comparison of exact gains at q = 45 with closed-form limits."""
from fractions import Fraction as F
from math import factorial
from mpmath import mp, mpf, exp
import greedy as G
from asymptotics import spider_par

mp.dps = 40
e2, e3 = exp(-2), exp(-3)


def gain(legs):
    par = spider_par(legs)
    n = len(par)
    g = F(G.M_value(par), factorial(n)) - G.a(n)
    return mpf(g.numerator) / mpf(g.denominator)


q = 45
rows = [
    ("S(2,2,q)", [2, 2, q], 1 - 7 * e2, "1 - 7e^-2"),
    ("S(1,q,q)", [1, q, q], (1 - e2) / 4, "(1 - e^-2)/4"),
    ("S(2,q,q)", [2, q, q], 2 * e2 / 3, "(2/3)e^-2"),
    ("S(q,q,q)", [q, q, q], mpf(1) / 3 - e2 - 4 * e3 / 3, "1/3 - e^-2 - (4/3)e^-3"),
    ("S(1,2,q)", [1, 2, q], mpf(1) / 2 - 5 * e2 / 2, "1/2 - (5/2)e^-2  [observed]"),
    ("S(2,3,q)", [2, 3, q], 2 - 14 * e2, "2 - 14e^-2  [observed]"),
    ("S(1,1,q)", [1, 1, q], None, ""),
    ("S(2,2,2,q)", [2, 2, 2, q], None, ""),
    ("S(2,4,q)", [2, 4, q], None, ""),
]
for name, legs, lim, formula in rows:
    g = gain(legs)
    if lim is None:
        print("%-11s %s" % (name, mp.nstr(g, 25)))
    else:
        print("%-11s %s   limit %s   |diff| = %s   %s" % (name, mp.nstr(g, 25), mp.nstr(lim, 25), mp.nstr(abs(g - lim), 3), formula))
