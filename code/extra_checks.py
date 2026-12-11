"""Small checks backing individual sentences of the paper."""
from fractions import Fraction as F
from math import factorial, exp
from mpmath import mp, mpf
import greedy as G
from census import describe

# (1) the smallest normalised gains overall for n <= 14
rows = []
for n in range(4, 15):
    fn = factorial(n)
    for lay in G.layouts(n):
        par = G.parents_from_layout(lay)
        L = G.leaves(par)
        if L == 2:
            continue
        g = F(G.M_value(par), fn) - G.a(n)
        rows.append((g / (L - 2), n, L, describe(lay)))
rows.sort()
print("ten smallest values of D/(L-2) over all non-path trees with n <= 14:")
for r in rows[:10]:
    print("   %-22s %.8f  n=%d L=%d  %s" % (r[0], float(r[0]), r[1], r[2], r[3]))

# (2) sign and size of D(F_q) - (1 - 7e^-2)
mp.dps = 60
c = 1 - 7 * mp.exp(-2)
from asymptotics import spider_par
ok = True
for q in range(1, 41):
    par = spider_par([2, 2, q]); n = len(par)
    g = F(G.M_value(par), factorial(n)) - G.a(n)
    d = mpf(g.numerator) / mpf(g.denominator) - c
    if (d > 0) != (q % 2 == 1):
        ok = False
    if q in (11, 12, 13, 20, 40):
        print("q=%d  D(F_q) - (1-7e^-2) = %s" % (q, mp.nstr(d, 5)))
print("sign of D(F_q) - (1-7e^-2) equals (-1)^(q+1) for 1 <= q <= 40:", ok)

# (3) periodic constructions: k spine vertices, each carrying j pendant paths of length two
def comb(k, j):
    par = [-1]
    spine = [0]
    for i in range(1, k):
        par.append(spine[-1]); spine.append(len(par) - 1)
    for s in spine:
        for _ in range(j):
            par.append(s); u = len(par) - 1
            par.append(u)
    return par

lam = (1 - exp(-2)) / 2
for j, formula in ((1, (1 - exp(-4 / 3)) / 2 - (3 * lam - 1)), (2, (2 + (1 - exp(-14 / 15)) / 2 - 5 * lam) / 2)):
    gains = []
    for k in (6, 7, 8, 9):
        par = comb(k, j); n = len(par)
        gains.append(float(F(G.M_value(par), factorial(n)) - G.a(n)))
    slope = gains[-1] - gains[-2]
    print("j=%d pendant 2-paths per spine vertex: gain per period %.8f, per leaf %.8f  (formula per leaf %.8f)"
          % (j, slope, slope / j, formula))
