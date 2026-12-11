"""Exact gains of a few families with long legs, compared with their closed-form limits."""
from fractions import Fraction as F
from math import factorial, exp
import greedy as G


def spider_par(legs):
    """Parent array of the spider with the given leg lengths (centre = vertex 0)."""
    par = [-1]
    for L in legs:
        prev = 0
        for _ in range(L):
            par.append(prev)
            prev = len(par) - 1
    return par


def path_with_arm(left, right, arm):
    """Path with `left`+1+`right` vertices and a pendant path of `arm` vertices at the middle vertex."""
    return spider_par([left, right, arm])


def gain(par):
    n = len(par)
    return F(G.M_value(par), factorial(n)) - G.a(n)


def main():
    e2, e3 = exp(-2), exp(-3)
    rows = [
        ("forked end  spider(2,2,q)",        lambda q: spider_par([2, 2, q]),      1 - 7 * e2,              "1 - 7e^-2"),
        ("triple fork spider(2,2,2,q)",      lambda q: spider_par([2, 2, 2, q]),   None,                    "(per extra leaf: half)"),
        ("mid 2-arm   spider(2,q,q)",        lambda q: spider_par([2, q, q]),      2 * e2 / 3,              "(2/3)e^-2"),
        ("mid leaf    spider(1,q,q)",        lambda q: spider_par([1, q, q]),      (1 - e2) / 4,            "(1 - e^-2)/4"),
        ("3 long legs spider(q,q,q)",        lambda q: spider_par([q, q, q]),      1 / 3 - e2 - 4 * e3 / 3, "1/3 - e^-2 - (4/3)e^-3"),
        ("end leaf    spider(1,1,q)",        lambda q: spider_par([1, 1, q]),      None,                    ""),
        ("end 1,2     spider(1,2,q)",        lambda q: spider_par([1, 2, q]),      None,                    ""),
        ("end 2,3     spider(2,3,q)",        lambda q: spider_par([2, 3, q]),      None,                    ""),
        ("end 2,4     spider(2,4,q)",        lambda q: spider_par([2, 4, q]),      None,                    ""),
        ("end 4,4     spider(4,4,q)",        lambda q: spider_par([4, 4, q]),      None,                    ""),
    ]
    for name, build, lim, formula in rows:
        vals = [float(gain(build(q))) for q in (10, 20, 30)]
        print("%-30s q=10: %.12f  q=20: %.12f  q=30: %.12f   limit %s %s"
              % (name, vals[0], vals[1], vals[2], "%.12f" % lim if lim is not None else "-", formula))

    print("\nforked path gains D(spider(2,2,q)), q = 1..24 (exact, then float):")
    for q in range(1, 25):
        g = gain(spider_par([2, 2, q]))
        print("q=%2d n=%2d  %-40s %.12f   diff from 1-7e^-2: %+.3e" % (q, q + 5, g, float(g), float(g) - (1 - 7 * e2)))


if __name__ == "__main__":
    main()
