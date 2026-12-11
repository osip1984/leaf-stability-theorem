"""Sanity checks for greedy.py (run before trusting any census)."""
import time
from fractions import Fraction
from math import factorial
from greedy import *

OEIS_A000055 = [None, 1, 1, 1, 2, 3, 6, 11, 23, 47, 106, 235, 551, 1301, 3159, 7741, 19320, 48629]

# 1. path numbers
for n in range(0, 40):
    assert a(n) == a_closed(n), n
assert a(5) == Fraction(37, 15) and a(7) == Fraction(349, 105)
print("path numbers: recurrence == closed form for n < 40")

# 2. enumeration: counts and pairwise non-isomorphism
for n in range(1, 15):
    seen = set()
    for lay in layouts(n):
        seen.add(canonical(parents_from_layout(lay)))
    cnt = sum(1 for _ in layouts(n))
    assert cnt == OEIS_A000055[n] == len(seen), (n, cnt, len(seen))
print("enumeration: counts match OEIS A000055 and classes are distinct for n <= 14")

# 3. X: polynomial method vs brute-force first-vertex recurrence
for n in range(1, 11):
    for lay in layouts(n):
        par = parents_from_layout(lay)
        assert Fraction(M_value(par), factorial(n)) == X_bruteforce(par), lay
print("X(T): survival polynomials == brute force for all trees with n <= 10")

# 4. H, B: edge-split formulas vs definitions; and n D = H + sum D(C) => checked via induction identity
for n in range(2, 12):
    for lay in layouts(n):
        par = parents_from_layout(lay)
        assert HB_formula(par) == HB_definition(par), lay
print("H, B: formulas (10),(11) == definitions for all trees with 2 <= n <= 11")

# 5. small census (compare with Table 1 of the draft)
t0 = time.time()
for n in range(4, 14):
    best = None
    fn = factorial(n)
    Mp = a(n) * fn
    viol = 0
    for lay in layouts(n):
        par = parents_from_layout(lay)
        L = leaves(par)
        if L == 2:
            continue
        g = Fraction(M_value(par), fn) - a(n)
        r = g / (L - 2)
        if 105 * g < 2 * (L - 2):
            viol += 1
        if best is None or r < best[0]:
            best = (r, L, lay)
    print(n, best[0], float(best[0]), "L=%d" % best[1], "viol=%d" % viol, best[2])
print("time %.1fs" % (time.time() - t0))
