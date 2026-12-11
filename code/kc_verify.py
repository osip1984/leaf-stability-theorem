"""Independent verification of the smallest counterexamples to KC-monotonicity."""
import random
from fractions import Fraction as F
from math import factorial
from itertools import permutations
import greedy as G
from census import describe
from kc import relabel


def X_perm(adj):
    """X by brute-force enumeration of all n! orders (no recurrences at all)."""
    n = len(adj)
    tot = 0
    for perm in permutations(range(n)):
        taken = [False] * n
        c = 0
        for v in perm:
            if not any(taken[w] for w in adj[v]):
                taken[v] = True
                c += 1
        tot += c
    return F(tot, factorial(n))


def X_mc(adj, trials, seed=1):
    rng = random.Random(seed)
    n = len(adj); order = list(range(n)); tot = 0
    for _ in range(trials):
        rng.shuffle(order)
        taken = [False] * n
        for v in order:
            if not any(taken[w] for w in adj[v]):
                taken[v] = True; tot += 1
    return tot / trials


def edges(adj):
    return sorted((u, v) for u in range(len(adj)) for v in adj[u] if u < v)


found = 0
for n in (8, 9):
    for lay in G.layouts(n):
        par = G.parents_from_layout(lay)
        adj = G.adjacency(par)
        deg = [len(a) for a in adj]
        for x in range(n):
            if deg[x] < 2:
                continue
            for w in adj[x]:
                prev, cur = x, w
                while True:
                    y, z = cur, prev
                    if deg[y] >= 2 and x < y:
                        new = [list(a) for a in adj]
                        for v in adj[y]:
                            if v != z:
                                new[y].remove(v); new[v].remove(y)
                                new[x].append(v); new[v].append(x)
                        X0 = F(G.M_value(par), factorial(n)); X1 = F(G.M_value(relabel(new)), factorial(n))
                        if X1 <= X0 or (n == 8 and X1 - X0 == F(1, 480)):
                            found += 1
                            print("n=%d  T = %s   edges %s" % (n, describe(lay), edges(adj)))
                            print("      KC w.r.t. x=%d, y=%d (z=%d)  ->  T' = %s   edges %s"
                                  % (x, y, z, describe_adj(new) if False else "", edges(new)))
                            print("      leaves: %d -> %d" % (sum(d == 1 for d in deg), sum(len(a) == 1 for a in new)))
                            print("      polynomial method : X(T) = %s, X(T') = %s, difference %s" % (X0, X1, X1 - X0))
                            b0, b1 = G.X_bruteforce(par), G.X_bruteforce(relabel(new))
                            print("      subset recurrence : X(T) = %s, X(T') = %s" % (b0, b1))
                            if n <= 9:
                                p0, p1 = X_perm(adj), X_perm(new)
                                print("      all %d! orders     : X(T) = %s, X(T') = %s" % (n, p0, p1))
                                assert p0 == X0 == b0 and p1 == X1 == b1
                            print("      Monte Carlo (2e6) : X(T) ~ %.4f, X(T') ~ %.4f" % (X_mc(adj, 2_000_000), X_mc(new, 2_000_000, 2)))
                    if deg[cur] != 2:
                        break
                    nxt = adj[cur][0] if adj[cur][1] == prev else adj[cur][1]
                    prev, cur = cur, nxt
print("cases printed:", found)
