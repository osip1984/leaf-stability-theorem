"""Exact arithmetic for the random greedy independent set on trees.

Everything here is exact (Python integers / Fractions).  Notation follows the
paper:

    X(T)   expected size of the random greedy maximal independent set of T
    a_n    X(P_n), the path values
    D(T)   X(T) - a_n            (the gain over the path)
    b(T)   sum_u (deg(u) - 2)^+  (= L(T) - 2 for a tree on >= 2 vertices)
    H(T)   n(1 - a_n) + sum_v sum_{C in T - N[v]} a_{|C|}
    B(T)   n b(T) - sum_v b(T - N[v])

Trees are given by a *level sequence* (a.k.a. layout): the list of depths of
the vertices in preorder, as produced by the Wright-Richmond-Odlyzko-McKay
free-tree generator that ships with NetworkX.
"""
from fractions import Fraction
from functools import lru_cache
from math import comb, factorial

# --------------------------------------------------------------------------
# Path numbers
# --------------------------------------------------------------------------

@lru_cache(maxsize=None)
def a(n):
    """a_n = X(P_n) from the first-vertex recurrence n a_n = n + 2 sum_{j<=n-2} a_j."""
    if n <= 0:
        return Fraction(0)
    return 1 + Fraction(2, n) * sum(a(j) for j in range(0, n - 1))


def a_closed(n):
    """Closed form a_n = sum_{j=1}^n (-2)^(j-1) (n+1-j) / j!."""
    return sum(Fraction((-2) ** (j - 1) * (n + 1 - j), factorial(j)) for j in range(1, n + 1))


# --------------------------------------------------------------------------
# Tree enumeration (level sequences)
# --------------------------------------------------------------------------

def layouts(n):
    """Yield one level sequence per isomorphism class of trees on n vertices."""
    if n == 1:
        yield [0]
        return
    import importlib
    nit = importlib.import_module("networkx.generators.nonisomorphic_trees")
    layout = list(range(n // 2 + 1)) + list(range(1, (n + 1) // 2))
    while layout is not None:
        layout = nit._next_tree(layout)
        if layout is not None:
            yield list(layout)
            layout = nit._next_rooted_tree(layout)


def parents_from_layout(layout):
    """Parent array (root has parent -1) for a preorder level sequence."""
    n = len(layout)
    par = [-1] * n
    last = {}
    for i, lev in enumerate(layout):
        if i:
            par[i] = last[lev - 1]
        last[lev] = i
    return par


def adjacency(par):
    n = len(par)
    adj = [[] for _ in range(n)]
    for v in range(1, n):
        adj[v].append(par[v])
        adj[par[v]].append(v)
    return adj


def canonical(par):
    """Canonical string of the unrooted tree (centre-rooted AHU encoding)."""
    n = len(par)
    adj = adjacency(par)
    deg = [len(x) for x in adj]
    if n <= 2:
        centres = list(range(n))
    else:
        layer = [v for v in range(n) if deg[v] == 1]
        left = n
        d = deg[:]
        while left > 2:
            left -= len(layer)
            nxt = []
            for v in layer:
                for w in adj[v]:
                    d[w] -= 1
                    if d[w] == 1:
                        nxt.append(w)
            layer = nxt
        centres = layer

    def enc(v, p):
        return "(" + "".join(sorted(enc(w, v) for w in adj[v] if w != p)) + ")"

    return min(enc(c, -1) for c in centres)


# --------------------------------------------------------------------------
# Polynomials in the factorial basis:  Q(t) = sum_j q[j] t^j / j!
# --------------------------------------------------------------------------

_BIN = [[comb(k, i) for i in range(k + 1)] for k in range(200)]


def pmul(p, q):
    """Product in the factorial basis: c_k = sum_i C(k,i) p_i q_{k-i}."""
    if len(p) < len(q):
        p, q = q, p
    out = [0] * (len(p) + len(q) - 1)
    for j, qj in enumerate(q):
        if qj:
            for i, pi in enumerate(p):
                if pi:
                    k = i + j
                    out[k] += _BIN[k][i] * pi * qj
    return out


def survive(prod):
    """Q = 1 - int_0^t prod(s) ds in the factorial basis."""
    return [1] + [-c for c in prod]


ONE = [1]


def M_value(par):
    """Return n! * X(T) as an exact integer, via the survival polynomials.

    For a rooted branch R with root r, Q_R(t) is the probability that r has
    not been accepted by time t when vertices arrive at i.i.d. uniform times.
    Q_R = 1 - int_0^t prod_i Q_{R_i}(s) ds over the child branches R_i, and
    P(v accepted) = int_0^1 prod_{branches at v} Q(s) ds.
    """
    n = len(par)
    kids = [[] for _ in range(n)]
    for v in range(1, n):
        kids[par[v]].append(v)
    down = [None] * n      # Q of the branch rooted at v, pointing away from par[v]
    pk = [None] * n        # product of the children's down polynomials
    for v in range(n - 1, -1, -1):
        p = ONE
        for c in kids[v]:
            p = pmul(p, down[c])
        pk[v] = p
        down[v] = survive(p)
    up = [None] * n        # Q of the branch rooted at par[v], pointing away from v
    fact = factorial(n)
    total = 0
    for v in range(n):     # preorder: parents before children
        full = pk[v] if v == 0 else pmul(pk[v], up[v])
        # n! * int_0^1 full = sum_k full_k * n!/(k+1)!
        acc = 0
        f = fact
        for k, c in enumerate(full):
            f //= (k + 1)
            acc += c * f
        total += acc
        ks = kids[v]
        if not ks:
            continue
        base = ONE if v == 0 else up[v]
        if len(ks) == 1:
            up[ks[0]] = survive(base)
        else:
            # prefix / suffix products of the children's polynomials
            m = len(ks)
            pre = [base]
            for c in ks[:-1]:
                pre.append(pmul(pre[-1], down[c]))
            suf = ONE
            for idx in range(m - 1, -1, -1):
                c = ks[idx]
                up[c] = survive(pmul(pre[idx], suf) if suf is not ONE else pre[idx])
                suf = pmul(suf, down[c]) if suf is not ONE else down[c]
    return total


def X_bruteforce(par):
    """X(T) by the first-vertex recurrence on vertex subsets (tiny trees only)."""
    n = len(par)
    adj = adjacency(par)
    closed = [(1 << v) | sum(1 << w for w in adj[v]) for v in range(n)]

    @lru_cache(maxsize=None)
    def go(mask):
        if mask == 0:
            return Fraction(0)
        vs = [v for v in range(n) if mask >> v & 1]
        return 1 + sum(go(mask & ~closed[v]) for v in vs) / len(vs)

    return go((1 << n) - 1)


# --------------------------------------------------------------------------
# The one-step quantities H and B
# --------------------------------------------------------------------------

def degrees_sizes(par):
    n = len(par)
    deg = [0] * n
    size = [1] * n
    for v in range(n - 1, 0, -1):
        size[par[v]] += size[v]
        deg[v] += 1
        deg[par[v]] += 1
    return deg, size


def HB_formula(par):
    """(H, B) from the edge-split formulas (10) and (11) of the paper."""
    n = len(par)
    deg, size = degrees_sizes(par)
    H = n * (1 - a(n))
    for v in range(1, n):
        p = par[v]
        H += (deg[p] - 1) * a(size[v])          # oriented edge (p, v)
        H += (deg[v] - 1) * a(n - size[v])      # oriented edge (v, p)
    adj = adjacency(par)
    B = 0
    for u in range(n):
        if deg[u] >= 3:
            B += (deg[u] + 1) * (deg[u] - 2) + sum(deg[w] - 1 for w in adj[u])
    return H, B


def HB_definition(par):
    """(H, B) straight from the definitions, by deleting closed neighbourhoods."""
    n = len(par)
    adj = adjacency(par)
    deg = [len(x) for x in adj]

    def excess(alive):
        tot = 0
        for u in alive:
            d = sum(1 for w in adj[u] if w in alive)
            tot += max(d - 2, 0)
        return tot

    H = n * (1 - a(n))
    B = n * sum(max(d - 2, 0) for d in deg)
    for v in range(n):
        alive = set(range(n)) - {v} - set(adj[v])
        B -= excess(alive)
        seen = set()
        for s in alive:
            if s in seen:
                continue
            comp = 0
            stack = [s]
            seen.add(s)
            while stack:
                x = stack.pop()
                comp += 1
                for w in adj[x]:
                    if w in alive and w not in seen:
                        seen.add(w)
                        stack.append(w)
            H += a(comp)
    return H, B


def leaves(par):
    deg, _ = degrees_sizes(par)
    return sum(1 for d in deg if d == 1) if len(par) > 1 else 0
