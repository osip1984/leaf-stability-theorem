"""Is the functional nu(T) = sum_v sum_{C in T-N[v]} a_|C| (equivalently H(T)) strictly increasing
under every proper KC-transformation?  Exhaustive check for small orders."""
import sys
import greedy as G
from kc import relabel

NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 13
for n in range(4, NMAX + 1):
    moves = bad = 0
    best = None
    for lay in G.layouts(n):
        par = G.parents_from_layout(lay); adj = G.adjacency(par); deg = [len(a) for a in adj]
        H0 = G.HB_formula(par)[0]
        for xv in range(n):
            if deg[xv] < 2: continue
            for w in adj[xv]:
                prev, cur = xv, w
                while True:
                    y, z = cur, prev
                    if deg[y] >= 2 and xv < y:
                        new = [list(a) for a in adj]
                        for v in adj[y]:
                            if v != z:
                                new[y].remove(v); new[v].remove(y); new[xv].append(v); new[v].append(xv)
                        d = G.HB_formula(relabel(new))[0] - H0
                        moves += 1
                        if d <= 0: bad += 1
                        if best is None or d < best: best = d
                    if deg[cur] != 2: break
                    nxt = adj[cur][0] if adj[cur][1] == prev else adj[cur][1]
                    prev, cur = cur, nxt
    print("n=%2d  proper KC moves=%6d  moves with nu not increasing=%d  smallest increase of nu=%s (%.6f)" % (n, moves, bad, best, float(best)), flush=True)
