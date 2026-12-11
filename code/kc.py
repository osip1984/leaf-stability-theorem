"""Exhaustive test of monotonicity of X under proper KC-transformations
(generalised tree shifts): for every tree T on n vertices and every pair x, y of
non-leaf vertices joined by a bare path, compare X(KC(T, x, y)) with X(T).

    python kc.py --max-n 16 --procs 30
"""
import argparse, json
from fractions import Fraction
from math import factorial
from multiprocessing import Pool
import greedy as G
from census import describe, batches


def relabel(adj):
    """Parent array with parents before children, from adjacency lists."""
    n = len(adj)
    order, par_old = [0], {0: -1}
    for v in order:
        for w in adj[v]:
            if w not in par_old:
                par_old[w] = v
                order.append(w)
    idx = {v: i for i, v in enumerate(order)}
    return [-1 if par_old[v] < 0 else idx[par_old[v]] for v in order]


def work(batch):
    n = len(batch[0])
    best = None      # (delta M, layout, x, y)
    moves = nonpos = zero = 0
    for lay in batch:
        par = G.parents_from_layout(lay)
        adj = G.adjacency(par)
        deg = [len(a) for a in adj]
        M0 = G.M_value(par)
        for x in range(n):
            if deg[x] < 2:
                continue
            for w in adj[x]:
                prev, cur = x, w
                while True:
                    y, z = cur, prev
                    if deg[y] >= 2 and x < y:          # unordered pair, both non-leaves
                        new = [list(a) for a in adj]
                        for v in adj[y]:
                            if v != z:
                                new[y].remove(v); new[v].remove(y)
                                new[x].append(v); new[v].append(x)
                        M1 = G.M_value(relabel(new))
                        moves += 1
                        d = M1 - M0
                        if d < 0:
                            nonpos += 1
                        if d == 0:
                            zero += 1
                        if best is None or d < best[0]:
                            best = (d, lay, x, y)
                    if deg[cur] != 2:
                        break
                    nxt = adj[cur][0] if adj[cur][1] == prev else adj[cur][1]
                    prev, cur = cur, nxt
    return moves, nonpos, zero, best


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--max-n", type=int, default=14)
    ap.add_argument("--procs", type=int, default=1)
    ap.add_argument("--out", default="kc.json")
    args = ap.parse_args()
    pool = Pool(args.procs) if args.procs > 1 else None
    out = []
    for n in range(4, args.max_n + 1):
        moves = nonpos = zero = 0
        best = None
        it = pool.imap_unordered(work, batches(n, 500)) if pool else map(work, batches(n, 500))
        for m, z, z0, b in it:
            moves += m; nonpos += z; zero += z0
            if b is not None and (best is None or b[0] < best[0]):
                best = b
        d = Fraction(best[0], factorial(n))
        rec = {"n": n, "proper_moves": moves, "decreasing": nonpos, "unchanged": zero, "min_increase": str(d),
               "min_increase_float": float(d), "from": describe(best[1]), "x": best[2], "y": best[3]}
        out.append(rec)
        print(rec, flush=True)
        json.dump(out, open(args.out, "w"), indent=1)
