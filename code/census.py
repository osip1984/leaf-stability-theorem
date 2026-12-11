"""Exact exhaustive census of trees of a given order.

For every tree T on n vertices (one per isomorphism class) this computes, in
exact integer arithmetic,

    * M(T) = n! X(T)              and the gain D(T) = X(T) - a_n,
    * the main inequality          105 D(T) >= 2 (L(T) - 2),
    * the one-step inequality      105 H(T) >= 2 B(T),

and records the extremal trees.  Usage:

    python census.py --min-n 2 --max-n 20 --procs 30 --out census.json
"""
import argparse, json, sys, time
from fractions import Fraction
from math import factorial
from multiprocessing import Pool

import greedy as G


def work(batch):
    n = len(batch[0])
    fn = factorial(n)
    A = [int(G.a(s) * fn) for s in range(n + 1)]       # n! a_s is an integer for s <= n
    Mp = A[n]                                          # n! a_n
    res = {
        "count": 0, "paths": 0,
        "viol_main": 0, "eq_main": [],
        "viol_step": 0, "eq_step": [],
        "byL": {},                 # L -> [min M, count at min, layout]
        "minHB": None,             # [Hnum, B, layout] minimising H/B over nonpaths (H scaled by n!)
    }
    for lay in batch:
        par = G.parents_from_layout(lay)
        deg, size = G.degrees_sizes(par)
        L = sum(1 for d in deg if d == 1)
        res["count"] += 1
        M = G.M_value(par)
        if L == 2:
            res["paths"] += 1
            assert M == Mp, "path value mismatch"
            continue
        # main inequality: 105 (M - Mp) >= 2 n! (L - 2)
        lhs, rhs = 105 * (M - Mp), 2 * fn * (L - 2)
        if lhs < rhs:
            res["viol_main"] += 1
        elif lhs == rhs:
            res["eq_main"].append(lay)
        cur = res["byL"].get(L)
        if cur is None or M < cur[0]:
            res["byL"][L] = [M, 1, lay]
        elif M == cur[0]:
            cur[1] += 1
        # one-step inequality, scaled by n!
        Hn = n * (fn - A[n])
        adj = G.adjacency(par)
        for v in range(1, n):
            p = par[v]
            Hn += (deg[p] - 1) * A[size[v]] + (deg[v] - 1) * A[n - size[v]]
        B = 0
        for u in range(n):
            if deg[u] >= 3:
                B += (deg[u] + 1) * (deg[u] - 2) + sum(deg[w] - 1 for w in adj[u])
        if 105 * Hn < 2 * B * fn:
            res["viol_step"] += 1
        elif 105 * Hn == 2 * B * fn:
            res["eq_step"].append(lay)
        cur = res["minHB"]
        if cur is None or Hn * cur[1] < cur[0] * B:
            res["minHB"] = [Hn, B, lay]
    return res


def merge(tot, r):
    for k in ("count", "paths", "viol_main", "viol_step"):
        tot[k] += r[k]
    tot["eq_main"] += r["eq_main"]
    tot["eq_step"] += r["eq_step"]
    for L, (M, c, lay) in r["byL"].items():
        cur = tot["byL"].get(L)
        if cur is None or M < cur[0]:
            tot["byL"][L] = [M, c, lay]
        elif M == cur[0]:
            cur[1] += c
    if r["minHB"] is not None:
        cur = tot["minHB"]
        if cur is None or r["minHB"][0] * cur[1] < cur[0] * r["minHB"][1]:
            tot["minHB"] = r["minHB"]


def batches(n, size):
    buf = []
    for lay in G.layouts(n):
        buf.append(lay)
        if len(buf) == size:
            yield buf
            buf = []
    if buf:
        yield buf


def describe(lay):
    """Human-readable shape: spider leg lengths, or branch vertices with their pendant legs."""
    par = G.parents_from_layout(lay)
    n = len(par)
    adj = G.adjacency(par)
    deg = [len(x) for x in adj]
    branch = [v for v in range(n) if deg[v] >= 3]
    if not branch:
        return "path P_%d" % n

    def walk(u, w):                    # follow the thread from u through w; return (length, endpoint)
        length, prev, cur = 1, u, w
        while deg[cur] == 2:
            nxt = adj[cur][0] if adj[cur][1] == prev else adj[cur][1]
            prev, cur = cur, nxt
            length += 1
        return length, cur

    if len(branch) == 1:
        legs = sorted(walk(branch[0], w)[0] for w in adj[branch[0]])
        return "spider(" + ",".join(map(str, legs)) + ")"
    parts = []
    for u in branch:
        legs, links = [], []
        for w in adj[u]:
            length, end = walk(u, w)
            (legs if deg[end] == 1 else links).append(length)
        parts.append("deg%d[legs %s; links %s]" % (deg[u], sorted(legs), sorted(links)))
    return " + ".join(sorted(parts))


def run(n, pool, bsize):
    t0 = time.time()
    tot = {"count": 0, "paths": 0, "viol_main": 0, "eq_main": [], "viol_step": 0, "eq_step": [],
           "byL": {}, "minHB": None}
    it = pool.imap_unordered(work, batches(n, bsize)) if pool else map(work, batches(n, bsize))
    for r in it:
        merge(tot, r)
    fn = factorial(n)
    an = G.a(n)
    out = {"n": n, "trees": tot["count"], "paths": tot["paths"],
           "violations_main": tot["viol_main"], "violations_one_step": tot["viol_step"],
           "equality_main": [describe(l) for l in tot["eq_main"]],
           "equality_one_step": [describe(l) for l in tot["eq_step"]],
           "seconds": None}
    if tot["byL"]:
        # r_n : minimum normalised gain
        best = min(((Fraction(M, fn) - an) / (L - 2), L, c, lay) for L, (M, c, lay) in tot["byL"].items())
        out["r_n"] = str(best[0]); out["r_n_float"] = float(best[0])
        out["r_n_L"] = best[1]; out["r_n_ties"] = best[2]; out["r_n_tree"] = describe(best[3])
        out["r_n_layout"] = best[3]
        # g_n : minimum gain (the "second smallest" value of X)
        gb = min((Fraction(M, fn) - an, L, c, lay) for L, (M, c, lay) in tot["byL"].items())
        out["g_n"] = str(gb[0]); out["g_n_float"] = float(gb[0])
        out["g_n_L"] = gb[1]; out["g_n_ties"] = gb[2]; out["g_n_tree"] = describe(gb[3])
        # minimum gain for each leaf count
        out["min_gain_by_L"] = {str(L): [str(Fraction(M, fn) - an), float(Fraction(M, fn) - an), c, describe(lay)]
                                for L, (M, c, lay) in sorted(tot["byL"].items())}
        Hn, B, lay = tot["minHB"]
        q = Fraction(Hn, fn) / B
        out["min_H_over_B"] = str(q); out["min_H_over_B_float"] = float(q); out["min_H_over_B_tree"] = describe(lay)
    out["seconds"] = round(time.time() - t0, 1)
    return out


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--min-n", type=int, default=2)
    ap.add_argument("--max-n", type=int, default=17)
    ap.add_argument("--procs", type=int, default=1)
    ap.add_argument("--batch", type=int, default=2000)
    ap.add_argument("--out", default="census.json")
    args = ap.parse_args()
    pool = Pool(args.procs) if args.procs > 1 else None
    results = []
    for n in range(args.min_n, args.max_n + 1):
        r = run(n, pool, args.batch)
        results.append(r)
        print(n, r["trees"], r.get("r_n"), "%.8f" % r.get("r_n_float", float("nan")), "L=%s" % r.get("r_n_L"),
              r.get("r_n_tree"), "| g_n=%.8f %s" % (r.get("g_n_float", float("nan")), r.get("g_n_tree")),
              "| H/B=%.8f %s" % (r.get("min_H_over_B_float", float("nan")), r.get("min_H_over_B_tree")),
              "| viol", r["violations_main"], r["violations_one_step"], "| eq", r["equality_main"], r["equality_one_step"],
              "| %ss" % r["seconds"], flush=True)
        with open(args.out, "w") as f:
            json.dump(results, f, indent=1)
    if pool:
        pool.close()
