from fractions import Fraction as F
from math import factorial
import greedy as G
from census import describe
from kc import relabel

def describe_adj(adj):
    par = relabel(adj)
    # describe() wants a layout; rebuild a level sequence by DFS preorder
    n = len(par); kids = [[] for _ in range(n)]
    for v in range(1, n): kids[par[v]].append(v)
    lay = []
    def dfs(v, d):
        lay.append(d)
        for c in kids[v]: dfs(c, d + 1)
    dfs(0, 0)
    return describe(lay)

for n in (9, 10):
    for lay in G.layouts(n):
        par = G.parents_from_layout(lay); adj = G.adjacency(par); deg = [len(a) for a in adj]
        M0 = G.M_value(par)
        for x in range(n):
            if deg[x] < 2: continue
            for w in adj[x]:
                prev, cur = x, w
                while True:
                    y, z = cur, prev
                    if deg[y] >= 2 and x < y:
                        new = [list(a) for a in adj]
                        for v in adj[y]:
                            if v != z:
                                new[y].remove(v); new[v].remove(y); new[x].append(v); new[v].append(x)
                        M1 = G.M_value(relabel(new))
                        if M1 <= M0:
                            print("n=%d  %s  --KC-->  %s   X: %s -> %s  (change %s)" % (
                                n, describe(lay), describe_adj(new), F(M0, factorial(n)), F(M1, factorial(n)), F(M1 - M0, factorial(n))))
                    if deg[cur] != 2: break
                    nxt = adj[cur][0] if adj[cur][1] == prev else adj[cur][1]
                    prev, cur = cur, nxt
