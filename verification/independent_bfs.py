#!/usr/bin/env python3
"""Small-depth position counts from an independent cube model (integer rotation of
sticker coordinates), up to rotation of the whole cube.  Standard library + numpy."""
import itertools, numpy as np, sys
L = (-3, -1, 1, 3)
def rot(a, v):
    b, c = (a + 1) % 3, (a + 2) % 3; w = [0]*3; w[a] = v[a]; w[c] = v[b]; w[b] = -v[c]; return tuple(w)
U = [tuple(s if i == a else 0 for i in range(3)) for a in range(3) for s in (-1, 1)]
st = [(p, n) for p in itertools.product(L, repeat=3) for n in U if sum(x*y for x, y in zip(p, n)) == 3]
ix = {s: i for i, s in enumerate(st)}
def turn(a, ks): return np.array([ix[(rot(a, p), rot(a, n))] if p[a] in ks else i for i, (p, n) in enumerate(st)])
T = [turn(a, (k,)) for a in range(3) for k in L]
W = [turn(a, L) for a in range(3)]
rots = {tuple(range(96)): np.arange(96)}; todo = list(rots.values())
while todo:
    r = todo.pop()
    for w in W:
        n = r[w]
        if tuple(n) not in rots: rots[tuple(n)] = n; todo.append(n)
R = np.array(list(rots.values())); assert len(R) == 24
home = np.array([U.index(n) for _, n in st], dtype=np.uint8)
c0 = [i for i, (p, n) in enumerate(st) if p == (-3, -3, -3)]           # the anchor cubie's stickers
def canon(X):                                       # rotate so the anchor cubie is home (unique rotation)
    out = np.empty_like(X); done = np.zeros(len(X), bool)
    for r in R:
        Y = X[:, r]; ok = (Y[:, c0] == home[c0]).all(axis=1)
        assert not (ok & done).any(); out[ok] = Y[ok]; done |= ok
    assert done.all(); return out
def layers(moves, depth):
    f = home[None, :]; seen = {f[0].tobytes()}; res = [1]
    for _ in range(depth):
        nx = []
        for m in moves:
            for y in canon(f[:, m]):
                b = y.tobytes()
                if b not in seen: seen.add(b); nx.append(y)
        f = np.array(nx); res.append(len(f))
    return res
q = T + [t[t][t] for t in T]; h = q + [t[t] for t in T]
a, b = layers(q, 4), layers(h, 3)
print("quarter turns only:", a)
print("half turns cost 1: ", b, "(published: 1, 36, 999, 27186)")
sys.exit(0 if b == [1, 36, 999, 27186] and a == [1, 24, 450, 8328, 154035] else 1)
