#!/usr/bin/env python3
"""Independent recomputation of the two integers behind SSQTM >= 38.

Written from the physical puzzle only; it reads nothing from the Lean sources.
Result for a tracked corner next to the anchored one: some class of
half-population 720 * (24!/2) * 24!/4!^6 receives at most
695226333184532642251446996985524031488000 even words of cost <= 36.  The Lean
file Rubik4x4/KernelSSQTM38.lean proves the same integer (`targetVal5103`).
A sticker is (cubie position in {-3,-1,1,3}^3, outward unit normal).  Layers
are turned with integer rotation matrices.  Exact integer arithmetic.
"""
import itertools, sys
from math import factorial
from collections import Counter

L = (-3, -1, 1, 3)
def rot(a, v):                       # right-handed +90 degrees about axis a
    b, c = (a + 1) % 3, (a + 2) % 3
    w = [0, 0, 0]; w[a] = v[a]; w[c] = v[b]; w[b] = -v[c]
    return tuple(w)
units = [tuple(s if i == a else 0 for i in range(3)) for a in range(3) for s in (-1, 1)]
stickers = [(p, n) for p in itertools.product(L, repeat=3) for n in units
            if sum(x * y for x, y in zip(p, n)) == 3]
assert len(stickers) == 96
idx = {s: i for i, s in enumerate(stickers)}
def layer(a, k):                     # sticker at i moves to layer(a,k)[i]
    return tuple(idx[(rot(a, p), rot(a, n))] if p[a] == L[k] else i
                 for i, (p, n) in enumerate(stickers))
T = {(a, k): layer(a, k) for a in range(3) for k in range(4)}
def mul(p, q): return tuple(q[x] for x in p)      # p first, then q
I = tuple(range(96))
def pw(p, n):
    r = I
    for _ in range(n): r = mul(r, p)
    return r
assert all(sorted(t) == list(I) and pw(t, 4) == I for t in T.values())

# Cubie types.
kind = {i: 3 - sum(abs(x) == 1 for x in stickers[i][0]) for i in I}    # 3 corner, 2 wing, 1 centre
assert Counter(kind.values()) == {3: 24, 2: 48, 1: 24}
def sign(perm, items):
    seen, s = set(), 1
    for x in items:
        n = 0
        while x not in seen: seen.add(x); x = perm[x]; n += 1
        if n and n % 2 == 0: s = -s
    return s
corner_pos = [p for p in itertools.product((-3, 3), repeat=3)]
wing_pos = [p for p in itertools.product(L, repeat=3) if sum(abs(x) == 1 for x in p) == 1]
cent = [i for i in I if kind[i] == 1]
assert len(wing_pos) == 24
def cubie_perm(p, poss):
    out = {}
    for q in poss:
        i = next(i for i in I if stickers[i][0] == q); out[q] = stickers[p[i]][0]
    return out
# Wing cubies never flip in place: sticker orbits of a wing pair are disjoint.
def orbit(x, gens):
    o, st = {x}, [x]
    while st:
        y = st.pop()
        for g in gens:
            if g[y] not in o: o.add(g[y]); st.append(g[y])
    return o
w0 = next(i for i in I if kind[i] == 2)
assert len(orbit(w0, T.values())) == 24
print("wing stickers split in two orbits of 24: ok")

sg = {k: (sign(cubie_perm(t, corner_pos), corner_pos), sign(cubie_perm(t, wing_pos), wing_pos), sign(t, cent))
      for k, t in T.items()}
for k in sg: assert sg[k][0] * sg[k][1] == -1 and sg[k][2] == sg[k][0]
print("every single-layer quarter flips sign(corners)*sign(wings), and sign(centres)=sign(corners): ok")

# Axis blocks in the frame of the anchored corner (layer 0 fixed): moves on
# layers 1,2,3, and layer 0 equals the inverse turn of the other three.
gens = [(1,0,0),(0,1,0),(0,0,1),(1,1,1)]
steps = {tuple(s*x % 4 for x in g) for g in gens for s in (1, -1)}
def dists(steps):
    d, fr = {(0,0,0): 0}, [(0,0,0)]
    while fr:
        nx = []
        for u in fr:
            for s in steps:
                v = tuple((x+y) % 4 for x, y in zip(u, s))
                if v not in d: d[v] = d[u] + 1; nx.append(v)
        fr = nx
    return d
D = dists(steps); assert len(D) == 64
print("SSQTM axis-block cost histogram:", sorted(Counter(D.values()).items()))
cnt = Counter((c, u[2]) for u, c in D.items() if c)          # cost, outer-layer power
assert all((sum(u) - c) % 2 == 0 for u, c in D.items())

# Corner quotient: (position of one tracked corner, all orientations of the 7
# free corners).  Anchored corner is (-3,-3,-3).
free = [p for p in corner_pos if p != (-3,-3,-3)]
def cyc(p):                          # the 3 stickers of a corner, clockwise, starting from the axis-0 face
    fs = [i for i in I if stickers[i][0] == p]
    e = [next(i for i in fs if stickers[i][1][a] != 0) for a in range(3)]
    return e if p[0]*p[1]*p[2] > 0 else [e[0], e[2], e[1]]
C = {p: cyc(p) for p in corner_pos}
where = {s: (p, j) for p in corner_pos for j, s in enumerate(C[p])}
outer = [T[(a, 3)] for a in range(3)]
for t in outer:                      # turns act on corners by position map and a twist
    assert all((where[t[C[p][j]]][1] - where[t[C[p][0]]][1] - j) % 3 == 0 for p in free for j in range(3))
fi = {p: i for i, p in enumerate(free)}
act = [([fi[where[t[C[p][0]]][0]] for p in free], [where[t[C[p][0]]][1] for p in free]) for t in outer]
# State = (slot of tracked cubie, twist found in each slot).  Closed under turns.
def move(a, st):
    pos, tw = st; pm, dt = act[a]; n = [0]*7
    for i in range(7): n[pm[i]] = (tw[i] + dt[i]) % 3
    return pm[pos], tuple(n)

for tracked in range(7):
    s0 = (tracked, (0,)*7); states = {s0: 0}; order = [s0]
    for s in order:
        for a in range(3):
            t = move(a, s)
            if t not in states: states[t] = len(order); order.append(t)
    assert len(order) == 5103
    inv = [[0]*5103 for _ in range(3)]
    for i, s in enumerate(order):
        for a in range(3): inv[a][states[move(a, s)]] = i
    if tracked and "--all" not in sys.argv: break
    # e[m][a][q] words of cost m ending on axis a; av = sum over other axes.
    M = 36; pre = [[list(range(5103))] for _ in range(3)]
    for a in range(3):
        for _ in range(3): pre[a].append([inv[a][x] for x in pre[a][-1]])
    delta = [1] + [0]*5102; av = [[delta]*3]; tot = delta[:]
    for m in range(1, M+1):
        E = []
        for a in range(3):
            e = [0]*5103
            for (c, k), n in cnt.items():
                if c <= m:
                    src, pr = av[m-c][a], pre[a][k]
                    e = [x + n*src[pr[q]] for q, x in enumerate(e)]
            E.append(e)
        av.append([[x+y for x, y in zip(E[(a+1)%3], E[(a+2)%3])] for a in range(3)])
        if m % 2 == 0: tot = [t+x+y+z for t, x, y, z in zip(tot, *E)]
    pop = 720 * (factorial(24)//2) * (factorial(24)//factorial(4)**6)
    lo = min(tot); n_ok = sum(t < pop for t in tot)
    print(f"tracked corner {free[tracked]}: min even count <=36 = {lo}")
    print(f"  half-fibre population = {pop}; ratio = {lo/pop:.8f}; classes below population: {n_ok}/5103")
    print("  classes attaining the minimum:", sum(t == lo for t in tot))
    if not tracked:
        ok = lo == 695226333184532642251446996985524031488000 and lo < pop
        print("  equals the integer proved in Lean, and is below the population:", ok)
        if not ok: sys.exit(1)
