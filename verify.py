#!/usr/bin/env python3
"""Finite examples and counterchecks for Sections 2-8 of the paper.

Requires Python 3.8+ and only the standard library.
Run python3 verify.py, or add --show to print sparse units and conjugators.
Group basis numbers are indices in the sorted element lists (identity first).
"""
import sys
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import gcd, factorial
from random import Random


def check(test, label):
    if not test:
        raise AssertionError(label)


def collect(pairs):
    out = defaultdict(int)
    for i, a in pairs:
        out[i] += a
    return {i: a for i, a in out.items() if a}


def add(*vs):
    return collect(item for v in vs for item in v.items())


def scale(k, v):
    return {i: k*a for i, a in v.items() if k*a}


def unit(i):
    return {i: 1}


def apply(v, f):
    return collect((j, a*b) for i, a in v.items() for j, b in f(i).items())


def rank_mod(columns, p):
    """Sparse column elimination over the prime field."""
    piv = {}
    for col in columns:
        v = {i: a % p for i, a in col.items() if a % p}
        while v:
            i = min(v)
            if i not in piv:
                c = pow(v[i], -1, p)
                piv[i] = {j: x*c % p for j, x in v.items()}
                break
            a = v[i]
            for j, b in piv[i].items():
                x = (v.get(j, 0)-a*b) % p
                if x:
                    v[j] = x
                else:
                    v.pop(j, None)
    return len(piv)


def parity(seq):
    return (-1)**sum(x > y for x, y in combinations(seq, 2))


# Truncated exterior complexes. A simplex is a sorted tuple of vertices.
# Total tensor chains are tuples of simplices, one per factor.
def bd(s):
    return {s[:i]+s[i+1:]: (-1)**i for i in range(len(s))}


def tens(x, y):
    return {a+b: c*d for a, c in x.items() for b, d in y.items()}


def degree(x):
    return sum(map(len, x))


def diff(x):
    return collect((x[:i]+(y,)+x[i+1:], a*(-1)**degree(x[:i]))
                   for i, s in enumerate(x) for y, a in bd(s).items())


def basis(sizes):
    return product(*[[c for r in range(p) for c in combinations(range(p), r)]
                     for p in sizes])


def top(sizes):
    v = unit(())
    for p in sizes:
        v = tens(v, {(s,): k for s, k in bd(tuple(range(p))).items()})
    return v


def bot(sizes):
    return ((),)*len(sizes)


def splice(A, B):
    """One splice differential, including B_1 -> A_top in the A sector."""
    z, w = top(A), top(B)
    check(degree(next(iter(z))) % 2 == degree(next(iter(w))) % 2 == 0, "even")
    check(not apply(z, diff) and not apply(w, diff), "cycles")

    def embedding(key):
        sector, x = key
        if sector == 0:
            return tens(unit(x), unit(bot(B)))  # m tensor 1
        return tens(z, unit(x))                 # z_A tensor b

    def differential(key):
        sector, x = key
        if sector and degree(x) == 1:
            eps = diff(x)[bot(B)]
            return {(0, y): eps*a for y, a in z.items()}
        return {(sector, y): a for y, a in diff(x).items()}

    seams = count = 0
    for i, sizes in enumerate((A, B)):
        for x in basis(sizes):
            if i and degree(x) == 0:
                continue
            key = i, x
            check(apply(embedding(key), diff) == apply(differential(key), embedding),
                  ("splice", A, B, key))
            check(not apply(differential(key), differential), "splice square")
            seams += int(i and degree(x) == 1)
            count += 1
    check(apply({(1, x): a for x, a in w.items()}, embedding) == top(A+B),
          "splice top")
    check(seams == sum(B), "all joining differentials")
    # Negative control on equal factors: the swapped first sector breaks the join.
    if A == B:
        bad = tens(unit(bot(A)), z)
        check(apply(embedding((1, ((0,),)+bot(B[1:]))), diff) != bad, "swapped sector")
    return count, seams


def signed_action(x, p, perm, rot):
    out = [None]*len(x)
    sign = (-1)**sum(len(x[i])*len(x[j]) for i, j in combinations(range(len(x)), 2)
                     if perm[i] > perm[j])
    for i, s in enumerate(x):
        y = tuple((v+rot[i]) % p for v in s)
        sign *= parity(y)
        out[perm[i]] = tuple(sorted(y))
    return {tuple(out): sign}


def chain_tests():
    parts = [((2, 2), (3,)), ((3,), (5,)), ((5,), (3, 3)), ((7,), (3,)),
             ((2, 2), (2, 2)), ((3,), (3,)), ((5,), (5,)), ((7,), (7,))]
    counts = tuple(map(sum, zip(*(splice(a, b) for a, b in parts))))
    checks = 0
    for p in (2, 3, 5, 7):
        def cone(s):
            return {} if 0 in s else unit((0,)+s)
        for r in range(p+1):
            for s in combinations(range(p), r):
                check(add(apply(cone(s), bd), apply(bd(s), cone)) == unit(s),
                      "untruncated contraction")
        if p == 2:
            check(apply(top((2,)), lambda x: signed_action(x, 2, [0], [1]))
                  == scale(-1, top((2,))), "sign before squaring")
        k = {2: 6, 3: 4, 5: 2, 7: 2}[p]
        sizes = (p,)*k
        ident = list(range(k))
        swap = [1, 0, 2, 4, 3, 5] if p == 2 else [1, 0]+list(range(2, k))
        def rotation(x):
            return signed_action(x, p, ident, [1]*k)
        def switch(x):
            return signed_action(x, p, swap, [0]*k)
        z = top(sizes)
        check(apply(z, rotation) == apply(z, switch) == z, "invariant top")
        for x in basis(sizes):
            checks += 1
            dx = diff(x)
            check(not apply(dx, diff), "tensor square-zero")
            for f in (rotation, switch):
                check(apply(dx, f) == apply(f(x), diff), "signed action")
            if degree(x):
                v = unit(x)
                for j in range(1, p+1):
                    v = apply(v, rotation)
                    check((x in v) == (j == p), "free orbit")
                check(v == unit(x), "signed period")
    print("Exterior complex basis checks", checks, "| splice basis, joins", counts)


def perm_mult(x, y):
    return tuple(x[j] for j in y)


def generated(one, gens, mul):
    seen, todo = {one}, [one]
    while todo:
        x = todo.pop()
        for y in gens:
            z = mul(x, y)
            if z not in seen:
                todo.append(z)
                seen.add(z)
    return seen


class Group:
    def __init__(self, name, items, size, mul=perm_mult, identity=None):
        self.name, self.n = name, size
        self.items = sorted(items)
        if identity is not None:
            self.items.remove(identity)
            self.items.insert(0, identity)
        ids = {x: i for i, x in enumerate(self.items)}
        check(len(ids) == len(self.items) == size, name)
        self.all = range(size)
        self.m = [[ids[mul(x, y)] for y in self.items] for x in self.items]
        check(self.m[0] == list(self.all) and all(row[0] == i for i, row in enumerate(self.m)),
              "identity")
        self.inv = [row.index(0) for row in self.m]
        self.o = []
        for x in self.all:
            y, d = x, 1
            while y:
                y, d = self.m[y][x], d+1
                check(d <= size, "finite order")
            self.o.append(d)
        self.cl = [None]*size
        self.classes = {}
        for x in self.all:
            if self.cl[x] is None:
                S = {self.conj(h, x) for h in self.all}
                self.classes[x] = S
                for y in S:
                    check(self.cl[y] is None and self.o[y] == self.o[x], "classes")
                    self.cl[y] = x
                check(len(S)*len(self.cent(x)) == size, "orbit-stabilizer")

    def pow(self, x, j):
        y = 0
        for _ in range(j % self.o[x]):
            y = self.m[y][x]
        return y

    def conj(self, h, x):
        return self.m[self.m[h][x]][self.inv[h]]

    def cent(self, x):
        return [h for h in self.all if self.m[x][h] == self.m[h][x]]

    def left(self, x, v):
        return {self.m[x][i]: a for i, a in v.items()}

    def prod(self, v, w):
        return collect((self.m[i][j], a*b) for i, a in v.items() for j, b in w.items())

    def powers(self, u, n):
        v, result = unit(0), []
        for j in range(n):
            check(j == 0 or v != unit(0), "smaller order")
            result.append(v)
            v = self.prod(v, u)
        check(v == unit(0) and sum(u.values()) == 1, "order and normalization")
        return result

    def eps(self, u):
        return {x: sum(u.get(h, 0) for h in S) for x, S in self.classes.items()}

    def trace(self, s, u):
        # Count actual diagonal entries shb=h without using an inverse class.
        return sum(a for h in self.all for b, a in u.items() if self.m[self.m[s][h]][b] == h)

    def reps(self, H, K):
        unseen, reps = set(H), []
        while unseen:
            h = min(unseen)
            orbit = {self.m[h][x] for x in K}
            check(orbit <= unseen, "coset partition")
            unseen -= orbit
            reps.append(h)
        return reps


def groups():
    for n in (4, 5, 6):
        P = list(permutations(range(n)))
        if n != 6:
            yield Group("A%d" % n, (x for x in P if parity(x) == 1), factorial(n)//2)
        yield Group("S%d" % n, P, factorial(n))
    # Projective action of SL(2,7), with infinity encoded as 7.
    psl = set()
    for a, b, c, d in product(range(7), repeat=4):
        if (a*d-b*c) % 7 != 1:
            continue
        image = []
        for x in range(8):
            y, z = (a*x+b, c*x+d) if x < 7 else (a, c)
            image.append(y*pow(z, -1, 7) % 7 if z % 7 else 7)
        psl.add(tuple(image))
    yield Group("PSL(2,7)", psl, 168)
    yield Group("D8", generated((0, 1, 2, 3), [(1, 2, 3, 0), (0, 3, 2, 1)], perm_mult), 8)

    def quaternion(x, y):
        # (-1)^s i^a j^b
        s, a, b = x
        t, c, d = y
        return (s+t+b*c+a*c+b*d) % 2, a ^ c, b ^ d

    yield Group("Q8", product(range(2), repeat=3), 8, quaternion)
    yield Group("C2^2xC3", product(range(2), range(2), range(3)), 12,
                lambda x, y: (x[0] ^ y[0], x[1] ^ y[1], (x[2]+y[2]) % 3))

    def inversion(x, y):
        h = (-1)**x[2]
        return ((x[0]+h*y[0]) % 3, (x[1]+h*y[1]) % 3, x[2] ^ y[2])

    yield Group("C3^2:C2", product(range(3), range(3), range(2)), 18, inversion)
    A = [x for x in permutations(range(4)) if parity(x) == 1]
    yield Group("A4xC3", product(A, range(3)), 36,
                lambda x, y: (perm_mult(x[0], y[0]), (x[1]+y[1]) % 3))


ONE = unit(0)
stats = Counter()


def norm_rank(G, g, powers, p):
    """Rank of the actual mod-p norm on all columns of the group basis."""
    def column(h):
        return collect((G.m[G.m[G.pow(g, j)][h]][x], a)
                       for j, w in enumerate(powers) for x, a in w.items())
    return rank_mod((column(h) for h in G.all), p)


def integral_sample(G, a):
    """Bicyclic conjugator 1+b with b^2=0."""
    for r in G.all:
        if G.o[r] != 2:
            continue
        for h in G.all:
            b = G.prod(add(unit(h), scale(-1, unit(G.m[r][h]))), add(ONE, unit(r)))
            if b and G.prod(b, unit(a)) != G.left(a, b):
                X, Y = add(ONE, b), add(ONE, scale(-1, b))
                check(not G.prod(b, b), "square zero")
                u = G.prod(G.prod(X, unit(a)), Y)
                if len(u) > 1:
                    return u, X, Y, [0], "integral"
    return None


def nonintegral_sample(G, a):
    """Use a normal Hall subgroup K in a copy of S3 or A4."""
    p = G.o[a]
    if p not in (2, 3):
        return None
    for h in G.all:
        if G.o[h] != (3 if p == 2 else 2) or G.conj(a, h) == h:
            continue
        K = sorted(generated(0, [G.conj(G.pow(a, i), h) for i in range(p)],
                             lambda x, y: G.m[x][y]))
        if len(K) != p+1 or (p == 3 and any(G.o[x] != 2 for x in K if x)):
            continue
        check({G.conj(a, k) for k in K} == set(K), "normalization")
        # V. Bovdi, Oberwolfach Report 55/2007, Problem 4, p. 3231:
        # u = a + (a - 1) h N, where N = 1 + a + ... + a^(p - 1).
        N = {G.pow(a, i): 1 for i in range(p)}
        v = G.left(h, N)
        u = add(unit(a), G.left(a, v), scale(-1, v))
        z = add(scale(F(1, p), G.prod(N, v)), scale(-1, v))
        X, Y = add(ONE, z), add(ONE, scale(-1, z))
        check(len(u) > 1 and not G.prod(z, z), "rational shear")
        return u, X, Y, K, "obstructed"
    return None


def check_powers(G, a, sample):
    u, X, Y, K, mode = sample
    n = G.o[a]
    check(all(type(c) is int for c in u.values()), "integral coefficients")
    powers = G.powers(u, n)
    check(G.prod(X, Y) == G.prod(Y, X) == ONE, "explicit inverse")
    check(G.prod(u, X) == G.prod(X, unit(a)), "uX=Xa")
    for j, w in enumerate(powers):
        b = G.pow(a, j)
        check(G.prod(w, X) == G.prod(X, unit(b)), "power intertwiner")
        eps = G.eps(w)
        check(eps == {c: int(c == G.cl[b]) for c in G.classes}, "all classes")
        for s in G.classes:
            tr = G.trace(s, w)
            check(tr == len(G.cent(s))*eps[G.cl[G.inv[s]]], "inverse-class trace")
            stats["direct traces"] += 1
        for x in (2, 3, 5, 7):
            push = collect((G.cl[G.pow(c, x)], z) for c, z in eps.items())
            actual = G.eps(powers[j*x % n])
            check(all((actual[c]-push.get(c, 0)) % x == 0 for c in actual), "rotation")
        stats["class values"] += len(eps)
    if mode == "obstructed":
        rank = norm_rank(G, 0, powers, n)
        check(rank*n < G.n, "must obstruct every integral conjugator")
        stats["defect p=%d" % n] += 1
        # A basis element of order n acts in free orbits and has norm rank |G|/n.
        check(norm_rank(G, 0, [unit(G.pow(a, j)) for j in range(n)], n)*n == G.n,
              "regular norm rank")
    if "--show" in sys.argv and mode != "basis":
        def show(v):
            return " ".join("%s*[%d]" % (c, i) for i, c in sorted(v.items()))
        print(G.name, "a=[%d]" % a, mode, "u =", show(u), "X =", show(X), "X^-1 =", show(Y))
    stats[mode] += 1
    return powers


def orbits(points, actions):
    todo, out = set(points), []
    while todo:
        b = min(todo)
        orb = {f(b) for f in actions}
        check(orb <= todo, "orbit sum")
        todo -= orb
        out.append(sorted(orb))
    return out


def scalar(v, basis_v):
    """Coordinates in the fixed module of rank zero or one."""
    if not basis_v:
        check(not v, "in zero module")
        return 0
    k = min(basis_v)
    s = F(v.get(k, 0), basis_v[k])
    check(v == scale(s, basis_v), "fixed generator")
    return s


def kernel_basis(matrix, cols, p):
    """Row-reduce over Z_(p) with unit pivots. All test cases split there."""
    A = [list(map(F, row)) for row in matrix]
    piv = []
    for j in range(cols):
        good = next((r for r in range(len(piv), len(A)) if A[r][j].numerator % p), None)
        if good is None:
            continue
        k = len(piv)
        A[k], A[good] = A[good], A[k]
        A[k] = [x/A[k][j] for x in A[k]]
        for i in range(len(A)):
            if i != k:
                A[i] = [x-A[i][j]*y for x, y in zip(A[i], A[k])]
        piv.append(j)
    check(not any(any(row) for row in A[len(piv):]), "unit pivots suffice")
    B = []
    for j in range(cols):
        if j not in piv:
            b = [F(int(i == j)) for i in range(cols)]
            for r, i in enumerate(piv):
                b[i] = -A[r][j]
            check(all(x.denominator % p for x in b) and
                  all(sum(x*y for x, y in zip(row, b)) == 0 for row in matrix), "kernel")
            B.append(b)
    return B


def free_factorization(G, g, y, h, D, inclusion, project, p):
    """Decompose the actual block map into free matrix-unit orbit sums.

    Source coordinates are transported C coordinates. Each free orbit
    sum of matrix units k E_ij k^-1 factors through R[D x T].
    """
    entries = {}
    for c, w in inclusion.items():
        j = G.conj(h, c)
        for i, b in project(G.left(h, w)).items():
            entries[i, j] = b
    while entries:
        (i, j), b = next(iter(entries.items()))
        orbit = {(G.m[G.m[d][i]][G.pow(g, -l)], G.m[G.m[d][j]][G.pow(y, -l)])
                 for d in D for l in range(p)}
        check(len(orbit) == len(D)*p, "free matrix-unit orbit")
        check(b.denominator % p, "integral factorization")
        for k in orbit:
            check(entries.pop(k, 0) == b, "actual equivariant block")
        stats["free orbit sums"] += 1


def transfers(G, g, C, v, project, L, p, inclusion):
    """Equation (10) on the generator, including the actual off-diagonal terms."""
    todo = set(G.all)
    total = 0
    while todo:
        h = min(todo)
        y = G.conj(h, g)
        D = sorted(set(C).intersection(G.cent(y)))
        reps = G.reps(C, D)
        expanded = [G.m[G.m[b][h]][d] for b in reps for d in C]
        whole = {G.m[G.m[b][h]][d] for b in C for d in C}
        check(len(expanded) == len(whole) and set(expanded) == whole <= todo, "double coset")
        todo -= whole
        z = project(G.left(h, v))
        check(all(G.left(d, z) == z for d in D), "intermediate D invariants")
        tr = add(*(G.left(b, z) for b in reps))
        literal = project(add(*(G.left(G.m[b][h], v) for b in reps)))
        check(tr == literal, "transfer indexes")
        k = scalar(tr, L)
        if h == 0:
            check(k == int(bool(L)), "identity term")
        else:
            check(y != g and k.numerator % p == 0 and k.denominator % p,
                  "stable off-diagonal")
            free_factorization(G, g, y, h, D, inclusion, project, p)
            stats["commuting" if y in C else "noncommuting"] += 1
            if k:
                stats["nonzero off"] += 1
                if len(D) % p == 0:
                    stats["singular D nonzero"] += 1
        total += k
    return total


def fixed_line(G, F0, a, sample, powers, g):
    """Construct an actual equivariant split summand, then certify the complement.

    For K=1 work in integral coordinates m -> mX. For K!=1 stay in the
    original coordinates and project to the sums of the right K-orbits.
    No rational conjugator with a p-denominator is used to split the lattice.
    """
    u, X, Y, K, mode = sample
    p, C = G.o[a], G.cent(g)
    check(len(K) % p, "p-integral projection")
    U, V = (X, Y) if mode == "integral" else (ONE, ONE)
    N = {h: 1 for h in K}
    check(G.prod(G.prod(u, U), N) == G.prod(G.prod(U, unit(a)), N),
          "action after projection")
    check(G.prod(G.prod(N, V), u) == G.prod(G.prod(unit(a), N), V),
          "action on inclusion")
    blocks = [tuple(sorted(G.m[x][k] for k in K)) for x in G.reps(G.all, K)]
    label = {x: i for i, B in enumerate(blocks) for x in B}
    def image(i, c=0, j=0):
        return label[G.m[G.m[c][blocks[i][0]]][G.pow(a, j)]]
    def vector(i):
        return G.prod({x: 1 for x in blocks[i]}, V)
    # Multiplication by the Q norm on a moved block gives a graph shear.
    fixed = [i for i in range(len(blocks)) if image(i, g, 1) == i]
    check(len(fixed) in (0, len(C)), "zero or regular C orbit in this model")
    if fixed:
        first = fixed[0]
        orbit = {image(first, c): c for c in C}
        check(set(orbit) == set(fixed) and len(orbit) == len(C), "regular C basis")
        z = vector(first)
        moved = next((i for i in range(len(blocks)) if i not in orbit), None)
        if moved is not None:
            z = add(z, *(vector(image(moved, G.pow(g, j), j)) for j in range(p)))
        inclusion = {c: G.left(c, z) for c in C}
    else:
        orbit, inclusion = {}, {}

    def project(w):
        return collect((orbit[label[x]], F(b, len(K))) for x, b in G.prod(w, U).items()
                       if label[x] in orbit)

    def include(w):
        return apply(w, inclusion.__getitem__)

    # Check both maps on bases. C-equivariance of the projection also follows
    # directly from its partition. Test it on a generating set of C.
    gens, H = [], {0}
    for c in C:
        if c not in H:
            gens.append(c)
            H = generated(0, gens, lambda x, y: G.m[x][y])
    for c, v in inclusion.items():
        check(project(v) == unit(c), "actual left inverse")
        check(G.left(g, G.prod(v, u)) == v, "Q-trivial image")
        for b in gens:
            check(G.left(b, v) == inclusion[G.m[b][c]], "C inclusion")
    if inclusion:
        columns = [project(unit(h)) for h in G.all]
        for h in G.all:
            check(apply(G.left(h, u), columns.__getitem__) == G.left(G.inv[g], columns[h]),
                  "T-linear projection")
            for b in gens:
                check(columns[G.m[b][h]] == G.left(b, columns[h]), "C-linear projection")
    rank = norm_rank(G, g, powers, p)
    check(rank*p == G.n-len(inclusion), ("Q-free complement", G.name, g, a, rank))
    stats["complement certs"] += 1
    # The action on N permutes this C basis. Fixed vectors are orbit sums.
    fixed_basis = orbits(inclusion, [lambda h, b=b: G.m[b][h] for b in C])
    check(len(fixed_basis) <= 1, "rank of L")
    L = {i: 1 for orb in fixed_basis for i in orb}
    v = include(L)
    tv = G.prod(v, u)
    tr = scalar(project(tv), L)
    check(tv == include(project(tv)), "action on selected summand")
    A_vec = add(*(G.left(b, v) for b in G.reps(G.all, C)))
    B_vec = project(F0)
    A, B = scalar(A_vec, F0), scalar(B_vec, L)
    AB = scalar(add(*(G.left(b, include(B_vec)) for b in G.reps(G.all, C))), F0)
    BA = scalar(project(A_vec), L)
    check(AB == A*B and BA == B*A and (BA-int(bool(L))) % p == 0, "two composites")
    check((AB**2-AB) % p == 0, "idempotent class")
    ker = kernel_basis([[A] if L else []], int(bool(L)), p)
    check(not ker, "kernel in regular samples")
    if L:
        check(transfers(G, g, C, v, project, L, p, inclusion) == BA, "literal sum of terms")
        stats["active"] += 1
    else:
        stats["zero L"] += 1
    terms = [G.trace(G.m[c][g], u) for c in C if G.o[c] % p]
    check(sum(terms) == len(C)*tr and all(t == 0 for t in terms[1:]), "centralizer trace")
    check(tr == G.eps(u)[G.cl[G.inv[g]]] in (0, 1), "trace versus coefficients")
    if "--show" in sys.argv:
        print("   g", g, "rank F,L", 1, len(fixed_basis), "A B AB BA", A, B, AB, BA,
              "ker", ker, "trace", tr, "norm rank", rank)
    return int(tr)


def regular_tests(G):
    before = stats.copy()
    fixed = orbits(G.all, [lambda h, x=x: G.m[x][h] for x in G.all])
    check(len(fixed) == 1, "left fixed space")
    F0 = {h: 1 for h in fixed[0]}
    for p in (2, 3, 5, 7):
        classes = [a for a in G.classes if G.o[a] == p]
        if not classes:
            continue
        d = G.n
        while d % p == 0:
            d //= p
        noncyclic = G.n//d not in G.o
        for a in classes:
            samples = [(unit(a), ONE, ONE, [0], "basis"), nonintegral_sample(G, a)]
            if noncyclic:
                samples.append(integral_sample(G, a))
            for sample in samples:
                if sample is None:
                    continue
                powers = check_powers(G, a, sample)
                check(G.prod(F0, sample[0]) == F0, "T on F")
                values = [fixed_line(G, F0, a, sample, powers, g) for g in classes]
                check(sum(values) == 1, "unique selected class")
                if noncyclic and sample[4] == "obstructed":
                    stats["noncyclic defect p=%d" % p] += 1
    keys = ("basis", "integral", "obstructed", "active", "zero L")
    print("%-12s" % G.name, *(stats[k]-before[k] for k in keys), flush=True)


def comparisons():
    """Lift the periodic maps on a cyclic subgroup by the cone contraction."""
    def compare(p, size, step):
        sizes = (p,)*size
        cycle = top((p,))
        face = tuple(range(1, p))
        length = size*(p-1)
        check(length % 2 == 0, "even comparison")
        # h on the tensor is h1 tensor 1 + (-1)^degree P1 tensor hrest,
        # P1 projecting onto the top cycle at the facet missing vertex 0.
        def homotopy(x):
            if not x or 0 in x[0]:
                return {}
            if x[0] == face:
                return scale((-1)**len(face), tens(cycle, homotopy(x[1:])))
            return unit(((0,)+x[0],)+x[1:])

        def rotate(v, j):
            return apply(v, lambda x: signed_action(x, p, range(size), [step*j]*size))

        def norm(v):
            return add(*(rotate(v, j) for j in range(p)))

        v = unit(bot(sizes))
        for i in range(1, length+1):
            rhs = v if i == 1 else (norm(v) if i % 2 else add(rotate(v, 1), scale(-1, v)))
            v = apply(rhs, homotopy)
            check(apply(v, diff) == rhs, "periodic lift")
        result = scalar(norm(v), top(sizes))
        check(result.denominator == 1, "integral comparison")
        return int(result)

    for p in (2, 3, 5, 7):
        for j in range(p):
            x = compare(p, 2, j)
            check((x % p == 0) == (j == 0), "comparison on a line")
            if p <= 5:
                check((compare(p, 4, j)-x*x) % p == 0, "two tensor copies")
            if p == 3:
                check((compare(p, 3, j)-compare(p, 1, j)**3) % p == 0, "odd index")
            copies, index = (2, 3) if p == 2 else (1, 4)
            if p in (2, 3):
                check((compare(p, copies*index, j)-compare(p, copies, j)**index) % p == 0,
                      "central restriction in the nonnormal coset tests")


def transport_tests():
    """Tensor over a nonnormal subgroup <b> x C_p of G x C_p.

    On one orbit of vertices (b^i,z) acts by translation i+z.
    Duplicate each orbit for p=2 before tensoring over the cosets.
    """
    for p, n in ((2, 3), (3, 4)):
        G = Group("S3" if p == 2 else "A4",
                  (x for x in permutations(range(n)) if p == 2 or parity(x) == 1),
                  6 if p == 2 else 12)
        b = next(i for i in G.all if G.o[i] == p)
        exp = {G.pow(b, j): j for j in range(p)}
        check(any(G.conj(h, b) not in exp for h in G.all), "nonnormal subgroup")
        reps = G.reps(G.all, exp)
        owner = {G.m[r][k]: (i, exp[k]) for i, r in enumerate(reps) for k in exp}
        copies = 2 if p == 2 else 1
        size = copies*len(reps)
        actions = {}
        for h, z in product(G.all, range(p)):
            perm, rot = [], []
            for r in reps:
                i, a = owner[G.m[h][r]]
                check(G.m[h][r] == G.m[reps[i]][G.pow(b, a)], "coset multiplier")
                for j in range(copies):
                    perm.append(i*copies+j)
                    rot.append((a+z) % p)
            if h in exp:
                check(perm[:copies] == list(range(copies)) and
                      rot[:copies] == [(exp[h]+z) % p]*copies, "first factor")
            if h == 0:
                check(perm == list(range(size)) and rot == [z]*size, "central restriction")
            actions[h, z] = perm, rot
        check(any(len(set(rot)) > 1 for perm, rot in actions.values()), "unequal shifts")
        for (h, z), (i, a) in actions.items():
            for (k, w), (j, d) in actions.items():
                target = actions[G.m[h][k], (z+w) % p]
                check(([i[l] for l in j], [(d[r]+a[l]) % p for r, l in enumerate(j)])
                      == target, "coset action law")
        generators, span = [b], set(exp)
        for h in G.all:
            if h not in span:
                generators.append(h)
                span = generated(0, generators, lambda i, j: G.m[i][j])
        sizes = (p,)*size
        z = top(sizes)
        for key in [(h, 0) for h in generators]+[(0, 1)]:
            perm, rot = actions[key]
            def action(x):
                return signed_action(x, p, perm, rot)
            check(apply(z, action) == z, "tensor induction top")
            for x in basis(sizes):
                check(apply(diff(x), action) == apply(action(x), diff), "transport signs")
                stats["transport checks"] += 1


def split_controls():
    """Test both rank-one branches away from the minimal L of the regular examples."""
    for p in (2, 3, 5, 7):
        # L=R + RT, A=(1,aug), B=(1,norm). AB=1+p.
        A = [1]*(p+1)
        B = [1]*(p+1)
        ker = kernel_basis([A], len(A), p)
        def shift(x):
            return [x[0], x[-1]]+x[1:-1]
        check(len(ker) == p and sum(B) == 1+p, "split kernel")
        for i, b in enumerate(ker):
            check(shift(b) == ker[(i+1) % p], "regular kernel action")
            # r(1-BA)j applied to b, with r=1-B(AB)^-1 A
            w = [t-sum(b)*a for t, a in zip(b, B)]
            check([t-F(sum(w), p+1)*a for t, a in zip(w, B)] == b, "kernel projection")
        # L=RT, A=aug, B=norm has AB=p. The augmentation kernel is not free.
        B0 = [1]*p
        check(len(kernel_basis([B0], p, p)) == p-1 and sum(B0) % p == 0, "zero branch")
        for i in range(p):
            e = [int(i == j) for j in range(p)]
            BA = [sum(e)]*p
            check([sum(BA)]*p == [p*x for x in BA], "B(AB)A")


def lifting_tests(G):
    """The diagonal norm in characteristic p detects full cyclic blocks."""
    for p in (2, 3, 5, 7):
        choices = [x for x in G.classes if G.o[x] == p]
        if not choices or not any(m % (p*p) == 0 for m in G.o):
            continue
        found = (nonintegral_sample(G, a) for a in choices)
        sample = next((v for v in found if v), None)
        sample = sample or integral_sample(G, choices[0]) or (unit(choices[0]),)
        u = sample[0]
        powers = G.powers(u, p)
        if len(sample) > 1 and sample[4] == "obstructed":
            check(norm_rank(G, 0, powers, p)*p < G.n, "external rank defect")
        for s in G.classes:
            m = G.o[s]
            if m <= p or m % p:
                continue
            d = m
            while d % p == 0:
                d //= p
            if d != 1:
                continue
            check(G.o[G.pow(s, m//p)] == p and powers[(m//p) % p] == ONE,
                  "bottom subgroup in G")
            check(m*norm_rank(G, s, powers*(m//p), p) == G.n, "full length blocks")
            check(G.trace(s, u) == 0 and G.eps(u)[G.cl[G.inv[s]]] == 0, "higher order support")
            stats["higher order"] += 1
            if len(u) > 1:
                stats["higher nonbasis"] += 1
            if len(sample) > 1 and sample[4] == "obstructed":
                stats["lift with defect p=%d" % p] += 1


def product_cyclic(G, d):
    return Group(G.name+"xC%d" % d, product(G.all, range(d)), G.n*d,
                 lambda x, y: (G.m[x[0]][y[0]], (x[1]+y[1]) % d))


def divisors(n):
    return [d for d in range(1, n+1) if n % d == 0]


def primes(n):
    return [p for p in divisors(n) if len(divisors(p)) == 2]


def check_marginals(G, n):
    """All powers and all prime projections for a genuine unit of order n."""
    a = next(x for x in G.classes if G.o[x] == n)
    sample = integral_sample(G, a) or (unit(a), ONE, ONE, [0], "basis")
    u, X, Y = sample[:3]
    check(G.prod(u, X) == G.prod(X, unit(a)) and G.prod(X, Y) == G.prod(Y, X) == ONE,
          "composite conjugator")
    powers = G.powers(u, n)
    eps = [G.eps(w) for w in powers]
    for j, w in enumerate(powers):
        m = n//gcd(n, j)
        check(all(not z or m % G.o[x] == 0 for x, z in eps[j].items()), "composite support")
        for p in primes(m):
            d = m//p
            push = collect((G.cl[G.pow(x, d)], e) for x, e in eps[j].items())
            check(all(push.get(x, 0) == z for x, z in eps[j*d % n].items()), "class push")
            # Order-p subgroup of <(s,t^j)> measured inside G x C_n.
            T0 = n//p
            for g in G.classes:
                if G.o[g] not in (1, p):
                    continue
                C = G.cent(g)
                z = G.pow(g, (j*d)//T0)
                total = 0
                for s in C:
                    size = G.o[s]*m//gcd(G.o[s], m)
                    k = size//p
                    # A nonidentity power of the order-p generator is (g,t^T0).
                    r = (j*k % n)//T0
                    hit = bool(r and G.pow(s, k) == G.pow(g, r))
                    if m % G.o[s] == 0:
                        check(hit == (G.pow(s, d) == z), "orientation")
                    if hit:
                        total += G.trace(s, w)
                value = eps[T0][G.cl[G.inv[g]]]
                check(total == len(C)*value, "constant section trace over all powers")
                stats["cyclic trace sums"] += 1
            stats["class projections"] += 1
    # Explicit residue of the full order sum in the two-prime cases.
    if len(primes(n)) == 2:
        for p in primes(n):
            d = n
            while d % p == 0:
                d //= p
            if d in primes(n):
                full = sum(e for x, e in eps[1].items() if G.o[x] == n)
                check(full % p == 1, "p^a q residue")
    stats["composite"] += 1
    stats["composite nonbasis"] += int(len(u) > 1)


def fourth_order_obstruction(G):
    r = next(x for x in G.all if G.o[x] == 4)
    z = G.pow(r, 2)
    C = G.cent(r)
    check(len(C) == G.n//2 and len(G.cent(z)) == G.n, "fourth-order centralizers")
    h = next(x for x in G.all if x not in C)
    check(G.conj(h, r) == G.inv[r], "opposite roots")
    # Both C-orbits remain nonprojective on the full diagonal.
    basis_L = [{i: 1 for i in O} for O in orbits(G.all, [lambda x, c=c: G.m[c][x] for c in C])]
    check(len(basis_L) == 2, "two orbits")
    def q(x):
        return G.m[G.m[r][x]][G.inv[r]]
    check(all(q(q(x)) == x for x in G.all), "common line fixes everything")
    normG = {x: 1 for x in G.all}
    A = [scalar(add(*(G.left(x, v) for x in G.reps(G.all, C))), normG) for v in basis_L]
    B = [scalar({x: normG[x] for x in v}, v) for v in basis_L]
    check(add(*(scale(b, v) for b, v in zip(B, basis_L))) == normG, "B on fixed line")
    check(all(G.prod(v, unit(G.inv[r])) == v for v in basis_L), "trace two")
    AB = sum(a*b for a, b in zip(A, B))
    BA = [[b*a for a in A] for b in B]
    check(AB == 2 and (AB*AB-AB) % 4 and BA == [[1, 1], [1, 1]], "naive retraction fails")
    check(G.trace(r, unit(G.inv[r])) == len(C), "single class trace")
    # Keep one copy and use the graph of the orbit sum in the other.
    v = add(ONE, unit(h), unit(q(h)))
    check(apply(v, lambda x: unit(q(x))) == v, "diagonal graph")
    L = add(*(G.left(c, v) for c in C))
    check({x: L[x] for x in C} == basis_L[0], "split projection")
    check(scalar(add(L, G.left(h, L)), normG) == 3, "off-diagonal defect two")
    if G.n == 16:
        b = next(x for x in G.cent(r) if G.o[x] == 2 and x != z and len(G.cent(x)) == G.n)
        y = G.m[r][b]
        check(G.cl[y] != G.cl[r] and G.pow(y, 2) == z, "two root classes")
        check(len(G.classes[G.cl[y]]) == len(G.classes[G.cl[r]]) == 2, "noncentral")
        data = {G.cl[r]: 2, G.cl[y]: -1}
        check(collect((G.cl[G.pow(x, 2)], e) for x, e in data.items()) == unit(G.cl[z]),
              "signed fourth roots")
        check(collect((G.cl[G.pow(x, 3)], e) for x, e in data.items()) == data, "odd powers")


def partitions(n, least=1):
    if not n:
        yield ()
    for i in range(least, n+1):
        for t in partitions(n-i, i):
            yield (i,)+t


def spectrum_obstruction():
    # Cycle partitions give all classes of S8. No order 30.
    def order(c):
        d = 1
        for j in c:
            d *= j//gcd(d, j)
        return d

    def power(c, k):
        return tuple(sorted(j//gcd(j, k) for j in c for _ in range(gcd(j, k))))

    def push(v, k):
        return collect((power(c, k), a) for c, a in v.items())

    def cls(d):
        P = primes(d)
        check(sum(P) <= 8, "proper order fits")
        return tuple([1]*(8-sum(P))+P)

    classes = set(partitions(8))
    check(len(classes) == 22 and all(order(c) != 30 for c in classes), "S8 spectrum")
    full = {cls(2): 2, cls(3): -3, cls(6): 1, cls(10): -2, cls(15): 3}
    rows = [unit(cls(30//gcd(30, j))) if gcd(30, j) != 1 else full for j in range(30)]
    for j, row in enumerate(rows):
        n = 30//gcd(j, 30)
        check(sum(row.values()) == 1 and set(row) <= classes, "formal augmentation")
        check(row.get(cls(1), 0) == int(n == 1), "formal identity")
        check(all(n % order(c) == 0 for c in row), "formal support")
        for p in primes(n):
            check(push(row, n//p) == rows[(j*(n//p)) % 30], "all class marginals")
        for k in range(1, 31):
            if gcd(k, n) == 1:
                check(push(row, k) == rows[(j*k) % 30], "coprime powers")
        for p in (2, 3, 5, 7, 11):
            v = add(push(row, p), scale(-1, rows[(j*p) % 30]))
            check(all(a % p == 0 for a in v.values()), "formal rotation")
    # The trace in the sign twist of the permutation representation
    # violates the dimension bound for an actual torsion matrix.
    trace = sum((-1)**(8-len(c))*c.count(1)*a for c, a in full.items())
    check(trace == -28 and abs(trace) > 8, "formal row is not a unit")
    print("S8 formal order-30 row passes marginal tests, sign-twisted trace", trace)


def signed_rotation(G):
    rng = Random(147)
    for p in (2, 3, 5, 7):
        for _ in range(10):
            w = {s: rng.randrange(-2, 3) for s in G.all}
            wp = ONE
            for _ in range(p):
                wp = G.prod(wp, w)
            push = collect((G.cl[G.pow(s, p)], a) for s, a in G.eps(w).items())
            check(all((a-push.get(s, 0)) % p == 0 for s, a in G.eps(wp).items()),
                  "class rotation with signed coefficients")


def projected_tests(G, p, q):
    """Prime-graph projection on actual edges in both orientations."""
    a = next(x for x in G.classes if G.o[x] == p*q)
    u = (integral_sample(G, a) or (unit(a),))[0]
    powers = G.powers(u, p*q)
    for r, s in ((p, q), (q, p)):
        x = powers[s]
        # Work with s times e and xe. Matrices act on the entire regular lattice.
        se = add(scale(s, ONE), *(scale(-1, powers[r*j]) for j in range(s)))
        check(not sum(se.values()) and G.prod(se, se) == scale(s, se), "scaled projector")
        sx = G.prod(x, se)
        check(sx == G.prod(se, x), "commuting projection")
        terms = [powers[(s+r*j) % (r*s)] for j in range(s)]
        check(sx == add(scale(s, x), *(scale(-1, w) for w in terms)), "expanded action")
        check([sum(c for b, c in w.items() if G.o[b] == r) % r for w in terms]
              == [1]+[0]*(s-1), "coefficient residues")
        for g in G.classes:
            if G.o[g] != r:
                continue
            C = G.cent(g)
            slices = [G.trace(G.m[c][g], sx) for c in C if G.o[c] % r]
            check(not sum(slices) and all(v % s == 0 for v in slices), "projected trace")
            check(slices[0] == len(C)*G.eps(sx)[G.cl[G.inv[g]]], "projected class")
            if any(slices):
                stats["projected cancellations"] += 1
            if all(G.o[c] % s for c in C):
                check(not any(slices), "missing-prime centralizer")
                stats["local vanishings"] += 1
    check((7-1) % 3 == 0 and (3-1) % 7 != 0, "orientation matters")


def main():
    chain_tests()
    comparisons()
    transport_tests()
    split_controls()
    print("Group        basis integral obstructed active zero-L")
    for G in groups():
        regular_tests(G)
        lifting_tests(G)
        if G.name == "S4":
            signed_rotation(G)
        if G.name == "S6":
            check_marginals(G, 6)
            projected_tests(G, 3, 2)
        if G.name == "A4":
            projected_tests(product_cyclic(G, 5), 5, 3)
            lifting_tests(product_cyclic(G, 9))
        if G.name == "D8":
            fourth_order_obstruction(G)
            fourth_order_obstruction(product_cyclic(G, 2))
            for i in (1, 3, 9, 15):
                check_marginals(product_cyclic(G, i), 4*i)
    for m in (8, 9, 16, 25, 27, 30):
        C = Group("C%d" % m, range(m), m, lambda x, y: (x+y) % m)
        lifting_tests(C)
        check_marginals(C, m)
    spectrum_obstruction()
    for k in ("noncyclic defect p=2", "noncyclic defect p=3", "higher nonbasis",
              "zero L", "noncommuting", "commuting", "singular D nonzero", "free orbit sums",
              "projected cancellations", "local vanishings"):
        check(stats[k] > 0, ("unexercised case", k))
    for key in sorted(stats):
        print("  %-26s %d" % (key, stats[key]))
    print("PASS: exact finite tests and obstruction controls. The general arguments are in Sections 2-8 of the paper.")


if __name__ == "__main__":
    main()

