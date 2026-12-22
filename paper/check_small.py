"""Finite checks on paths, two-row tables, balanced designs and three-way moves."""
from itertools import product, combinations
from math import pi, sin
from collections import defaultdict, Counter


def crossing(n):
    m = n+1
    A = [[int(i == j) for i in range(m)] for j in range(m)]
    t, d = 0, 1
    while 2*max(sum(abs(m*x-d) for x in row) for row in A) > m*d:
        A = [[2*x+row[max(j-1, 0)]+row[min(j+1, n)]
              for j, x in enumerate(row)] for row in A]
        t, d = t+1, 4*d
    return t


def tables():
    groups = defaultdict(set)
    for z in product(range(5), repeat=6):
        if sum(z) <= 4:
            rows = sum(z[:3]), sum(z[3:])
            cols = tuple(a+b for a, b in zip(z[:3], z[3:]))
            groups[rows, cols].add(z[:3])
    assert Counter(sum(r) for r, c in groups) == dict(enumerate([1,6,18,40,75]))
    for (r, c), states in groups.items():
        assert states == {x for x in product(*(range(j+1) for j in c))
                          if sum(x) == r[0]}
        for j, v in enumerate(zip(*states)):
            assert max(v)-min(v) == min(*r, c[j], sum(c)-c[j])
    print("margin pairs", len(groups))


def designs(lam):
    signs = [u for u in product((-1, 1), repeat=5) if sum(u) % 4 == 1]
    states = set()
    for y in product(range(-lam, lam+1, 2), repeat=5):
        if (lam+sum(y)) % 4:
            continue
        if all(lam+sum(i*j for i,j in zip(y,u)) >= 0 for u in signs):
            states.add(y)
    if not states:
        return 0
    cells = [(lam+sum(y))//4 for y in states]
    assert max(cells)-min(cells) == 2*lam//3
    stack = [next(iter(states))]
    seen = set(stack)
    while stack:
        x = stack.pop()
        for i,j in combinations(range(5),2):
            for a,b in product((-2,2),repeat=2):
                z = list(x)
                z[i] += a
                z[j] += b
                y = tuple(z)
                if y in states and y not in seen:
                    seen.add(y)
                    stack.append(y)
    assert seen == states
    return len(states)


def three_way():
    cells = list(product(range(2),repeat=3))
    moves = Counter()
    for r in range(3):
        for i,j in combinations(cells,2):
            if i[r] == j[r]:
                continue
            x,y = list(i),list(j)
            x[r],y[r] = y[r],x[r]
            g = tuple(int(q in (i,j))-int(q in (tuple(x),tuple(y))) for q in cells)
            if any(g):
                moves[max(g,tuple(-v for v in g))] += 1
    # Both choices of decreasing pair occur for every representative.
    assert len(moves) == 12 and sum(moves.values()) == 36
    for size in (2,3):
        for axes in combinations(range(3),size):
            v = [(-1)**sum(c[j] for j in axes) for c in cells]
            for multi in (False,True):
                target = 8*size if multi else 12
                out = [0]*8
                for g, count in moves.items():
                    d = sum(a*b for a,b in zip(g,v))*(count//2 if multi else 1)
                    out = [a+d*b for a,b in zip(out,g)]
                assert out == [target*x for x in v]
    print("binary three-way moves",len(moves))


if __name__ == "__main__":
    for n,t in zip([1,2,4,8,16,32],[1,3,9,31,110,413]):
        assert crossing(n) == t
        print(n,t,round(sin(pi/(2*n+2))**-2,3),round(t/n**2,4))
    tables()
    for lam,total in enumerate([0,10,16,51,96,196,336,581],1):
        assert designs(lam) == total
        print(lam,total)
    three_way()
