"""Exact strip and table cell minima. Run with Python 3."""
from fractions import Fraction as F
from itertools import combinations, product

def solve(a):
    n = len(a)
    for i in range(n):
        k = next(j for j in range(i, n) if a[j][i])
        a[i], a[k] = a[k], a[i]
        d = a[i][i]
        a[i] = [v/d for v in a[i]]
        for j in range(n):
            if j == i or not a[j][i]:
                continue
            q = a[j][i]
            a[j] = [x-q*y for x,y in zip(a[j], a[i])]
    return [row[-1] for row in a]

def minimum(n, edges):
    # Each triple is one oriented representative.
    mat = [[F(0) for j in range(n+1)] for i in range(n)]
    for u,v,d in edges:
        if u == v:
            continue
        mat[u][u] += 1
        mat[v][v] += 1
        mat[u][v] -= 1
        mat[v][u] -= 1
        mat[u][-1] += d
        mat[v][-1] -= d
    f = solve([row[:-2] + row[-1:] for row in mat[:-1]]) + [F(0)]
    flux = [F(0)]*n
    value = F(0)
    for u,v,d in edges:
        q = d + f[v] - f[u]
        flux[u] += q
        flux[v] -= q
        value += q*q
    assert not any(flux)
    return value/n

def strip(h):
    edges = [(a,a,1) for a in range(h)]
    for a in range(h-1):
        edges.extend([(a,a+1,0), (a,a+1,-1)])
    return minimum(h,edges)/12

def table(M,N,b):
    # M,N free margins and b unit margins on each side
    R,S = M+b,N+b
    H = [(i,j) for i in range(R) for j in range(S)
         if i >= M or j >= N]
    states = {}
    for rows in product(range(S),repeat=b):
        for cols in product(range(R),repeat=b):
            if any((rows[i-M] == j) != (cols[j-N] == i)
                   for i in range(M,R) for j in range(N,S)):
                continue
            y = tuple(int(rows[i-M] == j if i >= M
                          else cols[j-N] == i) for i,j in H)
            states[y] = len(states)
    edges = []
    for i,k in combinations(range(R),2):
        for j,l in combinations(range(S),2):
            g = {(i,j):1,(k,l):1,(i,l):-1,(k,j):-1}
            d = sum(g.get((a,c),0)*(-1)**(a+c)
                    for a,c in product(range(2),repeat=2))
            for y,u in states.items():
                z = tuple(v+g.get(h,0) for v,h in zip(y,H))
                if z in states:
                    edges.append((u,states[z],d))
    p = F(1,R*(R-1)*S*(S-1))
    return len(states),p*minimum(len(states),edges)/4

if __name__ == "__main__":
    for h in range(1,33):
        assert strip(h) == F(3*h-1,24*h)
    for M,N in [(2,2),(2,3),(3,3),(3,4)]:
        K = M*N
        assert table(M,N,0) == (1,F(1,(M-1)*(N-1)))
        p = F(1,(M+1)*M*(N+1)*N)
        assert table(M,N,1) == (K+1,p*K*(2*K+5)/(2*K+1))
    for args in [(2,3,1),(3,4,1),(3,3,1),(2,2,2)]:
        h,D = table(*args)
        print(args,h,D,D/4)
    assert table(2,2,2)[1]/4 == F(33,2584)
    assert table(3,3,1)[1]/4 == F(23,1216)
