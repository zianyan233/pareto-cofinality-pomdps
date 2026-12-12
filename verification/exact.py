"""Independent finite profile cross-checks; Python >=3.10, standard library only.

Rows in each linear system represent A*w >= rhs (or > rhs for strict=True).
A first solver projects all variables by strict Fourier--Motzkin elimination.
A second enumerates the vertices after weakening strict inequalities. The set
is bounded by the simplex constraints. It satisfies all strict tests jointly iff
each strict test has positive slack at some vertex: average their witnesses.
The vertices are obtained over Fraction, not by toleranced linear programming.
These are finite sanity checks, not evidence by exhaustion for an infinite result.
"""
from fractions import Fraction as Q
from itertools import combinations, product, permutations
from math import gcd
from collections import Counter
from random import Random

if not __debug__:
    raise SystemExit("Assertions required; remove -O or PYTHONOPTIMIZE.")


def simplify(rows):
    # Input and output use integer coefficients. Normalize by positive gcd.
    unique = {}
    for a, b, strict in rows:
        if not any(a):
            if b > 0 or (strict and b == 0):
                return None
            continue
        c = gcd(*a, b)
        key = tuple(x // c for x in a), b // c
        unique[key] = strict or unique.get(key, False)
    return [(a, b, strict) for (a, b), strict in unique.items()]


def eliminate(rows):
    rows = simplify(rows)
    while rows:
        k = min(range(len(rows[0][0])),
                key=lambda j: sum(a[j] > 0 for a, _, _ in rows)
                * sum(a[j] < 0 for a, _, _ in rows))
        lo, hi, nxt = [], [], []
        for a, b, strict in rows:
            t = a[:k] + a[k + 1:]
            if a[k] == 0:
                nxt.append((t, b, strict))
            elif a[k] > 0:
                lo.append((a[k], t, b, strict))
            else:
                hi.append((-a[k], t, b, strict))
        for p, a, b, s in lo:
            for q, c, d, r in hi:
                nxt.append((tuple(q*x+p*y for x,y in zip(a,c)),
                            q*b+p*d, s or r))
        rows = simplify(nxt)
    return rows is not None


def solve(rows, n):
    mat = [[Q(v) for v in (*a,b)] for a,b,_ in rows]
    for j in range(n):
        i = next((k for k in range(j,n) if mat[k][j]), None)
        if i is None:
            return None
        mat[j], mat[i] = mat[i], mat[j]
        mat[j] = [v / mat[j][j] for v in mat[j]]
        for i in range(n):
            if i != j and mat[i][j]:
                r = mat[i][j]
                mat[i] = [x-r*y for x,y in zip(mat[i],mat[j])]
    return [r[-1] for r in mat]


def vertices(rows, n):
    if not n:
        return False
    # All systems have sum w = 1 as first row and the reverse as second row.
    loose = set()
    need = {i for i, r in enumerate(rows) if r[2]}
    for selected in combinations(rows[2:],n-1):
        w = solve((rows[0], *selected),n)
        if w is None or min(w) < 0:
            continue
        slack = [sum(x*v for x,v in zip(w,a))-b for a,b,_ in rows]
        if min(slack) < 0:
            continue
        loose.update(i for i in need if slack[i] > 0)
        if need <= loose:
            return True
    return False


def equation(rows,a,b):
    rows.extend(((a,b,False),(tuple(-x for x in a),-b,False)))


def check(rows,n):
    global totals
    r = eliminate(rows)
    v = vertices(rows,n)
    assert r == v, (rows,n,r,v)
    totals['systems'] += 1
    totals['feasible'] += v
    return r


def oracle(points, signs, point, infs, equality):
    # None denotes the committed infinite sign of this dimension.
    # Finite coordinates are stored before undoing sign, so always nonnegative.
    D = range(len(point))
    old = {i for i in D if point[i] is None}
    if equality:
        assert infs == old
    if any(signs[i] == -1 for i in infs - old):
        return False
    if any(signs[i] == 1 for i in old - infs):
        return False
    pool = [x for x in points if all(i in infs or x[i] is not None for i in D)]
    n = len(pool)
    rows = []
    equation(rows,(1,)*n,1)
    rows.extend((tuple(int(j==k) for j in range(n)),0,False) for k in range(n))
    for i in sorted(infs):
        # For finite inputs unbounded normalized score = positive weight at infinity.
        rows.append((tuple(int(x[i] is None) for x in pool),0,True))
    improvements = []
    for j in D:
        if j in old or j in infs:
            continue
        p = Q(point[j])
        a = tuple(signs[j]*(x[j]*p.denominator-p.numerator) for x in pool)
        if equality:
            equation(rows,a,0)
        else:
            improvements.append(a)
            rows.append((a,0,False))
    if not equality and old == infs:
        rows.append((tuple(sum(a[k] for a in improvements) for k in range(n)),0,True))
    return check(rows,n)


def test(points,signs,targets):
    d = len(signs)
    profiles = [set(i for i in range(d) if (mask >> i) & 1) for mask in range(1<<d)]
    results = []
    for x in targets:
        old = {i for i in range(d) if x[i] is None}
        ok = oracle(points,signs,x,old,True)
        dominators = [s for s in profiles if oracle(points,signs,x,s,False)]
        totals['probes'] += 1
        totals['attainable'] += ok
        totals['maximal'] += ok and not dominators
        results.append((ok, bool(dominators)))
    return results


def fixtures():
    # Points with +infinity in the second coordinate form [0,1), not [0,1].
    p = [(0,None),(1,0)]
    assert test(p,(1,1),[(0,None),(Q(9,10),None),(1,None),(1,0)]) == [
        (True,True),(True,True),(False,False),(True,False)]
    # Opposite sign in the second coordinate changes domination, not feasibility.
    assert test(p,(1,-1),[(0,None),(Q(9,10),None),(1,None),(1,0)]) == [
        (True,True),(True,True),(False,True),(True,False)]
    # Infinity in two separate coordinates requires two different witness points.
    p = [(0,None,0),(1,0,None)]
    assert test(p,(1,1,1),[(0,None,None),(Q(1,2),None,None),(1,None,None)]) == [
        (False,True),(True,True),(False,False)]
    # A zero-dimensional finite projection is allowed.
    assert test([(None,None)],(1,-1),[(None,None)]) == [(True,False)]
    # Fixed first mean 1/2: positive terms n need probability 1/(2n).
    # The linear case cannot diverge; the quadratic one has mean n/2.
    for n in (1,2,4,16,256,2**100):
        w = Q(1,2*n)
        assert w*n == Q(1,2)
        assert w*n*n == Q(n,2)
        assert Q(n,1)/(1+abs(n-Q(1,2))) <= 1
        assert Q(n*n,1)/(1+abs(n-Q(1,2))) >= Q(n,2)


def samples():
    rng = Random(20261213)
    for d in (1,2,3):
        for _ in range(30):
            P = sorted({tuple(rng.randrange(5) for _ in range(d))
                        for _ in range(rng.randrange(1,5))})
            P = [tuple(None if a==4 else a for a in x) for x in P]
            p, q = rng.choices(P,k=2)
            known = tuple(None if a is None or b is None else Q(2*a+b,3)
                          for a,b in zip(p,q))
            rand = tuple(rng.choice((None,Q(1,2),Q(3,2),Q(2))) for _ in range(d))
            for signs in product((-1,1), repeat=d):
                result = test(P,signs,[*P,known,rand])
                assert all(v[0] for v in result[:-1])


def flags():
    # For each adjacent i, (n*e_i-e_{i+1})/n^2. Every permutation except
    # the descending one fails already at n=1. Signed general flags are in Lean.
    count = 0
    for d in range(1,8):
        valid = []
        for gate in permutations(range(d)):
            count += 1
            if all(gate.index(i)>gate.index(i+1) for i in range(d-1)):
                valid.append(gate)
        assert valid == [tuple(reversed(range(d)))]
    for u,v in product(range(1,10),repeat=2):
        n = v//u + 1
        assert Q(u,n)-Q(v,n*n) > 0
    print(f"ordered-coordinate flags={count}; dimensions=1..7; positive weight checks=81")


def search():
    checked = 0
    for witness in [None, *range(9)]:
        prefix = Q(0)
        for n in range(90):
            # Candidate i is refuted at stage i+2 unless i = witness.
            m = next(i for i in range(n+2)
                     if i > n or all(i == witness or j != i+2 for j in range(n+1)))
            assert m == min(witness if witness is not None else n+1, max(0,n-1))
            cash = n + 1 + 2**n * (1-Q(1,m+1))
            assert cash >= n+1
            assert prefix + cash/2**n == 2-Q(1,m+1)
            prefix += Q(n,2**(n+1))
            checked += 1
    print(f"bounded-search and delayed-cash identities={checked}")


if __name__ == '__main__':
    totals = Counter()
    fixtures()
    samples()
    print("strict elimination vs exact simplex vertices:", dict(sorted(totals.items())))
    flags()
    search()
    print("PASS")
