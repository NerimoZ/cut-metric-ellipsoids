"""Tools for Exact Ellipsoid Bounds for Metric and Cut Polytopes: Resolving Questions of Gartsman and Linial.
Python 3.10+ standard library. Vertices are integers from 0 to n-1.
"""
from fractions import Fraction
from itertools import product
from math import lcm, sqrt


def root_bracket(n, bits=60):
    """Return exact rational endpoints enclosing t with width 2**(-bits)."""
    if n < 3 or bits < 0:
        raise ValueError("n >= 3 and bits >= 0 required")
    h, m = n - 2, n * (n - 1) // 2
    spectrum = [(1, 1), (Fraction(2*n - 2, h), n - 1),
                (Fraction(3*n - 4, h), m - n)]
    lo, hi = Fraction(1), Fraction(2)
    for _ in range(bits):
        t = (lo + hi) / 2
        if sum(mult*t*(1+t)/(t+lam) for lam, mult in spectrum) < m:
            lo = t
        else:
            hi = t
    return lo, hi


def squared_bracket(n, bits=60):
    """Enclose the metric inflation factor squared, using rational arithmetic."""
    a, b = root_bracket(n, bits)
    # r^2=(m-f)t+f+2f/t. Bound the increasing and decreasing parts separately.
    m, f = n * (n - 1) // 2, n*n // 4
    return (m-f)*a + f + 2*f/b, (m-f)*b + f + 2*f/a


def values(n):
    """Floating-point t, delta, inflation, inner/OPT and OPT/outer minima."""
    t = float(sum(root_bracket(n))/2)
    m, f = n*(n-1)//2, n*n//4
    return (t, t/(1+t), sqrt(m*t + (2-t)*(1+t)*f/t), .5 + .5/sqrt(3*f),
            min(2/(1+sqrt(m)), 4/(3+sqrt(3*m))))


def _above(a, b, d):
    """Test a > b sqrt(d) exactly for integer arguments, d > 0."""
    if b < 0:
        return a >= 0 or a*a < b*b*d
    return a > 0 and a*a > b*b*d


def _contract(w):
    # Store every deleted vertex, including its identification sign.
    stack = []
    while True:
        active = sorted({i for e in w for i in e})
        if len(active) <= 3:
            break
        energy = sum(x*x for x in w.values())
        row = dict.fromkeys(active, 0)
        for (u, v), x in w.items():
            row[u] += x*x
            row[v] += x*x
        i = min(active, key=row.get)
        def entry(u, v):
            return w.get((min(u,v), max(u,v)), 0)
        found = False
        for j in active:
            if j == i:
                continue
            c = entry(i, j)
            dot = sum(entry(i, k)*entry(k, j) for k in active)
            for sign in (-1, 1):
                # R-S-3c^2 = 2 sign (A^2)_ij - 4 c^2
                if _above(2*sign*dot-4*c*c, 2*sign*c, 3*energy):
                    found = True
                    break
            if found:
                break
        if not found:
            raise ArithmeticError("No strict contraction")
        stack.append((i, j, sign))
        new = {e:x for e,x in w.items() if i not in e}
        for k in active:
            if k not in (i, j):
                e = (min(j,k), max(j,k))
                val = entry(j,k) + sign*entry(i,k)
                if val:
                    new[e] = val
                else:
                    new.pop(e, None)
        w = new
    candidates = (dict(zip(active, s)) for s in product((-1,1), repeat=len(active)))
    assignment = min(candidates, key=lambda a: sum(x*a[i]*a[j] for (i,j), x in w.items()))
    for i, j, sign in reversed(stack):
        assignment[i] = sign*assignment.get(j, 1)
    return assignment


def signed_cut(n, weights):
    """Return (vertex signs, cut value) for rational weights keyed by i<j.
    The value meets the inner-ellipsoid bound. No claim of optimality.
    Exact integers, Fraction objects and rational strings are accepted.
    """
    if n < 3:
        raise ValueError("n >= 3 required")
    w = {}
    denominator = 1
    for (i, j), raw in weights.items():
        if not (isinstance(i, int) and isinstance(j, int) and 0 <= i < j < n):
            raise ValueError("edges must be canonical, 0 <= i < j < n")
        if not isinstance(raw, (int, str, Fraction)):
            raise TypeError("use an exact weight")
        x = Fraction(raw)
        if x:
            w[i,j] = x
            denominator = lcm(denominator, x.denominator)
    integer = {e:int(x*denominator) for e,x in w.items()}
    a = _contract(integer)
    signs = tuple(a.get(i, 1) for i in range(n))
    value = sum(x for (i,j),x in integer.items() if signs[i] != signs[j])
    if value < 0:
        return (1,)*n, Fraction(0)
    return signs, Fraction(value, denominator)


if __name__ == "__main__":
    import sys
    print(" n           t        delta            r        inner        outer")
    for size in list(map(int, sys.argv[1:])) or [3,4,5,6,10,100,1000]:
        print(f"{size:4d}", *(f"{v:12.8f}" for v in values(size)))
