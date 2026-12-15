"""Deterministic regression checks. Run with Python 3.10+ without -O."""
from fractions import Fraction
from itertools import product, combinations
from math import sqrt, isclose
from random import Random

from bounds import signed_cut, root_bracket, squared_bracket, values

if not __debug__:
    raise RuntimeError("Run without -O")


def edges(n):
    return list(combinations(range(n), 2))


def metric_grid(n, d):
    es = edges(n)
    triples = [tuple(es.index(e) for e in combinations(t, 2))
               for t in combinations(range(n), 3)]
    f = n*n//4
    rows = [[k for k,e in enumerate(es) if i in e] for i in range(n)]
    expected = {tuple(d*(s[i] != s[j]) for i,j in es)
                for s in product((0,1), repeat=n) if sum(s)*(n-sum(s)) == f}
    seen, count = set(), 0
    for v in product(range(d+1), repeat=len(es)):
        if any(2*max(v[i], v[j], v[k]) > v[i]+v[j]+v[k] for i,j,k in triples):
            continue
        count += 1
        T = sum(v)*d
        S = sum(x*x for x in v)
        D = sum(sum(v[k] for k in row)**2 for row in rows)
        assert D >= n*S
        assert D + 2*(T-S) >= 2*n*T - n*f*d*d
        # The comparison is affine in p, so both endpoints suffice.
        for p in (n-2, 2*(n-2)):
            assert (3*n-4+p)*S - 2*p*T - D <= (2*(n-2)-p)*f*d*d
        if (3*n-4)*2*S + 3*(n-2)*(S-2*T) - 2*D == (n-2)*f*d*d:
            seen.add(v)
    assert seen == expected
    print(f"Metric grid n={n}, denominator={d}: {count} metrics, {len(seen)} maximizers")


def check_cut(n, w):
    s, val = signed_cut(n, w)
    assert len(s) == n and set(s) <= {-1,1}
    assert val == sum(t for (i,j),t in w.items() if s[i] != s[j])
    twice = 2*val-sum(w.values())
    norm2 = sum(t*t for t in w.values())
    assert val >= 0 and twice >= 0 and 3*twice**2 >= norm2
    return val


def signed_grid(n, height):
    es = edges(n)
    crosses = [tuple(k for k,(i,j) in enumerate(es) if s[i] != s[j])
               for rest in product((0,1), repeat=n-1) for s in [(0,)+rest]]
    count = equal = 0
    best_i = best_o = 1.0
    for v in product(range(-height, height+1), repeat=len(es)):
        w = {e:x for e,x in zip(es,v) if x}
        count += 1
        val = check_cut(n, w)
        opt = max(sum(v[k] for k in cut) for cut in crosses)
        assert opt >= val
        W, S = sum(v), sum(t*t for t in v)
        assert 2*opt >= W and 3*(2*opt-W)**2 >= S
        tight = 3*(2*opt-W)**2 == S
        triangle = (len(w) == 3 and len(set(i for e in w for i in e)) == 3
                    and len(set(map(abs, w.values()))) == 1
                    and sum(t < 0 for t in v) % 2 == 0)
        assert tight == (not w or triangle)
        equal += int(triangle)
        if S and min(v) >= 0:
            best_i = min(best_i, (W+sqrt(S/3))/(2*opt))
            best_o = min(best_o, (2*opt)/(W+sqrt(len(v)*S)))
    *_, low, high = values(n)
    assert isclose(best_i, low, abs_tol=1e-12, rel_tol=0)
    assert isclose(best_o, high, abs_tol=1e-12, rel_tol=0)
    print(f"Signed grid n={n}, height={height}: {count} arrays, {equal} nonzero ties")


def extra():
    rng = Random(31073)
    for n in (7,16,32):
        for _ in range(40):
            check_cut(n, {e:rng.getrandbits(1024)*rng.choice((-1,1)) for e in edges(n)})
    for n in range(3,11):
        for _ in range(30):
            check_cut(n, {e:Fraction(rng.randrange(-40,41), rng.randrange(1,21))
                          for e in edges(n)})
        w = {(i,j):1 for i in range(n//2) for j in range(n//2,n)}
        assert check_cut(n, w) == n*n//4
        m = n*(n-1)//2
        for support in [[(0,1)], edges(3)]:
            W = len(support)
            opt = check_cut(n, dict.fromkeys(support, 1))
            _, _, _, _, upper = values(n)
            assert 2*opt/(W+sqrt(m*W)) >= upper-1e-12
    for n in (3,4,5,6,9,10,100,1000,10**6):
        a,b = root_bracket(n, 100)
        assert 1 < a < b and b*b < 3 and b-a == Fraction(1, 2**100)
        l,r = squared_bracket(n, 100)
        assert 0 < l < r and r-l < n*n*Fraction(1, 2**99)
    for bad in [{(0,0):1}, {(0,3):1}, {(1,0):1}, {(1,2):0.2}]:
        try:
            signed_cut(3, bad)
        except (ValueError,TypeError):
            continue
        raise AssertionError(bad)
    print("120 high-precision and 240 rational inputs, extremizers and input checks passed")


if __name__ == "__main__":
    for size, denom in [(3,20),(4,6),(5,2)]:
        metric_grid(size, denom)
    for size, height in [(3,4),(4,2),(5,1)]:
        signed_grid(size, height)
    extra()
    print("PASS")
