"""Independent, floating-point cross-check (NumPy and SciPy)."""
from itertools import combinations
from math import comb
import numpy as np
from scipy.spatial import HalfspaceIntersection
from bounds import values

if not __debug__:
    raise RuntimeError("Run without -O")


def audit(n):
    edges = list(combinations(range(n), 2))
    m, h = len(edges), n-2
    eye = np.eye(m)
    triangles = []
    for triple in combinations(range(n), 3):
        which = [edges.index(e) for e in combinations(triple,2)]
        for i in which:
            triangles.append(2*eye[i]-eye[which].sum(axis=0))
    N = np.vstack([eye, triangles])
    rhs = np.r_[np.ones(m), np.zeros(len(triangles))]
    t, delta, radius, _, _ = values(n)
    c = np.full(m, delta)
    mu = np.r_[np.full(m, t/delta), np.full(len(triangles), 1/(h*delta))]
    Q = (N.T * mu) @ N
    assert np.linalg.eigvalsh(Q).min() > 0
    slacks = rhs-N@c
    squared = (N * np.linalg.solve(Q,N.T).T).sum(axis=1)
    assert np.max(np.abs(slacks**2-squared)) < 1e-10
    assert np.max(np.abs(N.T@(mu*slacks))) < 1e-10
    assert abs(mu @ squared - m) < 1e-9
    # Deliberately use the original halfspaces, not the row-sum formula.
    if n <= 5:
        v = HalfspaceIntersection(np.column_stack((N,-rhs)), c).intersections
        assert np.max(v @ N.T-rhs) < 1e-8
        dist2 = ((v-c)@Q*(v-c)).sum(axis=1)
        assert abs(dist2.max()-radius**2) < 1e-8
        tight = v[dist2 >= radius**2-1e-8]
        assert np.max(np.abs(tight-np.rint(tight))) < 1e-8
        assert np.max(np.abs(tight.sum(axis=1)-n*n//4)) < 1e-8
        assert len(tight) == comb(n,n//2)//(1 if n%2 else 2)
        print(f"n={n}: Qhull returned {len(v)} vertices, {len(tight)} tight")
    print(f"n={n}: {len(N)} contact equations and balance OK, r={radius:.9f}")


if __name__ == "__main__":
    for n in (3,4,5,6,7,9,12,16):
        audit(n)
    print("PASS")
