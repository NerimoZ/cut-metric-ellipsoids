# Exact Ellipsoid Bounds for Metric and Cut Polytopes: Resolving Questions of Gartsman and Linial

**nayun (nerimoz)** · 15 December 2026 · preprint 0.1.0

[Zenodo · DOI 10.5281/zenodo.25226663](https://doi.org/10.5281/zenodo.25226663) · [Read the seven-page paper](paper.pdf) · [LaTeX](paper.tex) · [Lean 4](MetricBound.lean) · [Verification log](verification.txt)

For a set of bounded distances, which point lies farthest from the center of the maximum-volume inscribed ellipsoid, in the ellipsoid's own norm? The proposed answer is a **balanced cut**. Split the points as evenly as possible, set distances within each part to zero and distances across the two parts to one. The proof covers every finite size $n\ge3$, including odd sizes.

The second part compares the optima on the inscribed and enclosing ellipsoids of the cut polytope with the Max-Cut optimum. It gives exact worst-case ratios for these estimates and a constructive algorithm for rational weights.

## Relation to Erald Cala’s earlier proof

On 5 December 2026, Erald Cala published [*The inradius of the cut polytope and its closest facets*](https://doi.org/10.5281/zenodo.24856095). He proved both Deza–Laurent–Poljak conjectures discussed here (3.3 and 3.9), including the sharp signed Max-Cut bound, its equality cases, the inradius and the classification of the closest facets.

The proofs on pages 4–5 overlap with Cala’s argument. Both identify two sign variables up to a sign and apply Cauchy–Schwarz to a matrix built from one row. Cala uses induction on nonnegative quadratic functions. Our formulation selects a strict contraction at each step, yielding the algorithm on page 7. The exact dilation for bounded metrics (pages 2–3) and the sharp support-value ratios (pages 5–6) address the questions of Gartsman and Linial.

## Results and sources

| Question | Result in the paper | Pages |
|---|---|---|
| [Gartsman and Linial, Theorem 1.3 and §4](https://doi.org/10.1007/s00454-024-00703-4) | Scalar characterization of the inner ellipsoid of the bounded metric polytope, exact dilation and all farthest points | 2–3 |
| [Deza, Laurent and Poljak, Conjecture 3.9](https://pure.uvt.nl/ws/files/1216097/ConeIII.pdf#page=11) | Signed Max-Cut bound by a strict contraction, with equality classified | 4 |
| [Conjecture 3.3 in the same paper](https://pure.uvt.nl/ws/files/1216097/ConeIII.pdf#page=9) | Only triangle facets are closest to the barycenter. This determines the inner radius | 5 |
| [Gartsman and Linial, §4](https://doi.org/10.1007/s00454-024-00703-4) | Both extremal cut ellipsoids and sharp comparisons of their optima with Max-Cut | 5–6 |
| Constructive form | Polynomial-bit algorithm for rational weights, plus a five-vertex example | 7 |

The bounded metric polytope here uses triangle inequalities and the box $[0,1]^m$. Imposing additional perimeter inequalities changes that body. The separate cut polytope is the convex hull of all binary cuts.

### Exact dilation

Write $m=\binom n2$, $f=\lfloor n^2/4\rfloor$, $h=n-2$. Let $t$ be the unique root in $(1,\sqrt 3)$ of

$$
\frac{t(1+t)}{m}\left(\frac{1}{t+1}+\frac{n-1}{t+(2n-2)/h}
+\frac{m-n}{t+(3n-4)/h}\right)=1.
$$

The minimum dilation around the center of the John ellipsoid is

$$
r=\sqrt{mt+f(2-t)(1+t)/t}.
$$

Two bounds on sums of squared row totals meet at the balanced cut. One comes from the triangle inequalities and the other from rounding a single row. The second keeps the integer correction for odd $n$.

### Max-Cut

For edge weights $w$, let $W$ be their sum. The two support values are $\ell=W/2+\|w\|_2/(2\sqrt3)$ and $u=W/2+\sqrt m\|w\|_2/2$. For nonzero nonnegative weights, the sharp minima are

$$
\min \ell/\mathrm{OPT}=\frac12+\frac{1}{2\sqrt{3f}},\qquad
\min \mathrm{OPT}/u=\min\left\{\frac{2}{1+\sqrt m},\frac{4}{3+\sqrt{3m}}\right\}.
$$

For signed weights with positive optimum, both raw guarantees can vanish when the lower estimate is clipped at zero. Relative to the mean of a random cut, both sharp ratios equal $1/\sqrt{3m}$. These comparisons refer to the ellipsoids. The contraction algorithm can return a better cut than its guaranteed bound and does not compute an exact optimum in general.

## Reproduce

Python 3.10+ suffices for the calculator, contraction algorithm and integer tests.

```sh
python bounds.py 3 5 10 100
python verify.py
```

```python
from bounds import signed_cut, squared_bracket
signs, weight = signed_cut(5, {(i,j): 1 for i in range(2) for j in range(2,5)})
assert weight == 6
lo, hi = squared_bracket(5, bits=80)  # rational bounds on r squared
```

The optional numerical audit builds the original halfspace matrix, checks contact equations, and enumerates vertices through five points using Qhull. It requires NumPy and SciPy.

```sh
python -m pip install numpy scipy
python audit.py
```

With Lean 4.19.0 and Mathlib v4.19.0, use the included Lake configuration or run Lean in a matching Mathlib environment.

```sh
lake update
lake exe cache get
lake env lean MetricBound.lean
```

The file checks the all-size quadratic inequality and its equality conditions on three statistics. It uses ordered sums, so its total and energy are twice the paper's $T$ and $S$. Its degree statistic is $D$. The final comparison multiplies the paper's objective by two. The file assumes $n-2<p<2(n-2)$, established for $p=(n-2)t$ on page 2. The matrix certificate, the interpretation of equality as balanced cuts and the cut-polytope proofs are in the paper. Finite tests are supplementary.

Build the PDF with `tectonic paper.tex`. The paper has no external figure or bibliography dependencies.

## Status

This is a research preprint for independent review. The [original contraction note](https://github.com/NerimoZ/just-all-my-researches/blob/8e7e9c5/passive-dnf/adjacent-cut-inradius.md) is the source of the signed-weight argument. AI assistance was substantial in the initial draft, mathematics, formalization, implementation and exposition. No claim of independent peer review or established priority is made.

## Licenses

The [paper](paper.pdf), its [LaTeX source](paper.tex) and the original Markdown documentation are licensed under [CC BY 4.0](LICENSE-CC-BY-4.0.txt). Credit **nayun (nerimoz)**, link to the [license](https://creativecommons.org/licenses/by/4.0/) and indicate any changes.

The original Lean and Python code is licensed under the [MIT License](LICENSE-MIT.txt). Include the copyright and permission notices in copies or substantial portions of the code.
