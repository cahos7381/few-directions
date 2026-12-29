# Results and citations

[Paper I](paper/rigidity.pdf) · [Paper II](paper/field-degree/field-degree.pdf) · [BibTeX](citation.bib) · [How to cite](#how-to-cite-a-result)

## Paper I. Sharp rigidity

Let $P$ be a set of $n$ points in the real plane with no three collinear. Let $m$ count the unoriented directions determined by pairs of points, including the vertical direction when present. Call $P$ a **failure** if it is not contained in the vertices of an invertible affine image of a regular $m$-gon.

Results R1–R5 concern sufficiently large $n$. The [manuscript](paper/rigidity.pdf) proves R1–R4. The Lean proof gives the explicit range in R5. The size thresholds are existential.

| Result | Where to cite it in version 0.2.0 |
| --- | --- |
| [R1. Sharp rigidity](#r1-sharp-rigidity) | Theorem 1.1, p. 1 |
| [R2. The two families of failures](#r2-the-two-families-of-failures) | Theorem 16.3, p. 58, with the models in Theorem 16.1, p. 56 |
| [R3. Equality and affine uniqueness](#r3-equality-and-affine-uniqueness) | Corollary 16.4, p. 58 |
| [R4. The first failure and the direction counts](#r4-the-first-failure-and-the-direction-counts) | Theorem 16.5, pp. 58–59 |
| [R5. An explicit classification range](#r5-an-explicit-classification-range) | `Directions.jamison_lossless_classification` in Lean |

## Paper II. The least field degree

Here $M$ is an upper bound on the number of directions. The field varies in F1–F4. F5 fixes the field and minimizes the number of directions. See the [paper guide](paper/field-degree/README.md) for definitions, the proof dependencies and the distinction between convex and general position.

| Result | Where to cite it in version 0.3.0 |
| --- | --- |
| [F1. The staircase and its inverse](#f1-the-staircase-and-its-inverse) | Theorem 1.1, p. 1 and Corollary 6.2, p. 8 |
| [F2. Arithmetic progressions](#f2-arithmetic-progressions) | Theorem 1.2, p. 2 and Lemma 6.1, p. 7 |
| [F3. The finite minimum](#f3-the-finite-minimum) | Theorem 4.1, p. 5 and Theorem 7.3, p. 10 |
| [F4. The first jump in general position](#f4-the-first-jump-in-general-position) | Theorem 7.1, p. 9 |
| [F5. Fixed fields and lattice points](#f5-fixed-fields-and-lattice-points) | Theorem 8.1 and Corollary 8.2, p. 11, and Corollary 8.4, p. 14 |

## How to cite a result

The [BibTeX file](citation.bib) separates the two papers from their respective formalizations. The first pair points to the [version 0.2.0 source snapshot](https://github.com/cahos7381/few-directions/tree/b45eddefb6f08013c71b20d077cc06fc53794f9e). The second pair points to the [version 0.3.0 source snapshot](https://github.com/cahos7381/few-directions/tree/1827eb848effe62845a12e52180a7d4f057c8fdc).

* For R1–R4, use `FewDirections2026Rigidity` with the theorem or corollary number. For example, use `\cite[Theorem~16.5]{FewDirections2026Rigidity}` for the minimum in R4.
* For R5 or a proof checked in Lean, use `FewDirections2026Lean` and name the declaration. If you used a different revision, give its commit.
* For F1–F5, use `FewDirections2026FieldDegree` with the result number. For instance, use `\cite[Theorem~1.2]{FewDirections2026FieldDegree}` for the progression law. For the Lean proof, use `FewDirections2026FieldDegreeLean` and identify the declaration. Cite R5 as well if you invoke its geometric classification directly.
* For the whole project, use [Cite this repository](README.md#academic-citation). The [contribution statement](README.md#contributions) describes the human and AI roles and the review status.

## R1. Sharp rigidity

If $2m<3(n-1)$, then $P$ lies among the vertices of an affinely regular $m$-gon. The order of the polygon is exactly the direction count. For infinitely many $n$, equality admits failures.

[Theorem 1.1](paper/intro.tex#L17-L23) · [Coordinate definitions](Directions/Mantle27LiteralStatement.lean) · [`Directions.jamison_explicit`](Directions/JamisonLiteral.lean#L23-L30)

## R2. The two families of failures

There is an absolute $\eta>0$ such that, for $m\le (3/2+\eta)n$, a failure must have $m=3h$. Write $H_h=\{z\in\mathbb C:z^h=1\}$. Up to invertible affine maps, the following choices give exactly the failures in this range.

1. Choose $n$ vertices from $H_h\cup gH_h$, where $|g|=1$ and $1,g^h,g^{2h},g^{3h}$ are pairwise distinct.
2. For odd $h$, take the centre $0$ and any $n-1$ vertices from $H_h\cup iH_h$.

[Theorem 16.3](paper/end-failure.tex#L127-L141) · [Theorem 16.1](paper/end-failure.tex#L11-L32) · [`Directions.jamison_uniform_classification`](Directions/JamisonSharpRigidity.lean#L36-L38) · [`Conclusions.forms`](Directions/Conic/RimSpectrumLimit.lean#L83-L85)

## R3. Equality and affine uniqueness

At $2m=3(n-1)$ a failure exists exactly when $n\equiv 3\pmod 4$. For each such $n$ there is just one affine equivalence class. Its representative is the full second family from R2, with $h=(n-1)/2$.

[Corollary 16.4](paper/end-failure.tex#L143-L160) · [`Conclusions.endpoint`](Directions/Conic/RimSpectrumLimit.lean#L81-L82) · [The two configurations illustrated](paper/families.png)

## R4. The first failure and the direction counts

The smallest number of directions among **all** failures of size $n$ is

$$
T(n)=6\left\lfloor\frac n4\right\rfloor+3\mathbf{1}_{4\nmid n}.
$$

The minimum has no upper cutoff on $m$. Within the range of R2, a failure with exactly $m$ directions exists if and only if $3\mid m$ and $m\ge T(n)$.

[Theorem 16.5](paper/end-failure.tex#L172-L187) · [`Conclusions.counts` and `Conclusions.least`](Directions/Conic/RimSpectrumLimit.lean#L86-L90) · [`Directions.jamison_lossless_counts`](Directions/JamisonEscapeClassification.lean#L41-L46)

## R5. An explicit classification range

Fix any real number $c$ with

$$
\frac32<c<\frac{69880}{45961}.
$$

There is an $N(c)$ such that for $n\ge N(c)$ the classification in R2 and the count criterion in R4 hold throughout $m\le cn$. The manuscript proves the existence of a positive margin above $3/2$. Cite the Lean declaration for this explicit interval. The theorem excludes the upper endpoint and makes no claim of optimality.

[`Directions.jamison_lossless_classification`](Directions/JamisonEscapeClassification.lean#L27-L32) · [Coordinate statement](scripts/CheckStatement.lean#L134-L146) · [Classification guide](CLASSIFICATION.md) · [Verification instructions](VERIFICATION.md)

## F1. The staircase and its inverse

In convex position, let $d(n,M)$ be the least degree of a real number field over which an $n$-point set with at most $M$ directions has coordinates. Put $A=e^{-\gamma}/2$ for Euler's constant $\gamma$. For fixed $1<\alpha<2$ set $r=1/(2-\alpha)$. The finite subsequential limits of $(\log\log n)d(n,\lfloor\alpha n\rfloor)/n$ form the closed interval

$$
\left[\frac{A}{\lfloor r\rfloor},\frac{A}{\lceil r\rceil-1}\right].
$$

For $y>0$, the inverse condition is $\lceil A/y\rceil\le r\le\lfloor A/y\rfloor+1$. At $\alpha=1$ the finite limits form the ray $[A,\infty)$, and for $\alpha\ge2$ the sequence tends to zero.

[Theorem 1.1](paper/field-degree/field-degree.tex#L106) · [Corollary 6.2](paper/field-degree/field-degree.tex#L500) · [`FieldDegree.staircase`](Directions/FieldDegree.lean#L108) · [Inverse law](Directions/Staircase/StaircaseGraph.lean#L172) · [Outer endpoints](scripts/CheckFieldSupplement.lean#L71)

## F2. Arithmetic progressions

At $\alpha=2-1/q$ for an integer $q\ge2$, the limit along $q\nmid n$ is $A/(q-1)$. On $n=q(b+Qj)$, let $E$ be the product of the primes dividing $Q$ but not $b$. The upper endpoint is unchanged. The lower endpoint is the smaller of $A/(q-1)$ and $AE/(q\varphi(E))$. For example, at $3/2$ the sizes $n=6j+2$ give $[3A/4,A]$, while $n=4j+2$ gives only $A$.

[Theorem 1.2](paper/field-degree/field-degree.tex#L142) · [Lemma 6.1](paper/field-degree/field-degree.tex#L435) · [Progression law](Directions/Staircase/JamisonStaircase.lean#L66) · [Untruncated ray](scripts/CheckFieldSupplement.lean#L47) · [Checked examples](scripts/CheckFieldDegree.lean)

## F3. The finite minimum

The minimum degree equals half the smallest $\varphi(h)$ over positive integers $h$ for which some positive integer $j$ satisfies $n\le jh$ and $(2j-1)h\le M$. An ellipse realizes the minimum. The hypotheses are as follows.

* For points on an ellipse, $n\ge5$ and $n\le M\le2n-5$ suffice.
* For convex position, assume $n\ge6\cdot10^{13}$ and $n\le M\le2n-7$. In this range the same formula holds with the weaker requirement that at least $n-2$ points lie on a conic or that some subset of $v$ points is in convex position with $v^{10}\ge10^{94}n^7$. Directions in a real affine frame over the field suffice. All sets must still have no three collinear.

[Theorem 4.1](paper/field-degree/field-degree.tex#L320) · [Theorem 7.3](paper/field-degree/field-degree.tex#L621) · [Convex minimum](Directions/FieldDegree.lean#L120) · [Ellipse minimum](scripts/CheckFieldSupplement.lean#L19) · [Larger class](Directions/Staircase/JamisonStaircase.lean#L29)

## F4. The first jump in general position

For each fixed $1<c<69880/45961$ and all sufficiently large $n$ depending on $c$, the same finite minimum holds for arbitrary general position when $n\le M\le cn$. Thus the first jump at $3/2$, its progression law and part of the following plateau hold without convexity. The full staircase in arbitrary general position is [Conjecture 9.1](paper/field-degree/field-degree.tex#L946).

[Theorem 7.1](paper/field-degree/field-degree.tex#L552) · [Finite reduction](Directions/Staircase/JamisonEscapeWindow.lean#L26) · [Limit formula](Directions/FieldDegree.lean#L114) · [First jump and progressions](Directions/Staircase/JamisonStaircase.lean#L77) · [Geometric input R5](#r5-an-explicit-classification-range)

## F5. Fixed fields and lattice points

For a specified real number field $K$ of degree $d$, the minimum direction count on a conic is $2n-b_K(n)$ for every $n\ge3$. The periodic saving $b_K$ depends on the real cyclotomic traces contained in $K$. The same minimum holds in convex position if $n\ge6\cdot10^{13}$ and $n>2B(d)+1$, where $B(d)$ is the largest positive $h$ with $\varphi(h)\mid 2d$.

For lattice coordinates the saving is $6$ for $n\equiv0\pmod6$, $4$ for residues $2,4,5$ and $3$ for residues $1,3$ in these ranges.

The order of the minima for two quadratic fields can reverse infinitely often. On a conic, $\mathbb Q(\sqrt2)$ needs fewer directions than $\mathbb Q(\sqrt3)$ when $n\equiv7\pmod{24}$. The opposite holds for $n\equiv12\pmod{24}$. The reversal also holds for convex sets once $n\ge6\cdot10^{13}$.

[Theorem 8.1](paper/field-degree/field-degree.tex#L707) · [Corollary 8.2](paper/field-degree/field-degree.tex#L719) · [Saving rules](Directions/Arithmetic/Arithmetic28Formula.lean#L28) · [Conic minimum](Directions/Arithmetic/Arithmetic28Fields.lean#L134) · [Convex minimum](Directions/Arithmetic/Arithmetic28Fields.lean#L171) · [Lattice statements](Directions/Arithmetic/Arithmetic28Minimum.lean#L151) · [Corollary 8.4](paper/field-degree/field-degree.tex#L918) · [Quadratic fields](scripts/CheckQuadraticFields.lean#L307)
