# Results and citations

Let $P$ be a set of $n$ points in the real plane with no three collinear. Let $m$ count the unoriented directions determined by pairs of points, including the vertical direction when present. Call $P$ a **failure** if it is not contained in the vertices of an invertible affine image of a regular $m$-gon.

All five results concern sufficiently large $n$. The [manuscript](paper/rigidity.pdf) proves R1–R4. The Lean proof gives the explicit range in R5. The size thresholds are existential.

| Result | Where to cite it in version 0.2.0 |
| --- | --- |
| [R1. Sharp rigidity](#r1-sharp-rigidity) | Theorem 1.1, p. 1 |
| [R2. The two families of failures](#r2-the-two-families-of-failures) | Theorem 16.3, p. 58, with the models in Theorem 16.1, p. 56 |
| [R3. Equality and affine uniqueness](#r3-equality-and-affine-uniqueness) | Corollary 16.4, p. 58 |
| [R4. The first failure and the direction counts](#r4-the-first-failure-and-the-direction-counts) | Theorem 16.5, pp. 58–59 |
| [R5. An explicit classification range](#r5-an-explicit-classification-range) | `Directions.jamison_lossless_classification` in Lean |

## How to cite a result

The [BibTeX file](citation.bib) contains two entries. Both point to the [version 0.2.0 source snapshot](https://github.com/cahos7381/few-directions/tree/b45eddefb6f08013c71b20d077cc06fc53794f9e).

* For R1–R4, use `FewDirections2026Rigidity` with the theorem or corollary number. For example, use `\cite[Theorem~16.5]{FewDirections2026Rigidity}` for the minimum in R4.
* For R5 or a proof checked in Lean, use `FewDirections2026Lean` and name the declaration. If you used a different revision, give its commit.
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
