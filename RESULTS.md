# Results and citations

[New results](#research-results-in-050) · [Paper I](paper/rigidity.pdf) · [Paper II](paper/field-degree/field-degree.pdf) · [Paper III](#paper-iii) · [Papers IV and V](#papers-iv-and-v) · [Companions](#companion-results) · [BibTeX](citation.bib) · [How to cite](#how-to-cite-a-result)

## Research results in 0.5.0

The [guides](research/README.md) give the hypotheses and direct links to the formal proofs. Paper numbers I through V refer to the earlier manuscripts. In the first two sections, $m$ counts the unoriented directions determined by pairs of distinct points, including the vertical direction.

### Power bound and the principal conic

For every $C>0$ there exist $\delta>0$ and $N$ such that each set of $n\ge N$ planar points with $m\le Cn$ contains at least $n^\delta$ points on a real conic, allowing a pair of lines. The exponent can depend on the budget. Its optimal value remains open. See [Theorem 1](paper/power-bound/power.pdf#page=1), [the guide](research/Power.md), [`elekes_power`](Power31/PowerMain.lean) and [the projected box examples](Power31/Box/SieveExponent.lean).

[Theorem 2](paper/power-bound/power.pdf#page=2) gives a [stronger dichotomy](Power31/MainStatements.lean) with a uniform exponent for each integer $D\ge1$ over all fixed $C<D+1$. The starting size can depend on $C$. If no line has more than $2D+1$ points, the unique largest conic trace misses at most $2D-1$ points and lies on a nonsingular conic. Otherwise some line contains polynomially many points. The two thresholds can be attained together.

### Critical configurations

For noncollinear sets of odd size $n$, equality $m=n-1$ holds precisely for the [four families with the specified boundary cases](research/Critical.md#the-four-families) and the [117 other affine classes](research/CriticalCatalogue.md). Among these 117, exactly 110 have central symmetry. The largest sporadic example is the $7\times7$ grid. The least integer cutoffs for the four families and for central symmetry are 50 and 14, respectively. See [the sharp thresholds](Critical31/SharpFour.lean), [the full classification](Atlas31/SporadicMain.lean) and [the census](Atlas31/SporadicCensus.lean).

* [Coordinate fields](Odd31/FieldOptimum.lean) and [order types](Odd31/OrderOptimum.lean) measure two different costs. The least degree of a real number field supporting all 117 affine classes is 24. To represent all 109 unlabelled order types by odd critical configurations it is 8.
* A noncollinear even set with $m=n$ has [at most one completion](Odd31/Even/EvenComplete.lean) by a point introducing no direction. For $n\ge14$ there is a [completion](Odd31/Even/EvenCriterion.lean) exactly when the set is centrally symmetric or becomes so upon one deletion. The [33 exceptions](Odd31/EvenException.lean) at smaller sizes are included in the [691 classes](Odd31/Punctures/PunctureCensus.lean) arising by single deletions from sporadic models.
* [Primitive segments](research/Critical.md#primitive-segments) give four obstructions among odd equality cases. A [29-point example](Odd31/SystemExample29Final.lean) outside the equality cases gives a separate obstruction. The [independent table check](scripts/critical/README.md) recovers all 117 rows and the additional example.

### Direction excess

For $k\ge2$ baseline points and a finite prescribed set $T$ off the line, let $E_T(k)$ be the minimum of the direction count minus $k+1$, truncated at zero. One may require the baseline to contain $0,1$. The [real uniform gap](Odd31/Real/GapSharp.lean) is equivalent to a real version of Lehmer's problem. The [complex affine statement](Lehmer31/CGMain.lean) and a [plane similarity statement](Lehmer31/ComplexPacking/CGPairs.lean) give equivalences with the full problem. The [precise hypotheses](research/Excess.md) differ. None of the equivalences establishes the conjectured arithmetic gap.

For each integer $d\ge1$, set

$$
J_d(T,k)=\frac{d!}{d^{d-1}}\left(\frac{E_T(k)}k\right)^d
\frac{\log k}{\log\log k}.
$$

* For [fixed $T$](research/Profiles.md), this has a [nonnegative integer limit or tends to infinity](Toric31/ToricQuantized.lean). See also the [real version](Toric31/ToricReal.lean), [complete order classification](Profile31/TypeComplete.lean) and [two-height constants](Profile31/LevelLimit.lean).
* When $T$ can vary with $k$, maximize over $s+1$ points occupying at most $d+1$ heights, where $s\ge2$ and $1\le d\le s$. The [maximum tends to $s-1$](Facets31/FreeMinimax.lean). The [dyadic construction](Toric31/DyadicMaxLimit.lean) retains this value with rational baseline points.
* [One algebraic multiplier](research/Mixed.md) gives an exact limit on another scale. For example, take $T=\{(1,1),(0,1/2),(0,1/t)\}$ for any fixed real transcendental $t$. Then $E_T(k)\sim k\sqrt{2\log 2/\log k}$. See [the real example](Mixed31/MixedRealInteger.lean) and [the general criterion and limit](Mixed31/MixedIntrinsicProfile.lean).

### Grid conics

Let $L$ count the squares in $1,25,\ldots,24N+1$. For all sufficiently large $N$, a nonsingular real conic contains at most $2L$ points of $\{0,\ldots,N\}^2$. The maximum is $2L-2$ when the original mixed coefficient is nonzero. Both bounds are attained, with all equality cases and their lattice traces classified. See [Theorem 1.1, p. 1](paper/grid-conics/grid.pdf#page=1), [Theorem 1.2, p. 2](paper/grid-conics/grid.pdf#page=2), [the joint proof](Grid31/Grid/GridConics.lean) and [the relation to prior arithmetic work](research/Grid.md#relation-to-earlier-work).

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

## Paper III

[Linear Bounds on Directions and the Principal Conic](paper/principal-conic/README.md) proves the full staircase conjectured in Paper II. It also replaces the regular polygon of R1 by a conic when the budget grows. Unless otherwise stated, the structural results hold for sufficiently large $n$. The [guide](paper/principal-conic/Guide.md) follows all 21 sections.

| Result | Cite | Lean entry point |
| --- | --- | --- |
| Principal conic and optimal exceptions | [Theorems 1.1–1.3, pp. 1–2](paper/principal-conic/linear.pdf#page=1) | [Bounded collinearity](Lift30/CapLinear.lean) · [Real budgets](Lift30/FanFloor.lean) · [Examples](Lift30/FanStrip.lean) |
| Any fixed number of points on a possibly degenerate conic | [Corollary 1.4, p. 2](paper/principal-conic/linear.pdf#page=2) | [`elekes_any`](Lift30/CapLinear.lean) · [Six points](scripts/CheckPrincipal.lean) |
| Ellipse with its centre allowed | [Theorem 2.1, p. 3](paper/principal-conic/linear.pdf#page=3) | [`seven_directions`](Lift30/Linear.lean) |
| General-position staircase | [Theorem 2.2, p. 3](paper/principal-conic/linear.pdf#page=3) | [Limits](Lift30/StairLimits.lean) with [`exclude`](Lift30/BelowCorollary.lean) |
| Simultaneous sharp deletion | [Theorem 2.3, p. 4](paper/principal-conic/linear.pdf#page=4) | [`Drop.sharp_deletion`](Lift30/PaperChain.lean) |
| Uniform finite minimum | [Theorem 19.1, p. 76](paper/principal-conic/linear.pdf#page=76) | [`Drop.finite_minimum`](Lift30/PaperFinite.lean) |

**Line bound.** Fix $C\ge2$ and put $D=\lfloor C\rfloor$. For $m\le Cn$ the sharp exception count is $2D-2$ in general position and $2D-1$ with any fixed bound $B\ge3$ on collinearity. The explicit values $4D+3$ for integer budgets and $8D+4$ for real budgets are size bounds for the examples. The threshold for the structural upper bound may depend on $C$ and $B$.

**No line bound.** For every fixed $C>0$ and $k\ge1$, a sufficiently large set with $m\le Cn$ contains $k$ collinear points or $k$ points in general position on a nondegenerate conic. The size threshold depends on $k$. See [the original question and its extensions](THIRD_PARTY.md#the-conic-question). The [later power theorem](research/Power.md) gives a growing subset.

**Relation to F1–F4.** For sufficiently large $n$ the finite formula in F3 holds simultaneously for $n\le M\le2n-7$ in general position. Hence the intervals and limits in F1 and F2 hold for every fixed $1<\alpha<2$. At $5/3$ the unrestricted interval is $[e^{-\gamma}/6,e^{-\gamma}/4]$ in the original normalization.

**The original configuration.** Fix $q\ge2$ and $\varepsilon>0$. Suppose that $P\subset K^2$ is in general position, $K$ is a real number field of degree $d$, $m\le(2-1/q)n$ and $d\log\log n/(An)\le1/(q-1)-\varepsilon$, with $A=e^{-\gamma}/2$. Then $n=qh$ for even $h$, and the first $p$ layers of a common chain give $ph$ original points with $(2p-1)h$ directions for $1\le p\le q$. The prefixes realize the minimum degree. The [theorem](Lift30/PaperChain.lean) uses a single real affine chart and retains the original coordinates in $K$.

## Papers IV and V

| Result | Where to cite it | Lean entry point |
| --- | --- | --- |
| Torsion gap for nonmonomial projectivities | [Paper IV, Theorem 1.1, p. 1](studies/eleven-roots/paper/eleven.pdf#page=1) | [`Fourteen.projective_eleven`](studies/eleven-roots/Fourteen/Eleven.lean) |
| Two prescribed polygons | [Paper IV, Theorem 2.1, p. 2](studies/eleven-roots/paper/eleven.pdf#page=2) | [`Fourteen.coset_eleven`](studies/eleven-roots/Fourteen/Cosets.lean) |
| Unique extremal completion and class counts | [Paper IV, classification and count table](studies/eleven-roots/README.md) | [Completion](studies/eleven-roots/Fourteen/Eleven.lean) · [Counts and the ten-point contrast](studies/eleven-roots/Fourteen/ClassCounts.lean) |
| Four representations of a nonzero cotangent sum | [Paper V, Theorem 1, p. 1](studies/cotangent-sums/paper/cotangent.pdf#page=1) | [`Cotangent.classification`](studies/cotangent-sums/Cotangent/CotTheorem.lean) |
| All 22 values with three representations | [Paper V, Theorem 2, p. 1](studies/cotangent-sums/paper/cotangent.pdf#page=1) | [`three_iff`, `count_three` and the three rows](studies/cotangent-sums/CotTrio/Classification.lean) |

In Paper IV the inputs are unordered sets of roots of unity. A nonmonomial Möbius map sending at least eleven of them to roots of unity has exactly fourteen torsion inputs overall. The eleven inputs determine the full set uniquely. Several maps may realize it. At ten, the finite count in the [table](studies/eleven-roots/README.md) concerns only subsets of extremal sets. All admissible ten-point sets give infinitely many classes. See [earlier work](studies/eleven-roots/README.md#earlier-work) on Fu's upper bound and extremal solutions.

In Paper V the pairs are rational and sorted, $0<r\le t<1$. For $c=\cot(\pi r)+\cot(\pi t)$, the only four-representation values are $2$ and $-2$. The [three rows](studies/cotangent-sums/README.md) account for the 22 triple values. At zero the pairs are exactly those with $r+t=1$.

## Companion results

* [Direction spectra over real fields](paper/principal-conic/companions/Spectra-en.md) includes [the three-direction deficit](Lift30/Thresholds/FringeGlobal.lean) and [the rational and lattice spectra](Lift30/Thresholds/Spectrum.lean). For large $n$, the latter contain every integer from $2n-3$ through $\binom n2$, together with $2n-4$ precisely when $2\mid n$ or $6\mid(n+1)$, and $2n-6$ precisely when $6\mid n$.
* [Wheels](paper/principal-conic/companions/Wheels-en.md), [tangent pencils](paper/principal-conic/companions/TangentPencils-en.md) and [expansion in a valuation](paper/principal-conic/companions/Places-en.md) record the exceptional families, deletion bounds and arithmetic restrictions.
* [Critical square roots and prescribed directions](paper/ambiguity/README.md) counts realizations up to affine equivalence, with size and rotational symmetry hypotheses. [Gradient entropy](paper/entropy/README.md) develops the analytic argument of Paper I and identifies external inputs in its final applications.
* [Additional results](Addenda/README.md) include the one-interior-point minimum, additive growth of ordinary slopes and a limitation of the continuous model. The [residue-class note](studies/residue-directions/README.md) gives a finite bound with missing pairs.
* [Earlier reductions](Frontier/README.md) contribute to the power theorem. The nine- and ten-input classifications without simultaneous antipodes still have unresolved cases.

## How to cite a result

The [BibTeX file](citation.bib) includes the manuscripts, companion notes and their Lean sources. The first pair points to the [version 0.2.0 source snapshot](https://github.com/cahos7381/few-directions/tree/b45eddefb6f08013c71b20d077cc06fc53794f9e). The second pair points to the [version 0.3.0 source snapshot](https://github.com/cahos7381/few-directions/tree/1827eb848effe62845a12e52180a7d4f057c8fdc). The entries for Papers III through V and the accompanying studies link to the [version 0.4.0 source snapshot](https://github.com/cahos7381/few-directions/tree/cad13c74c09315b51aaf369e73af644d99c88528).

For the [0.5.0 results](https://github.com/cahos7381/few-directions/tree/d38440dbffba108376988aa0b7f21a9d25307a15), use `FewDirections2027Power`, `FewDirections2027Critical`, `FewDirections2027Excess` or `FewDirections2027Grid` and give the theorem name or guide section. For the common formalization cite `FewDirections2027Lean` and the Lean declaration.

* For R1–R4, use `FewDirections2026Rigidity` with the theorem or corollary number. For example, use `\cite[Theorem~16.5]{FewDirections2026Rigidity}` for the minimum in R4.
* For R5 or a proof checked in Lean, use `FewDirections2026Lean` and name the declaration. If you used a different revision, give its commit.
* For F1–F5, use `FewDirections2026FieldDegree` with the result number. For instance, use `\cite[Theorem~1.2]{FewDirections2026FieldDegree}` for the progression law. For the Lean proof, use `FewDirections2026FieldDegreeLean` and identify the declaration. Cite R5 as well if you invoke its geometric classification directly.
* For Paper III use `FewDirections2026Conic` and the result number below. For its formalization or the additional modules cite `FewDirections2026IntegratedLean` with the declaration name. Papers IV and V have separate keys `FewDirectionsEleven2026` and `FewDirectionsCotangent2026`.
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

The statement below records the range in the original publication. The [later specialization](CLASSIFICATION.md#what-paper-iii-adds) uses Paper III to reach $m\le8n/5$ for all five clauses. It gives the two original families for $3m<5n$ and a larger list of shapes for $4m<7(n-1)$. Cite `FewDirections2026IntegratedLean` with `PrincipalAudit.classification` or `PrincipalAudit.failure_windows` for these extensions.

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

For each fixed $1<c<69880/45961$ and all sufficiently large $n$ depending on $c$, the same finite minimum holds for arbitrary general position when $n\le M\le cn$. Thus the first jump at $3/2$, its progression law and part of the following plateau hold without convexity. Paper II states the full general-position staircase as [Conjecture 9.1](paper/field-degree/field-degree.tex#L946). [Paper III, Theorem 2.2](paper/principal-conic/linear.pdf#page=3) proves it, including $5/3$.

[Theorem 7.1](paper/field-degree/field-degree.tex#L552) · [Finite reduction](Directions/Staircase/JamisonEscapeWindow.lean#L26) · [Limit formula](Directions/FieldDegree.lean#L114) · [First jump and progressions](Directions/Staircase/JamisonStaircase.lean#L77) · [Geometric input R5](#r5-an-explicit-classification-range)

## F5. Fixed fields and lattice points

For a specified real number field $K$ of degree $d$, the minimum direction count on a conic is $2n-b_K(n)$ for every $n\ge3$. The periodic saving $b_K$ depends on the real cyclotomic traces contained in $K$. The same minimum holds in convex position if $n\ge6\cdot10^{13}$ and $n>2B(d)+1$, where $B(d)$ is the largest positive $h$ with $\varphi(h)\mid 2d$.

For lattice coordinates the saving is $6$ for $n\equiv0\pmod6$, $4$ for residues $2,4,5$ and $3$ for residues $1,3$ in these ranges.

The order of the minima for two quadratic fields can reverse infinitely often. On a conic, $\mathbb Q(\sqrt2)$ needs fewer directions than $\mathbb Q(\sqrt3)$ when $n\equiv7\pmod{24}$. The opposite holds for $n\equiv12\pmod{24}$. The reversal also holds for convex sets once $n\ge6\cdot10^{13}$.

[Theorem 8.1](paper/field-degree/field-degree.tex#L707) · [Corollary 8.2](paper/field-degree/field-degree.tex#L719) · [Saving rules](Directions/Arithmetic/Arithmetic28Formula.lean#L28) · [Conic minimum](Directions/Arithmetic/Arithmetic28Fields.lean#L134) · [Convex minimum](Directions/Arithmetic/Arithmetic28Fields.lean#L171) · [Lattice statements](Directions/Arithmetic/Arithmetic28Minimum.lean#L151) · [Corollary 8.4](paper/field-degree/field-degree.tex#L918) · [Quadratic fields](scripts/CheckQuadraticFields.lean#L307)
