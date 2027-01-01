# Linear Bounds on Directions and the Principal Conic

**Few Directions Project · Paper III · Research draft 0.1 · 30 December 2026**

[Paper, 87 pages](linear.pdf) · [Guide to the 21 sections](Guide.md) · [LaTeX](linear.tex) · [Lean](../../Lift30.lean) · [Verification](../../VERIFICATION.md) · [BibTeX](../../citation.bib)

Let $P$ consist of $n$ points in the real plane. Write $m$ for the number of unoriented directions of lines through pairs of distinct points of $P$, counting the vertical direction if present. General position means that no three points are collinear. The main theorems concern sufficiently large $n$. The threshold for the structural upper bound is existential.

## A principal conic at every fixed linear budget

Fix a real $C\ge2$ and put $D=\lfloor C\rfloor$. If $m\le Cn$, the following bounds on the number of points outside one nondegenerate conic are sharp.

| Collinearity assumption | Maximum number of exceptions | Subsets on a conic forced onto the principal conic |
| --- | ---: | --- |
| General position | $2D-2$ | More than $2D+2$ points |
| At most $B$ points per line for a fixed $B\ge3$ | $2D-1$ | More than $2D+3$ points |

The sharp examples have $m=\lfloor Cn\rfloor$ for every $n\ge8D+4$. For integer $C$ they work for every $n\ge4D+3$. These explicit inequalities concern the constructions.

With no restriction on lines, for every fixed $C>0$ and every fixed positive integer $k$, sufficiently large $P$ with $m\le Cn$ contain $k$ points on a possibly degenerate conic. One can take a collinear set or a set in general position on a nondegenerate conic. Take a line if it has $k$ points and otherwise use the fixed bound on collinearity. This includes the question of six points in [Elekes, Conjecture 3.31](https://people.math.sc.edu/laszlo/Elekessurvey.pdf#page=39) and the fixed-size extension discussed in [Solymosi, Conjecture 14 and the following paragraph](https://arxiv.org/pdf/2206.00889#page=11). The size threshold depends on $k$. The [subsequent power theorem](../../research/Power.md) gives at least $n^{\delta(C)}$ points without a line bound. The [Lean proof](../../Power31/PowerMain.lean) extends the result of this paper.

## Below twice the number of points

In general position, $m\le 2n-7$ forces $P$ onto an ellipse with its centre allowed. The next count $2n-6$ already admits counterexamples. For sufficiently large $n$, the least degree $d(n,M)$ of a real number field supporting a configuration with at most $M$ directions obeys a single formula throughout $n\le M\le2n-7$.

$$
 2d(n,M)=\min\{\varphi(h): j,h\ge1,\ n\le jh,\ (2j-1)h\le M\}.
$$

The same minimum holds in general position, in convex position and on an ellipse. The field-degree staircase from the convex case now holds in general position throughout $1<\alpha<2$ for $M=\lfloor\alpha n\rfloor$.

There is also an inverse theorem. Fix an integer $q\ge2$ and $\varepsilon>0$. Write $A=e^{-\gamma}/2$. Assume general position and let the original point set lie in $K^2$ for a real number field $K$ of degree $d$. If

$$
 m\le (2-1/q)n,\qquad \frac{d\log\log n}{An}\le\frac1{q-1}-\varepsilon,
$$

then $n=qh$, $m=(2q-1)h$ for an even $h$, and $K$ is the maximal real subfield of the $h$th cyclotomic field. In a single real affine chart, $P$ consists of the first $q$ rotations of the full regular $h$-gon by consecutive powers of a unit complex number of infinite order. For $p=1,\ldots,q$ the first $p$ layers give nested subsets of the original set with $ph$ points and $(2p-1)h$ directions. Their field degree is minimal for each budget. The result gives existence of a chain. Its common chart is a real affine map. The nested sets themselves retain their original coordinates in $K^2$.

## Reading the proof

A rotating projection gives two order parameters. Passing to stationary limits produces a row of points with constraints on the directions of pairs. Rigidity places its coordinates in a number field. Bounds at the other absolute values obstruct the row. This first forces a positive fraction of the points onto a conic. Overlap estimates then give the sharp constant number of exceptions. The [proof guide](Guide.md) links each part of the argument to Lean.

Names in the next table are relative to `Directions.BandGap.Lift`. The [umbrella module](../../Lift30.lean) imports all the results. In the arithmetic files, `k` in the simultaneous deletion theorem is $q-1$. At several steps theorems are stated for an abstract exclusion hypothesis. The [proved argument `exclude`](../../Lift30/BelowCorollary.lean) specializes the results in `Rank.Projection.Exclusion` to general position. Use `import Lift30` to load the full argument.

| Question | Source and selected entry points |
| --- | --- |
| General position and the ellipse theorem | [Linear](../../Lift30/Linear.lean) · `principal_conic`, `seven_directions` |
| Bounded collinearity, fixed sizes | [CapLinear](../../Lift30/CapLinear.lean) · `bounded_principal`, `elekes_any` |
| Sharp examples and real budgets | [CapSharpInterval](../../Lift30/CapSharpInterval.lean) · `CapSharp.exact_gp`, `CapSharp.exact_cap`. [FanFloor](../../Lift30/FanFloor.lean) · `Fraction.sharp_real`. [FanStrip](../../Lift30/FanStrip.lean) · `CapSharp.floors` |
| Geometric obstruction | [DrawingAll](../../Lift30/DrawingAll.lean), [BelowTwo](../../Lift30/BelowTwo.lean), [RatioObstruction](../../Lift30/RatioObstruction.lean) |
| Finite minima and limits | [PaperFinite](../../Lift30/PaperFinite.lean) · `Drop.finite_minimum`. [StairGeneral](../../Lift30/StairGeneral.lean), [StairLimits](../../Lift30/StairLimits.lean) |
| Simultaneous deletion | [Deletion](../../Lift30/Deletion.lean) · `delete_at_five_thirds`. [DropComplete](../../Lift30/DropComplete.lean), [PaperChain](../../Lift30/PaperChain.lean) · `Drop.sharp_deletion` |

## Companion results

* [Direction spectra and extremal configurations over real fields](companions/Spectra-en.md). The finite criterion in [Spectrum](../../Lift30/Thresholds/Spectrum.lean) works for all direction counts and real subfields. In general position over the rationals or on the integer lattice, one gets every integer from $2n-3$ through $\binom n2$, also $2n-4$ exactly when $2\mid n$ or $6\mid n+1$, and $2n-6$ exactly when $6\mid n$. The [critical configurations](../../Lift30/ArithmeticSharp.lean) cover $m+s=2n$ for nonnegative $s$. Here the field may be given by an affine frame. See also [the fixed-field version](../../Lift30/ArithmeticWindowVerified.lean).
* [Wheels at the first failure of the ellipse theorem](companions/Wheels-en.md). With a fixed line bound $B\ge3$ the optimal constant replacing seven depends on $B$ and parity. The paper gives the first exceptions, their admissible orders and [affine class counts](../../Lift30/Incidence/ArbitraryCensus.lean), with [a gap in one case](../../Lift30/Incidence/ArbitrarySuccessor.lean) and [further consequences](../../Lift30/Incidence/ArbitraryCorollary.lean).
* [Tangent pencils and sharp deletion bounds](companions/TangentPencils-en.md). The [sharp bounds](../../Lift30/ArithmeticSharp.lean) for missing vertices constrain one or two external points. [Paper V](../../studies/cotangent-sums/README.md) contains the independent `Cotangent` library and the complete classification of triple representations.
* [Strict expansion of roots of unity under a projective map](companions/Places-en.md). The [maximum and orders](../../Lift30/Pencils/HalfPlaces.lean) concern a common expansion factor for all pairs in a non-Archimedean valuation. The maximum sizes for residue characteristics $0,2,3$ and $p\ge5$ are $1,4,3,5$, respectively, with the nontrivial value-group qualification explained in the note.

Each companion identifies formal declarations and written consequences. The [common-order results](../../Lift30/Thresholds/JointProfile.lean) and [nested chains](../../Lift30/Thresholds/JointInfinite.lean) compare different transitions at the same layer size. [FringeGlobal](../../Lift30/Thresholds/FringeGlobal.lean) proves the global form of Theorem I in the direction spectra note. The proof terms concern the Lean statements. Their interpretation in the papers, the historical attribution and the scope of the results merit independent mathematical review.

## Relation to the earlier papers

[Paper I](../README.md) forces an affinely regular polygon under a sharp strict bound. Here the object recovered is a conic, even for budgets well above twice the number of points. [Paper II](../field-degree/README.md) gives the finite totient formula in convex position and the first transition in general position. Theorems 2.2 and 19.1 here extend the latter range. Theorem 2.3 recovers a nested chain inside the given set.

The shared library preserves the imports of [the earlier repository](https://github.com/cahos7381/few-directions/tree/99ee99f2bf7614a34c13a33855d873dc65092a61). [Browse the additional modules](../../Lift30/MODULES.md) or start from the [root verification instructions](../../VERIFICATION.md). The independent studies in `studies/` have their own build roots.

Run `tectonic linear.tex` in this directory to build the paper. The included vector drawings can be regenerated with [figures.py](figures.py) and ReportLab.

See the project [contributions](../../README.md#contributions), [licences](../../README.md#open-research-and-attribution), [sources](../../THIRD_PARTY.md) and [notices](../../NOTICE). Cite `FewDirections2026Conic` for the manuscript and `FewDirections2026IntegratedLean` for the formal library.
