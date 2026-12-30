# Few Directions

How much of a planar point set can one recover from the directions it determines? The answer depends on the direction budget and on how many points can lie on a line. The first three papers treat the geometry and its arithmetic consequences. Two independent papers study roots of unity and cotangent sums that arise in the analysis of exceptional points.

[Results by theorem](RESULTS.md) · [Lean verification](VERIFICATION.md) · [Citation](#academic-citation) · [Licences](#open-research-and-attribution)

## Papers

| | Manuscript | Proof guide and Lean entry point |
| --- | --- | --- |
| I | [The Sharp Rigidity Theorem for Planar Point Sets with Few Directions](paper/rigidity.pdf) | [Guide](paper/README.md) · [Coordinate statement](Directions/JamisonLiteral.lean) |
| II | [A Staircase Law for the Least Field Degree of Planar Point Sets with Few Directions](paper/field-degree/field-degree.pdf) | [Guide](paper/field-degree/README.md) · [Staircase](Directions/FieldDegree.lean) |
| III | [Linear Bounds on Directions and the Principal Conic](paper/principal-conic/linear.pdf) | [Guide](paper/principal-conic/Guide.md) · [Principal conic](Lift30/CapLinear.lean) · [Deletion](Lift30/PaperChain.lean) |
| IV | [Eleven Roots of Unity Force Fourteen](studies/eleven-roots/paper/eleven.pdf) | [Guide](studies/eleven-roots/README.md) · [Fourteen](studies/eleven-roots/Fourteen.lean) |
| V | [Triple and Quadruple Representations by Sums of Cotangents at Rational Angles](studies/cotangent-sums/paper/cotangent.pdf) | [Guide](studies/cotangent-sums/README.md) · [CotTrio](studies/cotangent-sums/CotTrio.lean) |

**What changed in 0.4.0.** Paper III extends the staircase of Paper II to all fixed $1<\alpha<2$ in general position, including $5/3$. It recovers nested optimal subsets of the original point set under a degree hypothesis. The underlying conic theorem applies to **every fixed linear direction budget**. The [companion results](#companion-results) include exact direction spectra and the first exceptions to the ellipse theorem.

## Contributions

**Human direction.** [@cahos7381](https://github.com/cahos7381) initiated and directed the project, starting with one interior point. The maintainer proposed the sharp $3(n-1)/2$ threshold, requested a Lean proof and a search for earlier work, and asked for a unified relation between direction budgets and limiting field degrees.

**AI research.** OpenAI Codex searched the literature and public proof repositories, tested constructions, developed the arguments, formalized proofs in Lean and prepared the manuscripts, diagrams and verification material. Parallel Codex agents worked on separate parts and compared the statements with their formal definitions.

**Review status.** The manuscripts are research drafts. Lean checks the stated formal results. Independent review of the mathematical exposition, its correspondence with the formal statements and the literature is welcome. The proofs use Mathlib and [credited third-party work](THIRD_PARTY.md).

## Paper I. Sharp rigidity

Let $P$ be a set of $n$ points in the real plane, with no three collinear. Let $m$ count the **unoriented directions** of the lines joining pairs of points. Parallel lines count once, including the vertical direction.

For all sufficiently large $n$, the strict bound

$$
m < \frac{3(n-1)}{2}
$$

forces $P$ to lie among the vertices of an invertible affine image of a **regular $m$-gon**. The polygon has exactly as many vertices as there are directions.

The bound is sharp. For infinitely many $n$, the conclusion fails at equality. The proof assumes neither convex position nor containment in a conic. The size threshold is existential.

## Why the strict inequality matters

![Two pairs of regular heptagons. The right-hand pair differs by a quarter turn and includes the centre. The highlighted radius is parallel to a dashed chord.](paper/families.png)

Both configurations have 21 directions. The right-hand configuration has 15 points, so it attains equality. Its centre is an interior point, which rules out containment in the vertices of any convex polygon.

For every odd $h\ge 3$, take a regular $h$-gon on the unit circle, add a copy rotated by a quarter turn, and include the centre. In complex coordinates this gives

$$
H_h=\{z\in\mathbb C:z^h=1\},\qquad P=H_h\cup iH_h\cup\{0\}.
$$

The two polygons have no antipodal pair between or within them, so adding the centre creates no collinear triple. Encode a nonzero direction vector $v$ by $v/\bar v$. A chord between unit points $x,y$ has code $-xy$. The three types of chords give the disjoint sets $-H_h$, $-iH_h$ and $H_h$. The radii have codes $x^2$ in $H_h$ or $-H_h$, so they add no directions.

Thus $n=2h+1$ and $m=3h=3(n-1)/2$. The [integer calculation](scripts/sharpness.py) checks both diagrams and the 50 odd orders from 3 to 101.

## Beyond the bound

For every fixed $3/2<c<69880/45961$, the Lean development classifies all failures with $m\le cn$ for sufficiently large $n$, depending on $c$. Every failure has $m=3h$ and belongs to one of two explicit families. For sufficiently large $n$, equality can fail precisely when $n\equiv3\pmod4$, with one affine equivalence class for each such $n$.

The [classification guide](CLASSIFICATION.md) gives the permitted deletions and the first direction count at which failure occurs for each large $n$. The [72-page manuscript](paper/rigidity.pdf) proves a positive margin above $3/2$. The [Lean theorem](Directions/JamisonEscapeClassification.lean) supplies the wider numerical interval. Combining the geometric criteria with Paper III gives [all five conclusions through $m\le8n/5$ and the two original shapes throughout $3m<5n$](CLASSIFICATION.md#what-paper-iii-adds).

## Paper II. The field-degree staircase

Fix $n$ and a budget $M$ on the number of directions. Among all $n$ points in convex position with coordinates in a real number field $K$ and at most $M$ directions, minimize the degree of $K$ over the rationals. Write $d(n,M)$ for this minimum. The field can vary with the sample.

For $1<\alpha<2$ fixed, put $r=1/(2-\alpha)$ and $A=e^{-\gamma}/2$, where $\gamma$ is Euler's constant. The set of all finite subsequential limits is

$$
\operatorname{Cl}_{n\to\infty}\frac{\log\log n}{n}\,d(n,\lfloor\alpha n\rfloor)
=\left[\frac{A}{\lfloor r\rfloor},\frac{A}{\lceil r\rceil-1}\right].
$$

![The normalized degree in units of A has successive levels 1, 1/2 and 1/3. At the first transition, all sample sizes give the interval from 1/2 to 1, while the subsequence 6j+2 gives 3/4 to 1.](paper/field-degree/staircase.png)

Between $2-1/k$ and $2-1/(k+1)$ the sequence converges to $A/k$. At a jump every intermediate height occurs. The [progression law](RESULTS.md#f2-arithmetic-progressions) explains how restricting $n$ can shorten the interval or reduce it to a point.

Paper II establishes this law in convex position and under [two weaker geometric hypotheses](RESULTS.md#f3-the-finite-minimum). It reaches $1<\alpha<69880/45961$ in general position, including the first jump at $3/2$. [Paper III](paper/principal-conic/README.md) extends that range to $1<\alpha<2$. For the complementary problem of a fixed field, see the [periodic minima and lattice results](RESULTS.md#f5-fixed-fields-and-lattice-points).

## Paper III. The principal conic and deletion

Let $m\le Cn$ for a fixed real $C\ge2$ and write $D=\lfloor C\rfloor$. For sufficiently large $n$, one nondegenerate conic contains all but a bounded number of points.

| Assumption | Sharp maximum number of exceptions |
| --- | ---: |
| No three points on a line | $2D-2$ |
| At most $B$ points on any line, for fixed $B\ge3$ | $2D-1$ |

The threshold for this conclusion is existential. The [examples](Lift30/FanStrip.lean) attain exactly $\lfloor Cn\rfloor$ directions at every $n\ge8D+4$.

**With no bound on collinearity**, for each fixed $C>0$ and positive integer $k$, every sufficiently large set with $m\le Cn$ has $k$ points on a possibly degenerate conic. This includes [Elekes's six-point question](https://people.math.sc.edu/laszlo/Elekessurvey.pdf#page=39). The threshold depends on $k$. A bound of the form $n^{\delta(C)}$ is [open here](Frontier/README.md).

In general position, $m\le2n-7$ forces an ellipse with its centre allowed. The next count $2n-6$ admits counterexamples. The [finite minimum](Lift30/PaperFinite.lean) works simultaneously for $n\le M\le2n-7$ once $n$ is sufficiently large.

At a jump $2-1/q$, a [low field degree](paper/principal-conic/README.md#below-twice-the-number-of-points) forces $n=qh$ for even $h$. Inside the given set there are nested subsets of $ph$ points with exactly $(2p-1)h$ directions for every $1\le p\le q$. A single affine chart displays all the layers, and the original coordinates of every subset stay in the same field.

## Independent studies

* **Paper IV.** If a nonmonomial Möbius transformation sends eleven distinct roots of unity to roots of unity, its full torsion domain has fourteen elements. Those eleven inputs determine the fourteen-point set uniquely. Ten admissible inputs already give infinitely many semilinear classes. See the [class counts and comparison with Fu](studies/eleven-roots/README.md).
* **Paper V.** Count rational pairs $0<r\le t<1$ with $\cot(\pi r)+\cot(\pi t)=c$. Exactly 22 nonzero values have three representations. Only $\pm2$ have four. Every other nonzero value has at most two, and zero has infinitely many. The [tables](studies/cotangent-sums/README.md) give the pairs.
* **Technical note.** [Directions between residue classes with missing pairs](studies/residue-directions/README.md) gives a lower bound uniform in the number of classes.

## Companion results

| Question | Read | Code |
| --- | --- | --- |
| Which direction counts are possible over a given real field or the integer lattice? | [Direction spectra and extremal configurations](paper/principal-conic/companions/Spectra-en.md) | [Spectrum](Lift30/Thresholds/Spectrum.lean) |
| What are the first exceptions to the ellipse theorem? | [Wheels](paper/principal-conic/companions/Wheels-en.md) | [Class counts](Lift30/Incidence/ArbitraryCensus.lean) |
| How do tangencies restrict exceptional points? | [Tangent pencils](paper/principal-conic/companions/TangentPencils-en.md) | [Sharp bounds](Lift30/ArithmeticSharp.lean) |
| When does a projective map expand every pair in a valuation? | [Expansion at a place](paper/principal-conic/companions/Places-en.md) | [Orders](Lift30/Pencils/HalfPlaces.lean) |
| How many affine classes realize a prescribed direction set under the symmetry and size hypotheses? | [Critical square roots and reconstruction](paper/ambiguity/README.md) | [Count](Addenda/Results/JamisonDirectionCount.lean) |
| What does the entropy argument of Paper I imply for the Cauchy transform? | [Gradient entropy](paper/entropy/README.md) | [Polar sets](Addenda/Limits/JamisonBandGapTracePolar.lean) |

The [additional results](Addenda/README.md) also cover additive slope estimates, configurations and bounds for auxiliary models. [Work on open problems](Frontier/README.md) records partial results for the power bound and the remaining small torsion domains with no simultaneous antipodes.

## Read or reproduce the proofs

The main Lake project contains [Papers I and II](Directions/README.md), [Paper III and its companions](Lift30/README.md), [additional results](Addenda/README.md) and [partial results](Frontier/README.md). For the combined library use `import FewDirections`. The original `import Directions` remains available. The three [independent builds](studies/README.md) each have their own directory and lockfile.

With [elan](https://github.com/leanprover/elan), Git and Python 3.10 or later, run these commands at the root of a fresh checkout.

```sh
lake exe cache get
python scripts/verify_all.py --jobs 3 --fresh
```

See the [verification guide](VERIFICATION.md) for individual studies, the original 7,811-name audit, [export checks](VERIFICATION.md#replay-an-export) and the recorded runs. The [module indexes](MODULES.md) link short file names in the papers to import paths.

## Open research and attribution

You are welcome to study, use, adapt and share this work, including commercially. The following licences cover different parts of the repository, to the extent that the project holds the relevant rights.

| Material | Licence |
| --- | --- |
| Manuscripts (PDF and LaTeX), figures, Markdown documentation, citation metadata and verification reports | [Creative Commons Attribution 4.0 International (CC BY 4.0)](LICENSE-CC-BY) |
| Lean formalization, Python scripts (including figure generators), build and repository configuration | [Apache License 2.0](LICENSE-APACHE) |
| Third-party code under `Directions/Vendor/` | [Original Apache 2.0 licences and credits](THIRD_PARTY.md#lean-sources) |

**Sharing a paper, figures or documentation.** Credit **Few Directions Project**, link to [this repository](https://github.com/cahos7381/few-directions) where reasonably practicable, identify [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) and indicate any changes. Retain the applicable notices. An adapted figure could carry the following credit.

> Adapted from *The Sharp Rigidity Theorem for Planar Point Sets with Few Directions*, [Few Directions Project](https://github.com/cahos7381/few-directions), [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Colours and labels changed.

**Redistributing software.** Include the Apache 2.0 licence, mark changed files and preserve the applicable notices. The [NOTICE](NOTICE) file identifies the project, repository and upstream sources. Section 4 of the licence describes how to carry those credits into distributed derivatives.

### Academic citation

If your research builds on our results, constructions, proof techniques or formalization, please cite this repository in your publication or project. Identify the version and, where possible, the commit you used. This scholarly request adds no conditions to either licence.

The [results index](RESULTS.md) maps the main results to manuscript pages and Lean entry points. The [BibTeX file](citation.bib) links to the [verified source revision for 0.4.0](https://github.com/cahos7381/few-directions/tree/cad13c74c09315b51aaf369e73af644d99c88528) and the two earlier versions.

* **Paper I** · Few Directions Project (2026). *[The Sharp Rigidity Theorem for Planar Point Sets with Few Directions](paper/rigidity.pdf)*, version 0.2.0. For the explicit interval above $3/2$, cite [the formal classification](RESULTS.md#r5-an-explicit-classification-range).
* **Paper II** · Few Directions Project (2026). *[A Staircase Law for the Least Field Degree of Planar Point Sets with Few Directions](paper/field-degree/field-degree.pdf)*, version 0.3.0. For the dependence on Paper I, see the [proof guide](paper/field-degree/README.md#geometric-inputs).
* **Paper III** · [Linear Bounds on Directions and the Principal Conic](paper/principal-conic/linear.pdf). Cite `FewDirections2026Conic` and, for the shared formal library, `FewDirections2026IntegratedLean`.
* **Papers IV and V** · [Eleven Roots of Unity Force Fourteen](studies/eleven-roots/paper/eleven.pdf) and [Triple and Quadruple Representations by Sums of Cotangents at Rational Angles](studies/cotangent-sums/paper/cotangent.pdf). Each independent study has its own BibTeX entry.

For the project as a whole, use **Cite this repository** on GitHub to copy a citation generated from [CITATION.cff](CITATION.cff).

## Related work and feedback

The first question grew out of [Jamison's work on few slopes](https://doi.org/10.1016/0012-365X%2886%2990012-9). See the [project source notes](THIRD_PARTY.md) and the [comparison with earlier work on directions, cyclotomic fields and totients](paper/field-degree/LITERATURE.md).

Corrections, earlier references and reproducibility reports are welcome in [Issues](https://github.com/cahos7381/few-directions/issues). Please include the relevant theorem name or manuscript page.
