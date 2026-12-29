# Few Directions

## Contributions

**Human direction.** [@cahos7381](https://github.com/cahos7381) initiated the project with the case of one interior point, requested a Lean proof and a search for earlier work, and proposed the sharp $3(n-1)/2$ threshold as a research goal. For Paper II the maintainer asked for a single formula relating a direction budget to all limiting field degrees and proposed a separate paper.

**AI research.** OpenAI Codex searched the literature and public proof repositories, tested constructions, developed the proofs, formalized them in Lean and prepared both manuscripts, the diagrams and the verification material. Parallel Codex agents examined parts of the original research and compared statements with definitions.

**Review status.** Both papers are research drafts. The machine checks concern the formal declarations. Independent review of the mathematics, the correspondence between the papers and the formal statements, and prior work is welcome. The proofs use Mathlib and [credited third-party work](THIRD_PARTY.md).

## Papers

| Question | Manuscript | Guide and Lean entry point |
| --- | --- | --- |
| When do few directions force affine regularity? | I. [The Sharp Rigidity Theorem for Planar Point Sets with Few Directions](paper/rigidity.pdf) | [Page guide](paper/README.md) · [Sharp rigidity](Directions/JamisonLiteral.lean) |
| How small a real number field can realize a set with a given direction budget? | II. [A Staircase Law for the Least Field Degree of Planar Point Sets with Few Directions](paper/field-degree/field-degree.pdf) | [Page guide](paper/field-degree/README.md) · [Staircase](Directions/FieldDegree.lean) |

[Results and citations](RESULTS.md) · [Proof stages](Directions/README.md) · [Verification](VERIFICATION.md) · [Licences and attribution](#open-research-and-attribution)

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

The [classification guide](CLASSIFICATION.md) gives the permitted deletions and the first direction count at which failure occurs for each large $n$. The [72-page manuscript](paper/rigidity.pdf) proves a positive margin above $3/2$. The [Lean theorem](Directions/JamisonEscapeClassification.lean) supplies the wider numerical interval.

## Paper II. The field-degree staircase

Fix $n$ and a budget $M$ on the number of directions. Among all $n$ points in convex position with coordinates in a real number field $K$ and at most $M$ directions, minimize the degree of $K$ over the rationals. Write $d(n,M)$ for this minimum. The field can vary with the sample.

For $1<\alpha<2$ fixed, put $r=1/(2-\alpha)$ and $A=e^{-\gamma}/2$, where $\gamma$ is Euler's constant. The set of all finite subsequential limits is

$$
\operatorname{Cl}_{n\to\infty}\frac{\log\log n}{n}\,d(n,\lfloor\alpha n\rfloor)
=\left[\frac{A}{\lfloor r\rfloor},\frac{A}{\lceil r\rceil-1}\right].
$$

![The normalized degree in units of A has successive levels 1, 1/2 and 1/3. At the first transition, all sample sizes give the interval from 1/2 to 1, while the subsequence 6j+2 gives 3/4 to 1.](paper/field-degree/staircase.png)

Between $2-1/k$ and $2-1/(k+1)$ the sequence converges to $A/k$. At a jump every intermediate height occurs. The [progression law](RESULTS.md#f2-arithmetic-progressions) explains how restricting $n$ can shorten the interval or reduce it to a point.

The full law holds in convex position and under [two weaker geometric hypotheses](RESULTS.md#f3-the-finite-minimum). In arbitrary general position the proved range is $1<\alpha<69880/45961$, including the first jump at $3/2$. The unrestricted second jump at $5/3$ remains open. The paper also gives the [periodic minimum for a fixed field and the lattice case](RESULTS.md#f5-fixed-fields-and-lattice-points).

## Read or reproduce the proofs

| Goal | Start here |
| --- | --- |
| Follow Paper I | [Page guide](paper/README.md) · [Coordinate definitions](Directions/Mantle27LiteralStatement.lean) · [Classification](CLASSIFICATION.md) |
| Follow Paper II | [Page guide and proof dependencies](paper/field-degree/README.md) · [Definitions and theorems](Directions/FieldDegree.lean) · [Literature notes](paper/field-degree/LITERATURE.md) |
| Trace an import | [Eleven proof stages](Directions/README.md) or [all 2,501 modules by name](MODULES.md) |
| Inspect the checks | [Verification guide and recorded runs](VERIFICATION.md) |

With [elan](https://github.com/leanprover/elan), Git and Python 3.10 or later installed, run the following commands in a fresh checkout.

```sh
python scripts/verify.py --cache
lake env lean -DautoImplicit=false scripts/CheckStatement.lean
lake env lean -DautoImplicit=false scripts/CheckFieldDegree.lean
lake env lean -DautoImplicit=false scripts/CheckFieldSupplement.lean
lake env lean -DautoImplicit=false scripts/CheckQuadraticFields.lean
```

The first command builds the library, audits 7,811 declarations and replays the library in a fresh Lean kernel. The separate files check the coordinate classification, three progression examples, the endpoint cases and the comparison of quadratic fields. The [export checks](VERIFICATION.md#replay-an-export) run six checker configurations on the same export.

## Open research and attribution

You are welcome to study, use, adapt and share this work, including commercially. The following licences cover different parts of the repository, to the extent that the project holds the relevant rights.

| Material | Licence |
| --- | --- |
| Manuscripts (PDF and LaTeX), figures, Markdown documentation, citation metadata and verification reports | [Creative Commons Attribution 4.0 International (CC BY 4.0)](LICENSE-CC-BY) |
| Lean formalization, Python scripts (including figure generators for [I](paper/figures.py) and [II](paper/field-degree/figures.py)), build and repository configuration | [Apache License 2.0](LICENSE-APACHE) |
| Third-party code under `Directions/Vendor/` | [Original Apache 2.0 licences and credits](THIRD_PARTY.md#lean-sources) |

**Sharing a paper, figures or documentation.** Credit **Few Directions Project**, link to [this repository](https://github.com/cahos7381/few-directions) where reasonably practicable, identify [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) and indicate any changes. Retain the applicable notices. An adapted figure could carry the following credit.

> Adapted from *The Sharp Rigidity Theorem for Planar Point Sets with Few Directions*, [Few Directions Project](https://github.com/cahos7381/few-directions), [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Colours and labels changed.

**Redistributing software.** Include the Apache 2.0 licence, mark changed files and preserve the applicable notices. The [NOTICE](NOTICE) file identifies the project, repository and upstream sources. Section 4 of the licence describes how to carry those credits into distributed derivatives.

### Academic citation

If your research builds on our results, constructions, proof techniques or formalization, please cite this repository in your publication or project. Identify the version and, where possible, the commit you used. This scholarly request adds no conditions to either licence.

The [results index](RESULTS.md) maps each result to its manuscript page and Lean entry points. The [BibTeX file](citation.bib) pairs each manuscript with its formalization.

* **Paper I** · Few Directions Project (2026). *[The Sharp Rigidity Theorem for Planar Point Sets with Few Directions](paper/rigidity.pdf)*, version 0.2.0. For the explicit interval above $3/2$, cite [the formal classification](RESULTS.md#r5-an-explicit-classification-range).
* **Paper II** · Few Directions Project (2026). *[A Staircase Law for the Least Field Degree of Planar Point Sets with Few Directions](paper/field-degree/field-degree.pdf)*, version 0.3.0. For the dependence on Paper I, see the [proof guide](paper/field-degree/README.md#geometric-inputs).

For the project as a whole, use **Cite this repository** on GitHub to copy a citation generated from [CITATION.cff](CITATION.cff).

## Related work and feedback

The first question grew out of [Jamison's work on few slopes](https://doi.org/10.1016/0012-365X%2886%2990012-9). See the [project source notes](THIRD_PARTY.md) and the [comparison with earlier work on directions, cyclotomic fields and totients](paper/field-degree/LITERATURE.md).

Corrections, earlier references and reproducibility reports are welcome in [Issues](https://github.com/cahos7381/few-directions/issues). Please include the relevant theorem name or manuscript page.
