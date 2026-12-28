# The Sharp Rigidity Theorem for Planar Point Sets with Few Directions

## Contributions

**Human direction.** [@cahos7381](https://github.com/cahos7381) initiated the project, chose the starting problem about point sets with one interior point, and requested a Lean proof and a search for prior work. The maintainer then proposed the sharp $3(n-1)/2$ threshold as a research goal and asked what happens beyond it.

**AI research.** OpenAI Codex carried out the mathematical investigation across multiple sessions. It searched the literature and public proof repositories, tested constructions, developed the proof, formalized it in Lean, ran the checks and wrote the manuscript. Parallel Codex agents examined parts of the argument and compared the statements with their definitions.

**Review status.** This is a research draft. The verification covers the formal declarations. The exposition, its correspondence with the geometric problem and the question of priority remain open to independent review. The proof uses Mathlib and [credited third-party work](THIRD_PARTY.md).

[Read the paper](paper/rigidity.pdf) · [Results and citations](RESULTS.md) · [Inspect the definitions](Directions/Mantle27LiteralStatement.lean) · [Read the theorem](Directions/JamisonLiteral.lean) · [Browse the proof](Directions/README.md) · [Verify the results](VERIFICATION.md) · [Licences and citation](#open-research-and-attribution)

## The theorem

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

## Read or reproduce the proof

| Goal | Start here |
| --- | --- |
| Follow the geometry | [Manuscript guide by page](paper/README.md) |
| Check the quantifiers | [Coordinate definitions](Directions/Mantle27LiteralStatement.lean) and [`Directions.jamison_explicit`](Directions/JamisonLiteral.lean) |
| Trace the argument in Lean | [Nine proof stages](Directions/README.md) or [all 2,438 modules by name](MODULES.md) |
| Examine the machine checks | [Verification guide and recorded runs](VERIFICATION.md) |

With [elan](https://github.com/leanprover/elan), Git and Python 3.10 or later installed, run the following commands in a fresh checkout.

```sh
python scripts/verify.py --cache
lake env lean -DautoImplicit=false scripts/CheckStatement.lean
```

The first command builds the library, checks the axiom dependencies of 7,323 declarations and replays the library in a fresh Lean kernel. The second checks the classification in coordinate language. See the [export checks](VERIFICATION.md#replay-an-export) for six further checker configurations.

## Open research and attribution

You are welcome to study, use, adapt and share this work, including commercially. The following licences cover different parts of the repository, to the extent that the project holds the relevant rights.

| Material | Licence |
| --- | --- |
| Manuscript (PDF and LaTeX), figures, Markdown documentation, citation metadata and verification reports | [Creative Commons Attribution 4.0 International (CC BY 4.0)](LICENSE-CC-BY) |
| Lean formalization, Python scripts (including [the figure generator](paper/figures.py)), build and repository configuration | [Apache License 2.0](LICENSE-APACHE) |
| Third-party code under `Directions/Vendor/` | [Original Apache 2.0 licences and credits](THIRD_PARTY.md#lean-sources) |

**Sharing the paper, figures or documentation.** Credit **Few Directions Project**, link to [this repository](https://github.com/cahos7381/few-directions) where reasonably practicable, identify [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) and indicate any changes. Retain the applicable notices. An adapted figure could carry the following credit.

> Adapted from *The Sharp Rigidity Theorem for Planar Point Sets with Few Directions*, [Few Directions Project](https://github.com/cahos7381/few-directions), [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Colours and labels changed.

**Redistributing software.** Include the Apache 2.0 licence, mark changed files and preserve the applicable notices. The [NOTICE](NOTICE) file identifies the project, repository and upstream sources. Section 4 of the licence describes how to carry those credits into distributed derivatives.

### Academic citation

If your research builds on our results, constructions, proof techniques or formalization, please cite this repository in your publication or project. Identify the version and, where possible, the commit you used. This scholarly request adds no conditions to either licence.

> Few Directions Project (2026). *The Sharp Rigidity Theorem for Planar Point Sets with Few Directions*. Research manuscript and Lean 4 formalization, version 0.2.0. https://github.com/cahos7381/few-directions

The [results index](RESULTS.md) lists the relevant theorem numbers and links to the Lean declarations. The [BibTeX file](citation.bib) has separate entries for the manuscript and the Lean formalization. For the explicit interval above $3/2$, cite [the formal classification](RESULTS.md#r5-an-explicit-classification-range).

For the project as a whole, use **Cite this repository** on GitHub to copy a citation generated from [CITATION.cff](CITATION.cff).

## Related work and feedback

The question grew out of [Jamison's work on few slopes](https://doi.org/10.1016/0012-365X%2886%2990012-9). Related results include [Pilatte's theorem and addendum](https://arxiv.org/pdf/1811.01055v5) and [the two-polygon construction of Makhul and Pinchasi](https://arxiv.org/pdf/2110.06179#page=3). See the [source notes](THIRD_PARTY.md) for more detail.

Corrections, earlier references and reproducibility reports are welcome in [Issues](https://github.com/cahos7381/few-directions/issues). Please include the relevant theorem name or manuscript page.
