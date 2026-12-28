# The Sharp Rigidity Theorem for Planar Point Sets with Few Directions

## Contributions

**Human direction.** [@cahos7381](https://github.com/cahos7381) initiated this project, chose the problem of point sets with one interior point from a shortlist, and required a Lean proof and a search for prior work. As the investigation broadened, the maintainer put the sharp $3(n-1)/2$ statement on the research agenda and pressed for an explanation of what happens beyond it.

**AI research.** OpenAI Codex carried out the mathematical investigation across multiple sessions. It searched the literature and public proof repositories, tested constructions, developed the proof and formalized it in Lean. The investigation grew from the one-interior-point case into a reduction to a conic and a classification of the exceptional sets. Codex debugged the formalization, ran the checks, and prepared the manuscript and this repository. Parallel Codex agents examined parts of the argument and compared the statements with their definitions.

**Review status.** This is a research draft. The formal checks concern the Lean statements. The exposition, the match between those statements and the geometric question, and priority remain open to independent review. The development uses existing mathematics, Mathlib and [credited third-party Lean proofs](THIRD_PARTY.md).

[Read the paper](paper/rigidity.pdf) · [Inspect the definitions](Directions/Mantle27LiteralStatement.lean) · [Check the theorem](Directions/JamisonLiteral.lean) · [Reproduce the checks](VERIFICATION.md)

## The theorem

Let $P$ be a set of $n$ points in the real plane, with no three collinear. Let $m$ be the number of distinct **unoriented** directions of lines joining pairs of points. Parallel lines count once, including the vertical direction.

> For all sufficiently large $n$, if $m<3(n-1)/2$, then $P$ is contained in the vertex set of an invertible affine image of a regular **$m$-gon**. For infinitely many $n$, the conclusion fails at equality.

The polygon has exactly as many vertices as there are directions. The proof does not assume convex position or containment in a conic. It establishes the existence of a size threshold without giving a numerical value.

## Why the strict inequality matters

![Two heptagons in each of two configurations. The right-hand pair differs by a quarter turn and includes the centre. A solid radius is parallel to a dashed chord. Both configurations have 21 directions.](paper/families.png)

Take an odd integer $h\ge 3$. Put a regular $h$-gon on the unit circle, add a copy rotated by a quarter turn, and include the centre. In complex coordinates this gives

$$
H_h=\{z\in\mathbb C:z^h=1\},\qquad P=H_h\cup iH_h\cup\{0\}.
$$

The two polygons have no antipodal pair between or within them, so adding the centre creates no collinear triple. To count directions, encode a nonzero vector $v$ by $v/\bar v$. A chord between unit points $x,y$ has code $-xy$. The three types of chords give the disjoint sets $-H_h$, $-iH_h$ and $H_h$. Each has size $h$. The radii have codes $x^2$ in $H_h$ or $-H_h$, so they add no directions.

Thus $n=2h+1$ and $m=3h=3(n-1)/2$. The centre lies inside the convex hull of the other points, so this set cannot be a subset of the vertices of a convex polygon.

The right-hand example has $h=7$. Run `python scripts/sharpness.py` to check both diagrams and the first 50 odd orders using only integer arithmetic.

## What happens beyond the bound?

For every fixed $3/2<c<69880/45961$, the formal development classifies all failures with $m\le cn$ for sufficiently large $n$, depending on $c$. They have $m=3h$ and arise from two explicit families. At equality, failure is possible precisely for sufficiently large $n\equiv3\pmod4$, with one affine equivalence class for each such $n$.

The [classification guide](CLASSIFICATION.md) gives the allowed deletions and the least number of directions of a failure for each large $n$. The [72-page manuscript](paper/rigidity.pdf) proves a positive margin above $3/2$. The [stronger numerical range](Directions/JamisonEscapeClassification.lean) is in Lean.

## Read or verify the proof

- Start with [the coordinate definitions](Directions/Mantle27LiteralStatement.lean). This file imports only Mathlib. The theorem [`Directions.jamison_explicit`](Directions/JamisonLiteral.lean) uses those definitions directly.
- The [paper guide](paper/README.md) maps the geometric argument to page ranges. The key step forces all but at most two points onto a single conic.
- The [Lean index](MODULES.md) links all 2,438 proof modules. The strict theorem and sharpness use 2,036 of them. The wider classification brings in another 402.
- For the machine check, install [elan](https://github.com/leanprover/elan), Git and Python 3.10 or later. From the repository root run

```sh
python scripts/verify.py --cache
lake env lean -DautoImplicit=false scripts/CheckStatement.lean
```

The first command fetches the pinned Mathlib dependencies, builds the library, audits the specified declarations and replays the library in a fresh Lean kernel. See [verification details](VERIFICATION.md) for the additional export checks and logs.

## Context, citation and reuse

The question grew out of [Jamison's work on few slopes](https://doi.org/10.1016/0012-365X%2886%2990012-9). Related results include [Pilatte's theorem and addendum](https://arxiv.org/pdf/1811.01055v5) and [the two-polygon construction of Makhul and Pinchasi](https://arxiv.org/pdf/2110.06179#page=3). See [the source notes](THIRD_PARTY.md) for more detail.

If you use the proof, code or constructions, please cite the version you used and give its commit hash. GitHub can generate a citation from [CITATION.cff](CITATION.cff).

> Few Directions Project. *The Sharp Rigidity Theorem for Planar Point Sets with Few Directions*. Research manuscript and Lean 4 formalization, version 0.1.0, 2026. https://github.com/cahos7381/few-directions

The citation is a scholarly request. No project-wide licence has been selected for this draft. The [third-party files](THIRD_PARTY.md) retain their own licences.

Corrections, earlier references and reproducibility reports are welcome in [Issues](https://github.com/cahos7381/few-directions/issues). Please include the relevant theorem name or manuscript page.
