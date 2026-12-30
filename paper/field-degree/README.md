# A Staircase Law for the Least Field Degree of Planar Point Sets with Few Directions

**Paper II · Few Directions Project · 29 December 2026 · v0.3.0**

[Read the 16-page paper](field-degree.pdf) · [LaTeX](field-degree.tex) · [Main Lean statements](../../Directions/FieldDegree.lean) · [Results F1–F5](../../RESULTS.md#f1-the-staircase-and-its-inverse) · [Literature notes](LITERATURE.md)

**Contributions and review.** [@cahos7381](https://github.com/cahos7381) set the research direction and asked for the unified relation between direction budgets and limit sets. OpenAI Codex developed the proofs, checked the sources, formalized the results in Lean and prepared this draft. See the [project contribution statement](../../README.md#contributions). Independent mathematical review is welcome.

## The question

Fix $n$ points with no three collinear and allow at most $M$ distinct unoriented directions. How small can the degree of their coordinate field be? The field must be a finite extension of the rationals inside the reals. The field and the points are both chosen in the minimization. The primary model requires convex position.

The finite formula on page 5 compares the costs of possible polygon orders. A single layer of order $h$ costs $\varphi(h)/2$ in the range of the formula. A union of $j$ suitably rotated layers can support $jh$ points within $(2j-1)h$ directions at the same field cost. At $M=\lfloor(2-1/q)n\rfloor$ a new choice $j=q$ appears only when $q$ divides $n$. Its unique order is $n/q$. The arithmetic of this one integer produces the vertical intervals in the graph.

![Between transitions the relative height is 1/k. At the first jump it fills the interval from 1/2 to 1, or a smaller interval after restricting the sample size.](staircase.png)

For example, take the first transition and divide heights by $A=e^{-\gamma}/2$. Along $n=6j+2$ the candidate $n/2$ avoids the prime $3$, raising the lower endpoint from $1/2$ to $3/4$. Along $n=4j+2$ it avoids $2$, leaving only the value $1$.

## Scope

**Later result.** [Paper III](../principal-conic/README.md) proves Conjecture 9.1 of this paper, including the second jump at $5/3$. It gives the finite minimum for general position throughout $n\le M\le2n-7$ for all sufficiently large $n$. The table below describes the original manuscript.

| Model | Result | Range |
| --- | --- | --- |
| Points on an ellipse | Exact minimum degree | $n\ge5$, $n\le M\le2n-5$ |
| Convex position | Exact minimum degree | $n\ge6\cdot10^{13}$, $n\le M\le2n-7$ |
| Large convex subset or nearly full conic | Same finite minimum | Same range, with the conditions in Theorem 7.3 |
| General position alone | Same finite minimum | For each fixed $1<c<69880/45961$, all sufficiently large $n$ and $n\le M\le cn$ |
| Fixed real number field $K$ | Minimum number of directions | On a conic for $n\ge3$, or in convex position under both size conditions of Theorem 8.1 |

In the third row, at least $n-2$ points lie on a conic, or some $v$ points form a convex subset with $v^{10}\ge10^{94}n^7$. The subset can have its own convex hull. In this row it suffices for all directions to be defined over $K$ in a real affine frame.

The full staircase and the progression law hold in the first three models for each **fixed** $1<\alpha<2$. The fourth row includes $3/2$ and excludes $5/3$. Conjecture 9.1 asks for the unrestricted law on the whole interval. Section 6.2 addresses $\alpha=1$ and $\alpha\ge2$ separately.

## From the paper to Lean

Start with [`FieldDegree.Feasible`, `cost`, `normalized` and `LimitOf`](../../Directions/FieldDegree.lean). These quantify over Cartesian coordinates, count the vertical direction and use a strictly increasing subsequence of sample sizes. The Boolean flag `true` requires every point to be an extreme point of the convex hull. The formal definition of `cost` uses `sInf`. The theorems supply actual witnesses in the ranges where the minimum is used.

| Pages | What to check | Sources |
| --- | --- | --- |
| 1–2 | Staircase, progression law and examples | [Literal formula](../../Directions/FieldDegree.lean#L108) · [All steps](../../Directions/Staircase/JamisonStaircase.lean#L46) · [Progressions](../../Directions/Staircase/JamisonStaircase.lean#L66) · [Examples](../../scripts/CheckFieldDegree.lean) |
| 3 | Recovering a real cyclotomic trace from four directions | [Consecutive positions](../../Directions/Arithmetic/Arithmetic28Cross.lean#L172) · [Skipped position](../../Directions/Arithmetic/Arithmetic28Wheel.lean#L35) · [Realizing layers](../../Directions/Arithmetic/Arithmetic28Axes.lean#L122) |
| 4–5 | Geometric reduction and finite minimum | [Ellipse data](../../Directions/Arithmetic/Arithmetic28Conic.lean#L78) · [Orders](../../Directions/Staircase/Stair28Windows.lean) · [Convex minimum](../../Directions/FieldDegree.lean#L120) · [Ellipse version](../../scripts/CheckFieldSupplement.lean#L19) |
| 6 | Mertens product and convergence between jumps | [Product theorem](../../Directions/Arithmetic/Arithmetic28MertensProduct.lean) · [Analytic input](../../Directions/FieldArithmetic.lean) · [Open steps and nonmultiples](../../Directions/Staircase/Stair28Step.lean) |
| 7–8 | Ray of limit values, truncation and inverse graph | [Arithmetic progressions](../../Directions/Staircase/Stair28Products.lean) · [Crossings](../../Directions/Staircase/Stair28Hits.lean) · [Limit sets](../../Directions/Staircase/Stair28Cluster.lean) · [Inverse](../../Directions/Staircase/StaircaseGraph.lean#L172) · [Ray and endpoints](../../scripts/CheckFieldSupplement.lean#L47) |
| 9–10 | General position and the larger geometric class | [General finite minimum](../../Directions/Staircase/JamisonEscapeWindow.lean#L26) · [Larger class](../../Directions/Staircase/Stair28Law.lean) · [First jump](../../Directions/Staircase/JamisonStaircase.lean#L77) |
| 11–14 | Specified field and lattice witnesses | [Periodic rule](../../Directions/Arithmetic/Arithmetic28Formula.lean) · [Lower bound](../../Directions/Arithmetic/Arithmetic28FieldLower.lean) · [Construction](../../Directions/Arithmetic/Arithmetic28Attainment.lean) · [Fixed field](../../Directions/Arithmetic/Arithmetic28Fields.lean) · [Lattice](../../Directions/Arithmetic/Arithmetic28Minimum.lean) |
| 14 | Two quadratic fields whose minima reverse order | [Trace lists](../../scripts/CheckQuadraticFields.lean#L191) · [Period 24 and comparison](../../scripts/CheckQuadraticFields.lean#L244) · [Geometric conclusion](../../scripts/CheckQuadraticFields.lean#L307) |
| 15–16 | Open questions, scope and credits | [Verification](../../VERIFICATION.md) · [References](LITERATURE.md) |

In the progression theorems the formal index `k` is $q-1$. In the analytic modules the symbol $\kappa$ denotes $e^{-\gamma}=2A$. The factor of two comes from passing from a cyclotomic field to its maximal real subfield.

## Two fields of degree two

Corollary 8.4 compares the fields $\mathbb Q(\sqrt2)$ and $\mathbb Q(\sqrt3)$. Their real cyclotomic orders of size at least four are $\{4,6,8\}$ and $\{4,6,12\}$, respectively. The fixed-field minima on a conic go in opposite directions on two infinite progressions.

| Sample size | Over $\mathbb Q$ | Over $\mathbb Q(\sqrt2)$ | Over $\mathbb Q(\sqrt3)$ |
| --- | ---: | ---: | ---: |
| $n=7+24j$ | $2n-3$ | $2n-6$ | $2n-4$ |
| $n=12+24j$ | $2n-6$ | $2n-6$ | $2n-12$ |

The [seven-vertex diagram](missing.pdf) illustrates the two omitted products that give ten directions over $\mathbb Q(\sqrt3)$ at $n=7$. For convex position the same table holds from $n=6\cdot10^{13}$ onward.

## Geometric inputs

This paper can be read separately. For the geometric results imported from [Paper I](../rigidity.pdf), the PDF links to the [version 0.2.0 snapshot](https://github.com/cahos7381/few-directions/tree/b45eddefb6f08013c71b20d077cc06fc53794f9e).

* **Proposition 3.2.** For fixed $c<2$, Solymosi's Theorem 15 supplies a conic containing a positive fraction of the points. [Corollary 2.5](../finite-observations.tex#L292) and [Proposition 15.2](../end-lift.tex#L90) of Paper I reduce to an ellipse and possibly its centre. Convexity rules out the centre. The explicit finite range uses [`seven_of_convex` and `seven_explicit`](../../Directions/Occupancy/ViewBridge.lean).
* **Theorem 7.1.** Paper I, [Theorem 16.3](../end-failure.tex#L127), is sufficient for the first jump. The larger open interval uses [`jamison_lossless_forms`](../../Directions/JamisonEscapeClassification.lean). In the centred family the replacement in Lemma 7.2 preserves the budget and can change the field.
* **Theorem 7.3.** The [near-conic alternatives](../../Directions/Occupancy/HullFull.lean) and [convex subset bound](../../Directions/Occupancy/TenthRatio.lean) feed into the [cyclic model](../../Directions/Occupancy/AllModels.lean). Its [phase and deletion conditions](../../Directions/Occupancy/Cyclic.lean) explain the orbit count on page 10.
* **Theorem 8.1.** The fixed-field problem reaches closer to $2n$. This requires the [four alternatives](../../Directions/Occupancy/Alternatives.lean), the [hyperbola estimate](../../Directions/Occupancy/Five.lean), the [centred ellipse at gap five](../../Directions/Occupancy/GapFive.lean) and the [odd case at gap four](../../Directions/NearMinimum/OddFour.lean).

The written and formal proofs can take different routes. For instance, the formal proof uses a finite geometric reduction throughout. It derives the needed analytic input from the product theorem in factorial form. At $\alpha\ge2$ the paper uses integral parabola points and the supplementary Lean check uses the lattice ellipse construction. The [verification logs](../../VERIFICATION.md#earlier-verification-of-papers-i-and-ii) distinguish the library audit from the separate scripts.

## Reproduction and citation

The three vector figures are included. Run `tectonic field-degree.tex` in this directory to build the PDF. To redraw the figures, use `python figures.py` with ReportLab installed. The optional preview can be reproduced with `pdftoppm -png -singlefile -scale-to 1440 staircase.pdf staircase`.

From the repository root, run `python scripts/field_degree.py` for exact arithmetic examples. See the [verification guide](../../VERIFICATION.md) for the Lean commands. The [arithmetic](../../Directions/Arithmetic/README.md) and [staircase](../../Directions/Staircase/README.md) guides list the new modules.

Please cite **Few Directions Project** and the revision used. The [source snapshot for this version](https://github.com/cahos7381/few-directions/tree/1827eb848effe62845a12e52180a7d4f057c8fdc) is commit `1827eb848eff`. The [BibTeX entries](../../citation.bib) are `FewDirections2026FieldDegree` for the paper and `FewDirections2026FieldDegreeLean` for the formalization. The paper and figures are licensed under [CC BY 4.0](../../LICENSE-CC-BY). Project code, including [the figure generator](figures.py), is licensed under [Apache 2.0](../../LICENSE-APACHE). See the [attribution guide](../../README.md#open-research-and-attribution) and [NOTICE](../../NOTICE).
