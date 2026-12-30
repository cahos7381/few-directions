# Directions between residue classes with missing pairs

**Few Directions Project · Research note · 29 December 2026**

[Main statement](Directions/RobustCross.lean) · [Root module](Directions.lean) · [Inventory](verification/sources.txt) · [Verification](verification/replay.log) · [Citation](citation.bib)

## A bound uniform in the number of classes

Let $F$ be a field of characteristic zero with an additive, integer-valued non-Archimedean valuation $v$, using $v(0)=+\infty$ in inequalities. Suppose $v(p)=e>0$ for a prime $p$. Take a set $S$ of $N$ distinct points $(x_i,y_i)\in F^2$ with no three collinear and $v(y_i)\ge0$ for each $i$. Let $n$ be an integer with $N\le n$.

Choose centres $z_i\in F$ with $v(x_i-z_i)\ge1$ and $v(z_i-z_j)=0$ whenever $z_i\ne z_j$. Assume there are at least two distinct centres. A class consists of all points with a given centre.

Let $D$ be a finite set of directions covering all but at most $w$ unordered pairs of points in different classes. A direction may be vertical. For a nonnegative integer $t$, suppose that

$$
  2w<(t+1)(t+2),\qquad
  |S\setminus A|>t\quad\text{for every class }A.
$$

Put $j=\lfloor\log_p e\rfloor$. Then

$$
 N\le |D|+2t+p^j+2e\max(0,\lfloor\log_p n\rfloor-j).
$$

See `Directions.MarkedSlope.Drawing.robust_cross` in [RobustCross](Directions/RobustCross.lean), the [plane assumptions](Directions/DirectionChart.lean), the [residue hypothesis](Directions/ResidueDirections.lean) and the [loss function](Directions/ResidueFan.lean). The Lean statement uses symmetric labels. Equal labels on nontrivial pairs imply parallel directions. An exceptional pair may be listed in either orientation, so one entry per omitted unordered pair suffices. Using the actual directions as labels gives the bound above, with no factor depending on the number of classes.

For example, take $n=N$. If $w=o(N^2)$, $e=o(N)$ and every class complement has size at least a fixed positive fraction of $N$, we can take $t=\lceil\sqrt{2w}\rceil=o(N)$ for all sufficiently large $N$, giving $|D|\ge N-o(N)$. Indeed $p^j\le e$ and $\lfloor\log_p N\rfloor-j\le 1+\log_2(N/e)$ when $N\ge e$. This asymptotic consequence is a written argument. The Lean declaration proves the finite estimate.

## Proof map

1. Choose a separating projection that keeps the residue classes. [DirectionChart](Directions/DirectionChart.lean)
2. A bivariate polynomial of degree at most $t$ can be chosen to vanish at every omitted crossing because the dimension is larger than $w$. Its top part gives a common nonzero univariate factor. Interpolate a masked indicator polynomial of degree at most $|D|+t$ for every class. [MissingMask](Directions/MissingMask.lean) and [RobustCross](Directions/RobustCross.lean)
3. Use a test polynomial with prescribed gaps in its Taylor expansion, and count effective roots near the different centres. The resulting bound depends on a binomial valuation estimate. [JetGap](Directions/JetGap.lean), [JetEffective](Directions/JetEffective.lean), [JetMasked](Directions/JetMasked.lean) and [LocalBinomial](Directions/LocalBinomial.lean)

See [ReducedDegree](Directions/ReducedDegree.lean) for a unit binomial condition and [CapBound](Directions/CapBound.lean) for a degree obstruction with extra hypotheses on the reduced configuration. No global conclusion over arbitrary real point sets follows from the local hypotheses alone.

## Standalone build and verification

**Build this note from its own directory.** Its Lake project and the main Few Directions project both use `Directions` as a module root. The note has its own import closure and requires only Mathlib v4.37.1 as a direct library dependency. Import `Directions` here to access the main theorem.

```lean
import Directions

#check Directions.MarkedSlope.Drawing.robust_cross
```

Use elan, Git and Python 3.10 or later. Run `python verify.py --list` and compare its output with the [recorded inventory](verification/sources.txt) to check the module list and source digest. On systems with GNU Coreutils, `sha256sum -c SHA256SUMS` checks the distributed files against the [manifest](SHA256SUMS).

These commands run a clean build, axiom audit and full kernel replay.

```sh
lake exe cache get
python verify.py --jobs 3 --fresh
```

For a conventional Lake build, use `lake build` followed by `lake env lean Check.lean`. The separate verifier compiles 29 modules, including the root module, into a clean output directory. The [audit](Check.lean) covers 645 constants, including 531 theorem constants, 274 of them public. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. The verifier requests local kernel replay, and `--fresh` adds a replay of the complete import closure in an empty environment. Both replays passed in the [recorded run](verification/replay.log), which used `--env` with the pinned Lean 4.37.1 and Mathlib dependencies.

## Credit and status

[@cahos7381](https://github.com/cahos7381) initiated and directed the [Few Directions Project](https://github.com/cahos7381/few-directions) and requested literature comparisons and Lean verification. OpenAI Codex and parallel Codex agents developed the arguments and wrote the proofs and documentation. This research note is open for review. The formal checks cover the encoded statements. Their interpretation and historical priority remain open to independent review.

Lean and Python files and configuration use [Apache 2.0](LICENSE-APACHE). The note, documentation, citation metadata and verification reports use [CC BY 4.0](LICENSE-CC-BY). Retain applicable notices, credit the Few Directions Project and indicate changes. The external libraries retain their own licences. See [NOTICE](NOTICE).
