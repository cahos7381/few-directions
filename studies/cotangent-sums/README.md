# Triple and Quadruple Representations by Sums of Cotangents at Rational Angles

**Few Directions Project · Paper V · Research draft 0.2 · 29 December 2026**

[Paper, 19 pages](paper/cotangent.pdf) · [LaTeX](paper/cotangent.tex) · [Text](paper/CotangentThree-en.md) · [Lean](CotTrio.lean) · [Verification](verification/replay.log) · [Citation](citation.bib)

## Nonzero sums with at least three representations

For a real number $c$, count the rational pairs $0<r\le t<1$ satisfying

$$
 \cot(\pi r)+\cot(\pi t)=c.
$$

Each unordered pair counts once, and equal arguments are allowed. **Every nonzero $c$ has at most four representations. Exactly 22 values have three, and only $2$ and $-2$ have four.** At $c=0$ there are infinitely many pairs, precisely those with $r+t=1$.

**Four representations.** For $c=2$ the pairs are $(1/4,1/4)$, $(1/12,5/6)$, $(1/6,5/12)$ and $(1/8,5/8)$. Reflecting both arguments about $1/2$ and reordering gives the four pairs at $c=-2$.

**Three representations.** The three rows below give disjoint families of 6, 8 and 8 values, respectively. Let $k$ run through the units modulo $h$. The pair $(a,b)$ means the fractional parts of $ak/h,bk/h$, put in increasing order. Evaluate $c$ on any one of the three pairs in its row. The three pairs give exactly the full solution set at this $c$.

| Row | Order $h$ | First pair | Second pair | Third pair |
| --- | ---: | --- | --- | --- |
| A | 18 | (1,16) | (2,8) | (3,4) |
| B | 30 | (1,28) | (2,14) | (3,5) |
| C | 30 | (4,5) | (2,21) | (3,8) |

For example, $k=1$ in row A gives $c=\csc(\pi/9)$, represented by $(1/18,8/9)$, $(1/9,4/9)$ and $(1/6,2/9)$. Replacing $k$ by $-k$ negates the value of $c$. Together with the two four-pair values this accounts for all 24 nonzero sums with at least three representations.

## Tangents and earlier work

For a regular $h$-gon on the unit circle, let $p$ be a point off the circle on the tangent at a vertex $a$. Count lines through $p$ whose two intersections with the circle are vertices, counted with multiplicity. Each tangent counts as one line. There are at most five such lines in all and at most four after excluding diameters. Five occur exactly when $24\mid h$ and $p=a(1\pm i)$. The five lines then have eight distinct endpoints. After rotating $a$ to $1$, write $p=1+2i/c$. The remaining contact lines, after removing the tangent at $1$, correspond to the representations of $c$ in which both reduced denominators divide $h$.

For fixed reduced denominator $q>2$, [Okada’s theorem](https://doi.org/10.4064/aa-38-4-341-345) gives linear independence over $\mathbb Q$ of the values $\cot(\pi a/q)$ for one representative of each unit residue modulo sign. This implies uniqueness of a nonzero sum’s representation when both arguments must have that reduced denominator. Paper V allows arbitrary reduced denominators. The [related work discussion](paper/CotangentThree-en.md#1-the-two-formulations) also compares the geometry with [Poonen and Rubinstein](https://arxiv.org/abs/math/9508209), [Fu](https://arxiv.org/abs/1905.01510) and [Hubbard](https://arxiv.org/abs/2410.17412).

## Using the statements

The entry point for both classifications is `import CotTrio`. It imports the full `Cotangent` library. This standalone Lake project uses Lean 4.37.1. Its only direct library dependency is Mathlib v4.37.1.

```lean
import CotTrio

#check Cotangent.three_iff
#check Cotangent.count_three
#check Cotangent.at_least_three
#check Cotangent.Trio.read_A
#check Cotangent.Trio.read_B
#check Cotangent.Trio.read_C

#check Cotangent.classification
#check Cotangent.solutions_two
#check Cotangent.solutions_neg_two
#check Cotangent.solutions_zero
#check Cotangent.finite_iff
#check Cotangent.bounded_order
#check Cotangent.tangent_four
#check Cotangent.tangent_total
#check Cotangent.Tangent.five_iff
#check Cotangent.Tangent.endpoints
```

The set `Cotangent.solutions c` uses sorted rational pairs and allows equal angles. The formal tables use a primitive root $w=e^{2\pi i k/h}$ and unordered endpoint pairs. The declarations `read_A`, `read_B` and `read_C` identify the corresponding sorted rational arguments. The theorem `classification` includes finiteness to distinguish its cardinality bound from the convention for infinite sets in `Set.ncard`. In geometry, `weight` counts two per line, including tangents. The input `Chord.Through p x y` is the complex equation of a chord or tangent. Section 8 gives the module map. The [classification file](CotTrio/Classification.lean) states all three-representation results. The [four-representation theorem](Cotangent/CotTheorem.lean) and [tangent pencil](Cotangent/CotPencil.lean) are in the original library.

## Reproduction

Use elan and Git. Run these commands from this directory, which has its own `lakefile.toml` and pinned dependencies.

```sh
lake exe cache get
lake build CotTrio
lake env lean Check.lean
```

The audit accepts only `propext`, `Classical.choice` and `Quot.sound` as axiom dependencies. Use Python 3.10 or later for the optional verifier. The first command prints the inventory and source digest for comparison with [sources.txt](verification/sources.txt). Choose either of the next two commands to rebuild and replay the local modules in a clean directory. The final command also replays the full dependency closure from an empty environment.

```sh
python verify.py --list
python verify.py --jobs 1
python verify.py --jobs 1 --fresh
```

The [recorded run](verification/replay.log) used the pinned dependencies with `--env`. It rebuilt all 63 local modules in a clean directory, audited 823 constants, including 680 theorem constants of which 419 were public, then completed local and full kernel replay. On systems with GNU Coreutils, `sha256sum -c SHA256SUMS` checks the distributed files against the [manifest](SHA256SUMS). The 36 modules of the [previous draft](paper/Cotangent-en.md) are included in the 63. The [earlier check](verification/cotangent.log) covers those 36 modules alone.

Run `python paper/tables.py` with assertions enabled, without `-O`. This calculation uses only the standard library and exact arithmetic. It checks all 64,620 sorted pairs on the grid of denominator 360 and all 300 candidate lines in Figure 1. See [the output](verification/tables.log). The global statements over all rational arguments are proved separately in Lean. The supplied [diagram](paper/pencil.pdf) can be regenerated with ReportLab using `python paper/figure.py`. Run `tectonic paper/cotangent.tex` to rebuild the paper.

## Attribution and licences

[@cahos7381](https://github.com/cahos7381) initiated and directed the [Few Directions Project](https://github.com/cahos7381/few-directions), proposed the original one-interior-point threshold, and requested research and Lean verification. OpenAI Codex developed the arguments and proofs and wrote the draft, with parallel Codex agents working on separate components. Some of the geometric and cyclotomic lemmas were adapted from other parts of the project. See [NOTICE](NOTICE).

The Lean files, Python scripts and build configuration use [Apache 2.0](LICENSE-APACHE). The manuscript, figures, documentation, citation metadata and verification reports use [CC BY 4.0](LICENSE-CC-BY). Credit Few Directions Project, retain notices and identify modifications on reuse. Mathlib and its dependencies retain their own licences. This is a research draft for review. The formal checks cover the encoded statements. Historical priority remains open to independent review.
