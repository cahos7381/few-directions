# Critical square roots on the circle and prescribed planar directions

**Few Directions Project · Companion note · 28 December 2026**

[Manuscript, 11 pages](ambiguity.pdf) · [LaTeX](ambiguity.tex) · [Figure source](supports.tex) · [Lean entry point](../../Addenda/Results/JamisonDirectionCount.lean) · [Reproduction results](CHECKS.md)

How many point sets can have exactly the same directions? This note counts affine equivalence classes for a range of prescribed direction sets. Its first step is an independent counting problem on the unit circle.

## Two different counts

**Square roots on the circle.** Let $T$ be a set of $2k-1$ points on the unit circle with no rotational symmetry except the identity. Count all $k$-element subsets $X$ of the circle with $XX=T$, where $XX$ includes every product $xy$ with $x,y\in X$, including squares. The sets $X$ and $-X$ count separately. The recursion uses only $T$.

For $k\ge3$ the maximum is the number of binary words of least period $k$,

$$
M(k)=\sum_{e\mid k}\mu(e)\,2^{k/e}.
$$

Exactly the regular $2k$-gons with one vertex removed attain this maximum, up to rotation. Every other support has at most $2^{1+\lfloor k/3\rfloor}$ roots. The circle theorem allows arbitrary angles.

**Affine classes in the plane.** Encode an unoriented direction by $u=z/\overline z$ for a nonzero complex vector $z$ along it. Let $D$ be the entire prescribed set of codes, $m=|D|>0$, and $h$ the order of its **full** rotational stabilizer. Put $d=m/h$ and $T=\{(-u)^h:u\in D\}$. Count $n$-point sets in the real plane with no three collinear and direction set exactly $D$, up to invertible real affine maps. Convexity is optional.

Theorem 7.1 assumes $m+7\le2n$ and $n>C_0d^3$, with $C_0$ in [equation (5.1)](ambiguity.pdf#page=7). An even $d$ gives no realizations. For $d=2k-1$ the formula includes the possibility of adding the centre of a circle. There are no realizations for $n>kh+1$. For fixed $k\ge3$, $h$ and $n\le kh$ under the same hypotheses, the unique maximizer up to rotation is a regular $2kh$-gon of codes with one equally spaced orbit of size $h$ removed.

**Example.** For $k=9$, $n=9h$ and sufficiently large $h$, the three supports in [Figure 1](ambiguity.pdf#page=2) have 6, 8 and 504 square roots. Their affine counts are 3, 2 and 133. The extra reflection in the second example identifies more roots. Across all supports at these parameters the possible affine counts are $0,1,2,3,133$.

## Lean guide

This note uses the [main Lake project](../../lakefile.toml). After following the [repository build instructions](../../VERIFICATION.md), use `import Addenda.Results.JamisonDirectionCount`. The declarations below are relative to `Directions`.

| Result | Declaration | Source |
| --- | --- | --- |
| Count from the support | `jamison_critical_scan` | [JamisonSupportCount](../../Addenda/Results/JamisonSupportCount.lean) |
| Root maximum and equality | `jamison_critical_square_roots` | [JamisonAmbiguity](../../Addenda/Results/JamisonAmbiguity.lean) |
| Bound on all other supports | `jamison_critical_gap` | [JamisonSupportCount](../../Addenda/Results/JamisonSupportCount.lean) |
| Five rules for positive counts and reflection types | `Bands.Critical.rows_exact` | [Critical28Compute](../../Addenda/Counting/Critical28Compute.lean) |
| Count for the prescribed directions | `jamison_direction_count` | [JamisonDirectionCount](../../Addenda/Results/JamisonDirectionCount.lean) |
| All affine counts and the maximum | `jamison_all_direction_counts`, `jamison_grid_maximum` | [JamisonDirectionCount](../../Addenda/Results/JamisonDirectionCount.lean) |
| Uniqueness up to rotation | `jamison_direction_unique` | [JamisonAmbiguity](../../Addenda/Results/JamisonAmbiguity.lean) |

The hypotheses use [`Corona.Exact`](../../Directions/Arithmetic/Corona28Rigid.lean) for the stabilizer and [`Bands.large`](../../Addenda/Configurations/Bands28Palette.lean) for the size bound. Compare the [realizations and maximizing grid](../../Addenda/Configurations/Bands28Grid.lean) with the [evaluation formula](../../Addenda/Angles/Grid28Evaluate.lean).

## Reproduction

The Python scripts use the standard library and integer residues for rational angles. Run these commands from the repository root with Python 3.10 or later and assertions enabled.

```sh
python pilot/direction_count.py --test
python pilot/critical_spectrum.py --test 300
python pilot/critical_count.py --check 22
```

[direction_count.py](../../pilot/direction_count.py) accepts unoriented angles or compressed labels. Below the size threshold its `scope` field limits the answer to the constructed families. [critical_spectrum.py](../../pilot/critical_spectrum.py) generates attainable counts and witnesses. [critical_count.py](../../pilot/critical_count.py) compares the recursion with direct enumeration through modulus 22. The [check report](CHECKS.md) records the finite tests and their scope.

To rebuild the manuscript, run `tectonic ambiguity.tex` from this directory.

## Sources and credit

The written proof uses Kemperman’s structure theorem in [Lev’s formulation, Theorem 2](https://arxiv.org/pdf/math/0508179#page=8) and [Mann’s theorem on roots of unity](https://doi.org/10.1112/S0025579300005210). For context, [Abboud, Fischer, Safier and Wallheimer](https://arxiv.org/abs/2410.18661) study general sumset recognition. [Bhowmick, Roche-Newton and Warren](https://arxiv.org/abs/2609.15270) give a pinned-angle theorem that implies the circle conclusion for fixed $d$ and sufficiently large $n$.

[@cahos7381](https://github.com/cahos7381) initiated and directed the [Few Directions Project](https://github.com/cahos7381/few-directions) and requested literature comparisons and Lean verification. OpenAI Codex developed the arguments, formalization and scripts and prepared the companion note. The Lean imports include [Google DeepMind’s PaperLib implementation of Kneser’s theorem](../../Directions/Vendor/PaperLib/README.md) and [adapted modules from wispiANt/lean-proofs](../../Directions/Vendor/Bajnok/README.md). See [third-party credits](../../THIRD_PARTY.md) and [NOTICE](../../NOTICE).

The manuscript, figure, documentation and check report use [CC BY 4.0](../../LICENSE-CC-BY). Original Lean and Python code uses [Apache 2.0](../../LICENSE-APACHE). Credit Few Directions Project, retain applicable notices and indicate modifications. Third-party materials retain their own licences.
