# Eleven Roots of Unity Force Fourteen

**Few Directions Project · Paper IV · Research draft 0.2 · 29 December 2026**

[Paper, 35 pages](paper/eleven.pdf) · [LaTeX](paper/eleven.tex) · [Lean](Fourteen.lean) · [Replay log](verification/replay.log) · [Citation](citation.bib)

Let $F$ be a complex Möbius transformation other than $x\mapsto ax$ or $x\mapsto a/x$ with $a\ne0$. We call such an $F$ nonmonomial. Its torsion domain $D(F)$ consists of the roots of unity $x$ for which $F(x)$ is also a root of unity.

**If $D(F)$ contains at least eleven distinct points, it has exactly fourteen.** Any eleven of these inputs determine the entire set $D(F)$, even when more than one nonmonomial map works.

## What changes at eleven?

A set is *admissible* if it lies in $D(F)$ for some nonmonomial $F$. It is *extremal* if it equals such a $D(F)$ of size fourteen. The table counts unlabelled input sets, with no choice of witnessing map. Projective equivalence allows a complex projectivity. Semilinear equivalence also allows a field automorphism of $\mathbb C$ before that projectivity.

| Number of inputs | Projective classes | Semilinear classes |
| ---: | ---: | ---: |
| 14 | 5 | 2 |
| 13 | 20 | 7 |
| 12 | 140 | 37 |
| 11 | 470 | 111 |
| 10, contained in an extremal set | 1,330 | 292 |
| 10, all admissible sets | Infinitely many | Infinitely many |

* **Sharpness.** For an integer $q\ge3$ and a primitive root $z$ of order $6q$, the graph $x+y=(z+z^{-1})(1+xy)$ has exactly ten torsion inputs, with one exception. At $q=10$ it has fourteen. The ten-point domains represent infinitely many semilinear classes. For $q>10$ they have no extremal completion.
* **Two prescribed polygons.** Write $\mu_h$ for the group of roots of unity of order dividing $h$. For a nonmonomial $F$, nonzero $u,v\in\mathbb C$ and positive integers $h,k$, count the points $x\in u\mu_h$ with $F(x)\in v\mu_k$. At least eleven such matches force $30\mid h$, $30\mid k$ and exactly twelve or fourteen matches. Doubling both orders gives fourteen. If $z\mapsto F(uz)/v$ already has fourteen torsion inputs, eight matches suffice. A seven-match example shows sharpness.
* **Arbitrary projective coordinates.** Two projective copies of extremal sets with ten common points coincide. Nine are possible for inequivalent sets. This statement assumes two extremal completions exist. An admissible ten-point set need not have even one.
* **A missing vertex.** For an admissible set of thirteen inputs, the missing point is $c^2/b$ or $c^6/b^5$ for a suitable pair of inputs $b,c$ in the set. This result and the ten-point overlap theorem appeared in version 0.1 of this draft.

## Earlier work

[Hang Fu, Theorem 3](https://arxiv.org/pdf/1905.01510#page=1) proved the upper bound of fourteen and classified the equality cases for pairs of tuples up to rotations, inversions, permutations and Galois conjugation. In the branch where every $Z_i$ is at least of type one, [Algorithm 40, p. 22](https://arxiv.org/pdf/1905.01510#page=22) also places four parameters in $\frac{1}{30}\mathbb Z/\mathbb Z$ once there are at least eleven matches. Paper IV gives another proof of the bound, studies the full domain $D(F)$ and counts the unlabelled input sets above. See also [Fu’s journal article](https://doi.org/10.1007/s10801-022-01134-1), [Hubbard](https://arxiv.org/abs/2410.17412) and [Beukers and Smyth](https://webhomes.maths.ed.ac.uk/~chris/preprints/beukers_smyth.pdf).

[Poonen and Rubinstein, Table 6](https://arxiv.org/pdf/math/9508209#page=16) give the five-diagonal family underlying the ten-point example. For exterior intersection counts and related Lean proofs, see [regular-polygon-line-arrangements](https://github.com/roiban1344/regular-polygon-line-arrangements#multiplicity-inside-and-outside-the-circle). Priority and the correspondence between the formal statements and manuscript remain open to independent review.

## Proof guide

Import `Fourteen` to access the main declarations.

```lean
import Fourteen

#check Fourteen.projective_eleven
#check Fourteen.completion_iff
#check Fourteen.class_counts
#check Fourteen.no_ten_count
#check Fourteen.coset_eleven
```

All names below are relative to `Fourteen`. The graph in `Form` has equation $(ax+b)y=cx+d$. The declaration `projective_eleven` also states the result in numerator-first coordinates. The finite sets under consideration fit in affine charts.

| Paper | Lean files | Selected declarations |
| --- | --- | --- |
| §§1, 12 | [Eleven](Fourteen/Eleven.lean), [Unpaired](Fourteen/Unpaired.lean), [Paired](Fourteen/Paired.lean), [Gap](Fourteen/Gap.lean) | `projective_eleven`, `completion_iff`, `double_eleven`, `paired`, `paired_torsion`, `unpaired_classification` |
| §§2, 13 | [Cosets](Fourteen/Cosets.lean), [TwoCosets](Fourteen/TwoCosets.lean), [Double](Fourteen/Double.lean), [SharpSeven](Fourteen/SharpSeven.lean) | `coset_eleven`, `Carries.eight`, `Carries.recover`, `sharp_seven` |
| §§1, 14 | [TraceSharp](Fourteen/TraceSharp.lean), [InfiniteTen](Fourteen/InfiniteTen.lean), [ClassCounts](Fourteen/ClassCounts.lean) | `TracePole.trace_counts`, `TracePole.no_finite_list`, `TracePole.infinitely_many`, `class_counts`, `no_ten_count` |
| §§5–7 | [All](Fourteen/All.lean), [Seventh](Fourteen/Seventh.lean), [Gap](Fourteen/Gap.lean) | `projective_fourteen`, `seventh`, `torsion_gap`, `complete_thirteen` |
| §8 | [Weighted](Fourteen/Weighted.lean), [Layers](Fourteen/Layers.lean) | `weighted_bound`, `weighted_all`, `layers` |
| §§9–11 | [Ordinary](Fourteen/Ordinary.lean), [Classify](Fourteen/Classify.lean), [Sufficient](Fourteen/Sufficient.lean) | `Normal.golden`, `Normal.secondary`, `ends_iff` |
| §11 | [Five](Fourteen/Five.lean), [Orbits](Fourteen/Orbits.lean), [Automorphisms](Fourteen/Automorphisms.lean) | `extremal_iff`, `five_classes`, `two_orbits`, `four_automorphisms` |
| §15 | [Specialize](Fourteen/Specialize.lean), [Table](Fourteen/Table.lean), [Packing](Fourteen/Packing.lean), [Ten](Fourteen/Ten.lean) | `Packing.specialize`, `Packing.finite_test`, `extend_ten`, `projective_ten_unique`, `nine_common` |
| §16 | [Puncture](Fourteen/Puncture.lean), [Fill](Fourteen/Fill.lean) | `Admissible13.completion`, `Extremal.fill`, `Carries.complete` |
| §17 | [Twenty](Fourteen/Twenty.lean), [SevenClasses](Fourteen/SevenClasses.lean) | `twenty_classes`, `seven_classes` |

### Appendix A

Here `dom F h` is the finite domain at order $h$. A simultaneous antipode consists of a pair $(x,y)$ and its negative $(-x,-y)$ in the same graph. The equivalence `Panel.Relation` allows rotations and optional inversion of the output. The statements `unpaired_classification`, `unpaired_count` and `unpaired` concern the full graph at a specified order and its double.

| Part | Modules | Selected declarations |
|---|---|---|
| Example and exact membership | `TwelvePanel`, `TwelveExample` | `TwelvePanel.holds`, `TwelvePanel.pairs`, `TwelvePanel.count`, `TwelvePanel.free` |
| Descent and the upper bound | `Signs`, `Mobius` | `Sample.odd`, `descend`, `fourteen` |
| Seven in a column | `SevenSum`, `EqualSum`, `Seventh` | `seven_odd`, `seven_opposite`, `seventh` |
| Cyclotomic criterion | `SixField` through `SixSum` | `Six.criterion`, `six_terms`, `six_quotient` |
| Arithmetic elimination in §A.3.7 | `SixEcho`, `SixSeptic`, `SixPairs` | `Six.no_double_pair`, `Six.no_one_pair`, `Six.no_two_pairs` |
| Three plus three | `MirrorScale`, `TripleFactor`, `TripleLink`, `Triples` | `fourth_torsion`, `Chart.triples` |
| Trace polynomial and splitting | `TwelveTrace`, `TwelveMixed`, `TwelveOrbit`, `TwelvePacket`, `TwelveSplit` | `Panel.trace_polynomial`, `Panel.Sextet.split` |
| Four plus two and projective test | `TwelveProjective`, `TwelveCoefficients`, `TwelveTyped`, `TwelveTypeTwo`, `TwelveTypeOne` | `Panel.Expansion.test`, `Panel.Column.sextet`, `Panel.Column.survivor` |
| Recovery of the involution | `TwelveRelation`, `TwelveCompare`, `TwelveTip`, `TwelveReduction` | `Panel.compare_five`, `Panel.Column.reduce` |
| Opposite diagonal and exponent | `TwelveCells`, `TwelveEndRatio`, `TwelveOrder` | `Panel.Shape.full_diagonal`, `Panel.Shape.phase_ratio`, `Panel.primitive_phase` |
| Classification at the original order | `TwelveCanonical`, `TwelveNormalize`, `Unpaired` | `Panel.Column.canonical`, `Panel.canonical_twice`, `Panel.canonical` |

The proof in Lean uses polynomial multiplicity for a repeated fixed point. The argument in §A.7.2 uses a derivative. In §A.3.7 an integral Bézout identity supplies the formal coprimality check, while reduction modulo eleven suffices on paper.

## Reproduction

This directory is a standalone Lake project with Lean 4.37.1 and Mathlib v4.37.1. Use elan, Git and Python 3.10 or later with assertions enabled. Run `python verify.py --list` in this directory and compare the printed module list and source digest with the [recorded inventory](verification/sources.txt). On systems with GNU Coreutils, `sha256sum -c SHA256SUMS` checks every distributed file against the [manifest](SHA256SUMS).

These commands run a clean build, axiom audit, full kernel replay and independent arithmetic checks.

```sh
lake exe cache get
python verify.py --jobs 3 --fresh
python paper/certificates.py
python paper/panels.py
```

A conventional build is `lake build`. The [verifier](verify.py) checks the import closure, computes the source digest, recompiles the 180 local modules in a new directory and runs the [audit](Check.lean). The only permitted axiom dependencies are `propext`, `Classical.choice` and `Quot.sound`.

The [recorded run](verification/replay.log) used `--env` with the pinned Lean and Mathlib dependencies. Both local kernel replay and full replay from an empty environment passed. The audit counts declarations by module. It checked 2,490 constant records, including 2,100 theorem records. The 1,265 public theorem records have 1,264 distinct names because the generated equation `Fourteen.dom.eq_1` appears in both `Fourteen.TwelveCells` and `Fourteen.TraceCount`.

The independent scripts use Python's standard library. The [first log](verification/arithmetic.log) summarizes all 163,800 triple comparisons and records the orbit counts. The [second](verification/panels.log) includes the two-coordinate restrictions, the sample trace computations and the appendix eliminations. These arithmetic checks complement the formal proof. Lean counts classes by enumerating canonical deletion masks. The first script also enumerates deletion orbits and reports the cycle types used in the paper’s averaging argument.

The figures are included. Run `python paper/figures.py` with ReportLab installed to regenerate them, then `tectonic paper/eleven.tex` to build the manuscript.

## Contributions and licences

[@cahos7381](https://github.com/cahos7381) initiated the [Few Directions Project](https://github.com/cahos7381/few-directions), requested Lean verification and a search for earlier work, and directed continued research. OpenAI Codex and parallel Codex agents developed the arguments, carried out searches, wrote the Lean proofs and prepared the manuscript, diagrams and audit material. Parts of the elementary Lean infrastructure were adapted from the project’s earlier code.

The manuscript, figures, documentation, citation metadata and verification reports use [CC BY 4.0](LICENSE-CC-BY). Credit Few Directions Project, link the project where practicable, identify the licence and indicate changes. Lean and Python sources and build configuration use [Apache 2.0](LICENSE-APACHE). Retain the applicable notices. See [NOTICE](NOTICE).
