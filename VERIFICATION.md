# Checking the proofs

**Paper I.** Start with the [definitions](Directions/Mantle27LiteralStatement.lean) next to [the statement with all quantifiers](Directions/JamisonLiteral.lean). The plane is $\mathbb C$ as a real vector space. Vertical lines have slope `none`. A nonzero determinant excludes a collinear triple. Two linearly independent real vectors carry the cosine and sine coordinates of a regular polygon to its affine image.

**Paper II.** [FieldDegree.lean](Directions/FieldDegree.lean) defines feasibility, minimum degree and subsequence in the coordinate formulation. Compare [the progression law](Directions/Staircase/JamisonStaircase.lean), [the fixed-field result](Directions/Arithmetic/Arithmetic28Fields.lean) and the [proof guide](paper/field-degree/README.md). Convexity is an explicit hypothesis for the full staircase. The unrestricted statement has a smaller range.

## Reproduce the checks

Install [elan](https://github.com/leanprover/elan), Git, and Python 3.10 or newer. The checking scripts use the Python standard library. Run these commands in a fresh checkout.

```sh
git clone https://github.com/cahos7381/few-directions.git
cd few-directions
python scripts/verify.py --cache
lake env lean -DautoImplicit=false scripts/CheckStatement.lean
lake env lean -DautoImplicit=false scripts/CheckFieldDegree.lean
lake env lean -DautoImplicit=false scripts/CheckFieldSupplement.lean
lake env lean -DautoImplicit=false scripts/CheckQuadraticFields.lean
```

The first run needs network access for the toolchain and dependencies. [lean-toolchain](lean-toolchain) pins Lean 4.37.1. [lake-manifest.json](lake-manifest.json) pins Mathlib to [58f6e1a](https://github.com/leanprover-community/mathlib4/commit/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf) and fixes the other package revisions. Subsequent runs can omit `--cache`. The build defaults to six Lean threads if `LEAN_NUM_THREADS` is unset.

### What the commands check

1. [verify.py](scripts/verify.py) reads the proof sources and lockfiles, scans for a short list of disallowed tokens such as `sorry` and `native_decide`, and invokes `lake build`. The scan is a diagnostic. Lean checks the terms.
2. [Check.lean](Check.lean) asks Lean for the axioms used by 7,811 named declarations. The script checks the target list against its digest, requires a result for every target, and accepts only `propext`, `Classical.choice` and `Quot.sound`. The count includes intermediate lemmas.
3. `lake env leanchecker --fresh -v Directions` replays the library in a fresh kernel. For a shorter development cycle, `python scripts/verify.py --quick` omits this step.
4. [CheckStatement.lean](scripts/CheckStatement.lean) derives the two families of failures, the equality case, the allowed counts and the first failure directly in the coordinate vocabulary. It also prints the axioms of the coordinate corollary and seven library declarations.
5. [CheckFieldDegree.lean](scripts/CheckFieldDegree.lean) specializes Paper II to the sample sizes $6j+2$ and $4j+2$ at $3/2$ in general position, and $15j+3$ at $5/3$ in convex position. It prints the dependencies of these three corollaries and six library results.
6. [CheckFieldSupplement.lean](scripts/CheckFieldSupplement.lean) proves the ellipse formula with gap five, the untruncated totient ray on progressions, and the cases $\alpha=1$ and $\alpha\ge2$. It prints six axiom reports.
7. [CheckQuadraticFields.lean](scripts/CheckQuadraticFields.lean) checks the two admissible-order lists, the savings modulo 24 and the comparisons of actual geometric minima in Corollary 8.4. It prints six axiom reports.

The last four scripts import the built library and run separately. Their local corollaries are outside the 7,811-target audit and export. The main results of the two papers are included in [the target list](Check.lean).

### Replay an export

After the build, select one of the paper entry points and its dependencies, or run the full list.

```sh
python scripts/verify_export.py --only Directions.jamison_explicit
python scripts/verify_export.py --only Directions.FieldDegree.staircase
python scripts/verify_export.py
```

[verify_export.py](scripts/verify_export.py) exports the selected declarations and their dependencies once, then passes the same export to six checker configurations. The checkers share the exported input. The export and its auxiliary files use temporary storage and are removed after the run. [ExportList.lean](scripts/ExportList.lean) reads long lists of names from a file to avoid command-line limits. Use `--kernels` followed by one or more checker names to select a subset.

### Checks without Lean

```sh
python scripts/sharpness.py
python scripts/field_degree.py
python scripts/proof_index.py
```

The [integer calculation](scripts/sharpness.py) checks the two 21-direction diagrams and the centred examples of all odd orders from 3 to 101. The [field examples](scripts/field_degree.py) compare two exact order tests for 30,381 budgets, check 31,365 critical budgets and 20,000 replacements, and reproduce the six progression rows, 118 integral witnesses the order-12 exception and 200 quadratic-field comparisons. These finite calculations illustrate formulas within their stated scope.

The [index check](scripts/proof_index.py) follows imports from the public entry points for both papers. It rejects cycles, unreachable files and misplaced modules, and verifies the [alphabetical index](MODULES.md) and [stage guides](Directions/README.md). To refresh the guides after changing the layout or a source heading, run `python scripts/proof_index.py --write` and review the diff.

## Recorded run

On 29 December 2026 the library was built in a separate directory on 64-bit Windows with the pinned dependency packages already present and no local project build cache. After the first `lake build` we synchronized the audit and scripts and ran `python scripts/verify.py` in that directory. The separate export used the same source and lockfile digest in the publication checkout.

| Check | Evidence |
| --- | --- |
| Build of all 2,501 local modules, axiom audit and fresh replay | [Build log](verification/build.txt) |
| Coordinate reformulation and eight axiom reports | [Statement log](verification/statements.txt) |
| Paper II progression examples and nine axiom reports | [Field-degree log](verification/field-degree.txt) |
| Paper II supplementary proofs and six axiom reports | [Supplement log](verification/field-supplement.txt) |
| Paper II quadratic-field comparison and six axiom reports | [Quadratic fields](verification/quadratic-fields.txt) |
| Replay of the 7,811-target export | [Export log](verification/export.txt) |
| Paper I equality examples | [Exact counts](verification/sharpness.txt) |
| Paper II order tests, progressions and lattice witnesses | [Exact arithmetic](verification/field-examples.txt) |

The source digest printed by `verify.py` is

```text
4756ba092a936c88480a848753869689a25e0847b1cb4450570646f0df4d6f31
```

It covers the 2,501 Lean files below `Directions/`, then `Directions.lean`, `Check.lean`, `lean-toolchain`, `lakefile.toml` and `lake-manifest.json` in that order. The script sorts the module paths by case-folded path components, uses forward slashes, reads UTF-8 with normalized line endings, and hashes each relative path and text separated and terminated by zero bytes. The separate scripts, manuscripts and logs are outside this digest. The Git commit identifies the whole repository.

The [previous verification record](https://github.com/cahos7381/few-directions/tree/b45eddefb6f08013c71b20d077cc06fc53794f9e/verification) remains available at the source revision for Paper I.

The checks concern formal declarations. The correspondence with the prose, historical priority and independent mathematical review are separate questions. The general-position size threshold in Paper I and the one in Paper II, Theorem 7.1, are existential. Paper II, Theorems 4.1 and 7.3, have explicit size hypotheses.
