# Checking the proofs

## What to run

The repository contains **four Lake projects**. The top-level project checks the three main papers together with the supporting material in `Addenda` and `Frontier`. Papers IV and V and the residue-class note each have an independent build. All four use Lean 4.37.1. Their sources and proof records are kept separate, even when two modules share a name.

| Directory | Imports | Local modules, including roots | Evidence |
| --- | --- | ---: | --- |
| [Repository root](FewDirections.lean) | `FewDirections` | 5,533 | [Inventory](verification/sources.txt) · [Build, audit and replay](verification/integrated.txt) |
| [studies/eleven-roots](studies/eleven-roots/README.md) | `Fourteen` | 180 | [Inventory](studies/eleven-roots/verification/sources.txt) · [Record](studies/eleven-roots/verification/replay.log) |
| [studies/cotangent-sums](studies/cotangent-sums/README.md) | `CotTrio` | 63 | [Inventory](studies/cotangent-sums/verification/sources.txt) · [Record](studies/cotangent-sums/verification/replay.log) |
| [studies/residue-directions](studies/residue-directions/README.md) | `Directions` | 29 | [Inventory](studies/residue-directions/verification/sources.txt) · [Record](studies/residue-directions/verification/replay.log) |

For a fast consistency check with Python 3.10 or newer, run `python scripts/check_snapshot.py` at the root. It compares the four inventories, including the normalized source digests, with the recorded runs and checks the three independent file manifests. It does not invoke Lean.

### Rebuild the main project

Install [elan](https://github.com/leanprover/elan) and Git. Starting in a fresh checkout, run

```sh
lake exe cache get
python scripts/verify_all.py --jobs 3 --fresh
```

The [full verifier](scripts/verify_all.py) computes the import closure and rejects missing modules and local sources outside that closure. It scans for a short list of disallowed tokens as a diagnostic, compiles the modules in dependency order in a new directory, and checks [every local constant](CheckAll.lean), including private declarations. Allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. It compares the audited and replayed module sets with the inventory. The option `--fresh` also replays the entire transitive closure from an empty environment. Omitting it retains the local kernel replays.

* Use `--list` for the source inventory only. The main digest contains the sorted module names and texts, the text of `CheckAll.lean` and the three configuration files `lean-toolchain`, `lakefile.toml` and `lake-manifest.json`. The verifier normalizes newlines to LF. The Git commit identifies the scripts, papers and other files.
* Use `--jobs 1` to limit concurrent compiler processes. The optional `--build PATH` retains the resulting Lean objects in a new directory. The verifier normally deletes its temporary build. To use an existing Mathlib installation with `--env`, set `LEAN_PATH` to the external dependencies only. Keep other builds of this project off the search path.
* To use the library interactively, run `lake build`. To build a single target, for example Paper III, use `lake build Lift30`. The [specializations](scripts/CheckPrincipal.lean) can then be run with `lake env lean -DautoImplicit=false scripts/CheckPrincipal.lean`. They derive the six-point statement, the full interval at $5/3$, the [classification extensions](CLASSIFICATION.md#what-paper-iii-adds) and the deficit-three application using the proved geometric inputs. See the [record](verification/principal.txt).

### Rebuild the independent projects

In **each** of the three directories in the table under `studies/`, run

```sh
lake exe cache get
python verify.py --jobs 3 --fresh
```

Each verifier works relative to its own package. See [the three project roots](studies/README.md) for the import conventions. The independent records correspond to the original verified Lean sources, retained with their own checksums. On 30 December 2026 we exported the staged studies from Git, verified all three file manifests, and repeated compilation, the constant audits, local replays and fresh closure replays. All three transcripts matched the saved records after allowing for ordering and timing. The [integer certificates for Paper IV](studies/eleven-roots/README.md#reproduction), [tables for Paper V](studies/cotangent-sums/README.md) and [reconstruction checks](paper/ambiguity/CHECKS.md) can be recomputed separately.

### What the counts mean

The integrated project has 2,502 `Directions` modules, 1,542 `Lift30` modules, 1,137 `Addenda` modules, 351 `Frontier` modules and one common root. These counts include the package roots, reused results, supporting lemmas and vendored sources. The audit records declarations per module. It can count compiler-generated declarations and repeated equation lemmas. The numbers do not count independent mathematical discoveries.

On 30 December 2026 we built all 5,533 local modules in a new directory on 64-bit Windows with Lean 4.37.1. We used six compiler jobs and supplied the pinned external dependencies through `--env`. The [integrated audit](verification/integrated.txt) checked 72,491 constant records, including 59,514 theorem records, of which 34,807 were public.

We also ran the standard `lake build` with the existing cache available. All 13 axiom reports from [CheckPrincipal.lean](scripts/CheckPrincipal.lean) matched the [reports from the clean build](verification/principal.txt).

The [original library](Directions.lean) and its [7,811-target audit](Check.lean) are unchanged. The new Lake configuration changes the digest of the original verification command. The [current check](verification/original-audit.txt) uses the updated configuration. We also reran the four statement checks and both arithmetic examples in this checkout. Their outputs agree with the earlier records below. The [earlier record](#earlier-verification-of-papers-i-and-ii) belongs to the cited revision.

## Locating the statements

**Paper III.** Start with [the section guide](paper/principal-conic/Guide.md), [the coordinate form of the conic result](Lift30/CapLinear.lean), [the finite arithmetic minimum](Lift30/PaperFinite.lean) and [the simultaneous deletion statement](Lift30/PaperChain.lean). The [Frontier guide](Frontier/README.md) records the remaining open questions and the exact hypotheses of the partial results.

**Paper I.** Start with the [definitions](Directions/Mantle27LiteralStatement.lean) next to [the statement with all quantifiers](Directions/JamisonLiteral.lean). The plane is $\mathbb C$ as a real vector space. Vertical lines have slope `none`. A nonzero determinant excludes a collinear triple. Two linearly independent real vectors carry the cosine and sine coordinates of a regular polygon to its affine image.

**Paper II.** [FieldDegree.lean](Directions/FieldDegree.lean) defines feasibility, minimum degree and subsequence in the coordinate formulation. Compare [the progression law](Directions/Staircase/JamisonStaircase.lean), [the fixed-field result](Directions/Arithmetic/Arithmetic28Fields.lean) and the [proof guide](paper/field-degree/README.md). Paper II proves the full staircase in convex position and the first jump in general position. [Paper III](paper/principal-conic/README.md) establishes the full law in general position.

## Reproduce the original checks for Papers I and II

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

1. [verify.py](scripts/verify.py) reads the proof sources and lockfiles, scans for a short list of disallowed tokens such as `sorry` and `native_decide`, and invokes `lake build Directions`. The scan is a diagnostic. Lean checks the terms.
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

The [index check](scripts/proof_index.py) follows imports from the public entry points for Papers I and II and also checks the grouped indexes of the additional libraries. It rejects cycles, unreachable files and misplaced modules, and verifies the [alphabetical index](MODULES.md) and [stage guides](Directions/README.md). To refresh the guides after changing the layout or a source heading, run `python scripts/proof_index.py --write` and review the diff.

### Optional checks and earlier methods

The [single-tail rotation estimate](scripts/rotation/README.md) is an appendix to Paper I. It improves a constant in that method and bounds the remaining improvement possible in that family of tests. Its three files are standalone clients of the original library. The [record](verification/rotation.txt) covers exact rational inequalities, twelve axiom checks and local replays. Run the following commands from the root after building `Directions`.

```sh
python scripts/rotation/bounds.py
lake env python scripts/rotation/verify.py
python pilot/escape28.py
python pilot/telescope.py
```

The final two computations concern a different limitation of the method, described in [Addenda](Addenda/README.md#auxiliary-methods-and-their-limits). The certificate in [TelescopeNet](Addenda/Asymptotics/TelescopeNet.lean) also belongs to the main kernel replay.

## Earlier verification of Papers I and II

For [version 0.3.0](https://github.com/cahos7381/few-directions/tree/99ee99f2bf7614a34c13a33855d873dc65092a61) on 29 December 2026, the library was built in a separate directory on 64-bit Windows with the pinned dependency packages already present and no local project build cache. After the first `lake build` we synchronized the audit and scripts and ran `python scripts/verify.py` in that directory. The separate export used the same source and lockfile digest in the publication checkout.

| Check | Evidence |
| --- | --- |
| Build of 2,501 source modules and the root, axiom audit and fresh replay | [Build log](verification/build.txt) |
| Coordinate reformulation and eight axiom reports | [Statement log](verification/statements.txt) |
| Paper II progression examples and nine axiom reports | [Field-degree log](verification/field-degree.txt) |
| Paper II supplementary proofs and six axiom reports | [Supplement log](verification/field-supplement.txt) |
| Paper II quadratic-field comparison and six axiom reports | [Quadratic fields](verification/quadratic-fields.txt) |
| Replay of the 7,811-target export | [Export log](verification/export.txt) |
| Paper I equality examples | [Exact counts](verification/sharpness.txt) |
| Paper II order tests, progressions and lattice witnesses | [Exact arithmetic](verification/field-examples.txt) |

The original source digest printed by `verify.py` at that revision was

```text
4756ba092a936c88480a848753869689a25e0847b1cb4450570646f0df4d6f31
```

That digest covers the 2,501 Lean files below `Directions/`, then `Directions.lean`, `Check.lean`, `lean-toolchain`, `lakefile.toml` and `lake-manifest.json` in that order. The script sorts the module paths by case-folded path components, uses forward slashes, reads UTF-8 with normalized line endings, and hashes each relative path and text separated and terminated by zero bytes. The separate scripts, manuscripts and logs are outside this digest. The Git commit identifies the whole repository.

The [previous verification record](https://github.com/cahos7381/few-directions/tree/b45eddefb6f08013c71b20d077cc06fc53794f9e/verification) remains available at the source revision for Paper I.

The checks concern formal declarations. The correspondence with the prose, historical priority and independent mathematical review are separate questions. The general-position size threshold in Paper I and the one in Paper II, Theorem 7.1, are existential. Paper II, Theorems 4.1 and 7.3, have explicit size hypotheses.
