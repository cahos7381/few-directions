# Checking the proof

The shortest way to assess what Lean proves is to read the [definitions](Directions/Mantle27LiteralStatement.lean) next to [the statement with all quantifiers](Directions/JamisonLiteral.lean). The plane is $\mathbb C$ as a real vector space. Vertical lines have slope `none`. A nonzero determinant excludes a collinear triple. Two linearly independent real vectors carry the cosine and sine coordinates of a regular polygon to its affine image.

## Reproduce the checks

Install [elan](https://github.com/leanprover/elan), Git, and Python 3.10 or newer. The checking scripts use the Python standard library. Run these commands in a fresh checkout.

```sh
git clone https://github.com/cahos7381/few-directions.git
cd few-directions
python scripts/verify.py --cache
lake env lean -DautoImplicit=false scripts/CheckStatement.lean
```

The first run needs network access for the toolchain and dependencies. [lean-toolchain](lean-toolchain) pins Lean 4.37.1. [lake-manifest.json](lake-manifest.json) pins Mathlib to [58f6e1a](https://github.com/leanprover-community/mathlib4/commit/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf) and fixes the other package revisions. Subsequent runs can omit `--cache`. The build defaults to six Lean threads if `LEAN_NUM_THREADS` is unset.

### What the commands check

1. [verify.py](scripts/verify.py) reads the proof sources and lockfiles, scans for a short list of disallowed tokens such as `sorry` and `native_decide`, and invokes `lake build`. The scan is a diagnostic. Lean checks the terms.
2. [Check.lean](Check.lean) asks Lean for the axioms used by 7,323 named declarations. The script checks the target list against its digest, requires a result for every target, and accepts only `propext`, `Classical.choice` and `Quot.sound`. The count includes intermediate lemmas.
3. `lake env leanchecker --fresh -v Directions` replays the library in a fresh kernel. For a shorter development cycle, `python scripts/verify.py --quick` omits this step.
4. [CheckStatement.lean](scripts/CheckStatement.lean) derives the two families of failures, the equality case, the allowed counts and the first failure directly in the coordinate vocabulary. It also prints the axioms of the coordinate corollary and seven library declarations. This extra file is checked separately from the library.

### Replay an export

After the build, start with the strict theorem and its dependencies or run the full list.

```sh
python scripts/verify_export.py --only Directions.jamison_explicit
python scripts/verify_export.py
```

[verify_export.py](scripts/verify_export.py) exports the selected declarations and their dependencies once, then passes the same export to six checker configurations. The checkers share the exported input. The export and its auxiliary files use temporary storage and are removed after the run. [ExportList.lean](scripts/ExportList.lean) reads long lists of names from a file to avoid command-line limits. Use `--kernels` followed by one or more checker names to select a subset.

### Two checks without Lean

```sh
python scripts/sharpness.py
python scripts/proof_index.py
```

The [integer calculation](scripts/sharpness.py) checks the two 21-direction diagrams and the centred examples of all odd orders from 3 to 101. The [index check](scripts/proof_index.py) follows imports from the two public results. It rejects cycles, unreachable files and misplaced modules, and verifies the [alphabetical index](MODULES.md) and [stage guides](Directions/README.md). To refresh the guides after changing the layout or a source heading, run `python scripts/proof_index.py --write` and review the diff.

## Recorded run

On 28 December 2026 the project was built from source in a separate directory on 64-bit Windows using existing pinned dependency packages and no project build cache. The following files record that run.

| Check | Evidence |
| --- | --- |
| Build of all 2,438 local modules, axiom audit and fresh replay | [Build log](verification/build.txt) |
| Coordinate reformulation and eight axiom reports | [Statement log](verification/statements.txt) |
| Replay of the 7,323-target export | [Export log](verification/export.txt) |
| Equality examples | [Exact counts](verification/sharpness.txt) |

The source digest printed by `verify.py` is

```text
abdd28eba39fa507187ebee70ab8d12477f8555f5ad59c10ff861947d4e5ee02
```

It covers the 2,438 Lean files below `Directions/`, then `Directions.lean`, `Check.lean`, `lean-toolchain`, `lakefile.toml` and `lake-manifest.json` in that order. The script sorts the module paths by case-folded path components, uses forward slashes, reads UTF-8 with normalized line endings, and hashes each relative path and text separated and terminated by zero bytes. The separate scripts, manuscript and logs are outside this digest. The Git commit identifies the whole repository.

These checks address the formal declarations. They do not certify the manuscript, the interpretation of the definitions, or historical priority. The threshold $N$ in the statement is existential.
