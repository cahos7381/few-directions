# Checking the 117 coordinate models

From the repository root, run

```sh
python scripts/critical/check.py
```

Use Python 3.10 or later. The check uses only the standard library and the files in this repository. It needs no Lean installation, build directory or network access. Assertions must be active. The entry point rejects `-O`, `-OO` and equivalent optimization settings.

A successful run checks every row of the [coordinate catalogue](../../research/CriticalCatalogue.md), its groups of repeated order types and the separate [29-point example](../../Odd31/SystemExample29Final.lean). The four lines of output report the totals. A failed test exits with a nonzero status.

## What is recomputed

- [Tables](tables.py) reads the displayed coordinates of the first 110 entries and compares them with the Lean vector lists. The seven remaining formulas are transcribed separately, with checks for changes to the source expressions. The parser expects the current table and literal formats.
- [Geometry](geometry.py) clears denominators and computes determinants in the rational, quadratic and cubic examples. Signs use integer arithmetic and rational enclosures of the positive roots. An unresolved sign fails the check. For entries 111 to 114 the program also checks the [coordinate identities for four historical examples](../../research/Critical.md#earlier-work-and-scope). Each set is tested for its direction count, central symmetry and unique balanced point. A choice of first ray and sign determines a candidate order isomorphism. The program checks every triple, verifies affine extension of each automorphism, counts point orbits and tests whether any two entries of equal order type also agree on parallelism.
- [Segments](segments.py) builds the compatibility graph directly from primitive segments. A complete system uses one segment per direction. For the four failures and the 29-point example, an exact clique search checks both the proposed size and the impossibility of one more segment. A greedy colouring gives an upper bound at each branch.
- [The entry point](check.py) compares the recomputed counts with the Markdown and Lean tables. It checks all 16 subsets of the four field generators against the finite counting formulas.

This is an independent check of finite data. The [proof guide](../../research/Critical.md) explains why the list is exhaustive, why point orbits count deletion classes and which field profiles are possible. Those deductions require the mathematical arguments. The script does not check Lean proofs or historical priority. See [verification](../../VERIFICATION.md) for the formal checks.

Few Directions Project · [Apache 2.0 for code](../../LICENSE-APACHE) · [Contributions and documentation licence](../../README.md#open-research-and-attribution)
