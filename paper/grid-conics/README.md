# Extremal Conics in a Square Grid

[Paper](grid.pdf) · [Source](grid.tex) · [Proof guide](../../research/Grid.md) · [Joint Lean theorem](../../Grid31/Grid/GridConics.lean) · [Verification](../../VERIFICATION.md)

Theorem 1.1 treats all nonsingular real conics. Theorem 1.2 requires a nonzero mixed coefficient in the given grid coordinates. Both results include all equality cases for sufficiently large squares. The supplementary argument in Section 10 compares the proof with estimates for squares in arithmetic progressions. The Lean proofs of both theorems use the direct geometric argument.

The source is a single LaTeX file with an inline figure and bibliography. To rebuild the paper from this directory, run `tectonic grid.tex`. The January 2027 draft was built with Tectonic 0.17.0. To check the two statements together after building the library, use `python scripts/research.py claims Grid31` from the repository root.

[Contributions](../../README.md#contributions) · [Sources](../../THIRD_PARTY.md) · [CC BY 4.0](../../LICENSE-CC-BY)
