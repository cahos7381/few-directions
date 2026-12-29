# Sources and acknowledgements

## Mathematical context

[Paper I](paper/rigidity.pdf) discusses the links to earlier work on pages 2–3 and lists references on pages 71–72.

- [R. E. Jamison, *Few slopes without collinearity* (1986)](https://doi.org/10.1016/0012-365X%2886%2990012-9) treats the minimum number of directions and the case $m=n$.
- [C. Pilatte, *On the sets of n points forming n + 1 directions*](https://arxiv.org/pdf/1811.01055v5) treats $m=n+1$ for $n\ge7$. The addendum includes a further range and reports an announcement by Pinchasi and Polyanskii. The form of the question with an upper bound of $2n-O(1)$ admits counterexamples.
- [M. Makhul and R. Pinchasi, pp. 3–4](https://arxiv.org/pdf/2110.06179#page=3) discuss two rotated regular polygons on a circle attaining $3n/2$ directions and results under a curve hypothesis. In the [centred example](README.md#why-the-strict-inequality-matters), odd order and a quarter turn allow the addition of an interior point with no new direction.
- [Y. Wang, *On three conjectures of Lev on restricted sumsets*](https://arxiv.org/abs/2612.06900) supplies relevant restricted-sum estimates. See also the provenance of the cyclic-group formalization below.

[Paper II](paper/field-degree/field-degree.pdf) lists its sources on page 16. Its [literature notes](paper/field-degree/LITERATURE.md) distinguish the geometric inputs, the cyclotomic criterion, the two addition theorems and the estimates for Euler's totient. The [proof guide](paper/field-degree/README.md#geometric-inputs) identifies the inputs from Paper I and the public Lean library.

These references describe the background. No claim of priority depends on the absence of a search result. If you know of an earlier proof or overlapping work, please [open an issue](https://github.com/cahos7381/few-directions/issues) with a citation and the relevant statement.

## Lean sources

The project depends on [Lean 4](https://github.com/leanprover/lean4) and [Mathlib](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf). Versions are pinned by [lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json). Lake retrieves the external packages.

The two contributions below retain their original licences and attribution notices. See the [project NOTICE](NOTICE) for distribution credits and the [licence guide](README.md#open-research-and-attribution) for the other files.

| Files | Source | Licence |
| --- | --- | --- |
| [21 adapted modules](Directions/Vendor/Bajnok/README.md) | [wispiANt/lean-proofs](https://github.com/wispiANt/lean-proofs/tree/aa5d9c9edc738d66d935960a5584619fcf32fb82/cyclic-restricted-doubling/Bajnok) | [Apache-2.0](Directions/Vendor/Bajnok/LICENSE) |
| [Kneser.lean](Directions/Vendor/PaperLib/README.md) | [Google DeepMind, PaperLib](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Combinatorics/Additive/Kneser.lean) | [Apache-2.0](Directions/Vendor/PaperLib/LICENSE) |

The Bajnok modules have per-file change notices. The PaperLib source is unmodified. The linked subdirectory notes record the precise revisions and the changes to the adapted files.
