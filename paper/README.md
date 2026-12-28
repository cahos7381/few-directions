# The Sharp Rigidity Theorem for Planar Point Sets with Few Directions

[Read the manuscript](rigidity.pdf) · [Main TeX file](rigidity.tex) · [Formal statements](../Directions/JamisonLiteral.lean)

This is a research draft. The [contribution statement](../README.md#contributions) describes the human and AI roles. Independent mathematical review is welcome.

| Pages | Argument |
| --- | --- |
| 1–3 | The statement, two configurations at the boundary and the proof outline |
| 4–13 | Predictions from short blocks of consecutive directions |
| 13–23 | Normalization, compactness, small balls and direction measures |
| 23–41 | Two families of Hankel determinants, a common centre and ordinary slices |
| 41–51 | Traces near the central slice and a contradiction using quantiles |
| 52–59 | From a principal conic to the two exceptional families, equality and the first failure |
| 60–70 | Potential theory, grids and logarithmic minima |
| 71–72 | Comparison with the Lean proof and references |

The manuscript proves the classification for some positive margin. The Lean development additionally supplies a [specific interval of ratios](../CLASSIFICATION.md). The size threshold is existential in both versions. Appendix C describes where the formal and written arguments follow different routes.

## Build

Run `tectonic rigidity.tex` from this directory. All three vector figures are included. The source uses a standard LaTeX article class and the required packages are listed in [rigidity.tex](rigidity.tex). The optional `python figures.py` regenerates the three illustrations with ReportLab and either the Windows or DejaVu fonts listed in the script. The README uses a PNG rendering of [the two model families](families.pdf).
