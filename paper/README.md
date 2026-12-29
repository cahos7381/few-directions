# The Sharp Rigidity Theorem for Planar Point Sets with Few Directions

[Read the 72-page paper](rigidity.pdf) · [Open the TeX source](rigidity.tex) · [Browse the Lean proof](../Directions/README.md) · [Check the statements](../VERIFICATION.md)

This is Paper I, a research draft. The [contribution statement](../README.md#contributions) describes the human and AI roles. Independent mathematical review is welcome.

Paper II has its own [manuscript, figures and proof guide](field-degree/README.md). Its [geometric inputs](field-degree/README.md#geometric-inputs) identify the results it uses from Paper I.

## Reuse and citation

The manuscript, its LaTeX sources and the illustrations are licensed under [CC BY 4.0](../LICENSE-CC-BY). When sharing them, credit the [Few Directions Project](https://github.com/cahos7381/few-directions), link to the licence and identify any changes. The [Python code that draws the figures](figures.py) is licensed under [Apache 2.0](../LICENSE-APACHE).

If you use a result or method in your own research, please [cite the repository](../README.md#academic-citation).

## From the paper to Lean

The proof reduces the problem to a principal conic containing all but at most two points. For a first reading, start with the introduction and the finite classification on pages 52–59. Then return to the argument that forces the conic.

| Pages | Argument | Selected Lean sources |
| --- | --- | --- |
| 1–3 | Statement, sharp examples and proof outline | [Definitions](../Directions/Mantle27LiteralStatement.lean) · [Theorem](../Directions/JamisonLiteral.lean) |
| 4–13 | Prediction from blocks of consecutive directions | [Partners](../Directions/Conic/LoomPartners.lean) · [Local rectangles](../Directions/Reduction/LoomLocalRectangle.lean) |
| 13–23 | Normalization, compactness, small balls and direction measures | [Normalization](../Directions/Reduction/BandGapCloudExtract.lean) · [Power bounds](../Directions/Reduction/JamisonBandGapTangent.lean) · [Direction laws](../Directions/Reduction/JamisonBandGapAngular.lean) |
| 23–41 | Two Hankel determinants, a common centre and ordinary slices | [Hankel bounds](../Directions/Reduction/JamisonHankelWindow.lean) · [Centre](../Directions/Reduction/JamisonCubicCenter.lean) · [Slices](../Directions/Rigidity/JamisonOrdinaryBridge.lean) |
| 41–51 | A central trace and a contradiction using quantiles | [Central trace](../Directions/Reduction/JamisonCentralTrace.lean) · [Two tails](../Directions/Reduction/JamisonSlice.lean) |
| 52–59 | The two exceptional families, equality and first failure | [Conic classification](../Directions/JamisonFirstFailure.lean) · [Sharp rigidity](../Directions/JamisonSharpRigidity.lean) |
| 60–70 | Potential theory, grids and logarithmic minima | [Grid estimate](../Directions/Rigidity/Trace27EntropySmall.lean) · [Finite length](../Directions/Rigidity/TideCarried.lean) |
| 71–72 | Guide to the formal proof and references | [Module index](../MODULES.md) · [Source notes](../THIRD_PARTY.md) |

The source links in Appendix C open the corresponding files on GitHub. The paper proves a positive margin above $3/2$. The [wider classification](../CLASSIFICATION.md) gives the explicit interval proved in Lean. Both size thresholds are existential.

## Build the paper

Run `tectonic rigidity.tex` from this directory. The three vector figures are included. The source uses the standard LaTeX article class and lists the required packages in [rigidity.tex](rigidity.tex).

The optional command `python figures.py` regenerates the illustrations with ReportLab and either the Windows or DejaVu fonts listed in the script. The project README uses a PNG rendering of [the two model families](families.pdf).
