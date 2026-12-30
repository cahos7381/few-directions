# Gradient entropy and the values of the Cauchy transform

**Few Directions Project · Companion to Paper I · Research draft of 27 December 2026**

[Read the paper, 22 pages](gradient-entropy.pdf) · [LaTeX](gradient-entropy.tex) · [Formal statements](gradient-entropy.pdf#page=21) · [Verification](../../VERIFICATION.md)

Let $\mu$ be a finite positive Borel measure on the plane. At a point $p$ write

$$
D^*\mu(p)=\limsup_{r\downarrow0}\frac{\mu(\overline B(p,r))}{r},
\qquad
F(p)=\lim_{r\downarrow0}\int_{|p-w|\ge r}\frac{d\mu(w)}{p-w}
$$

when the second limit exists in $\mathbb C$.

**Theorem 1.1.** Suppose $S$ is Borel, $\mu(S)>0$, and at every point of $S$ the upper linear density vanishes and $F$ exists. Then $F(S)$ contains a compact set of positive logarithmic capacity. In particular, the inverse image of a fixed Borel polar set has zero mass on this part of the domain.

The integral estimate in [Theorem 4.1](gradient-entropy.pdf#page=13) and [Corollary 4.2](gradient-entropy.pdf#page=15) is stronger. Given $\eta>0$, one can choose a compact $E\subseteq S$ with $\mu(S\setminus E)\le\eta$ such that $F$ is continuous on $E$ and

$$
\sup_{c\in\mathbb C}\int_E\log^-|F(p)-c|\,d\mu(p)<\infty.
$$

The same $E$ works for every centre $c$. The bound may depend on $E$. Here $\log^-0=+\infty$.

## How the proof relates to Paper I

[Section 2](grid-entropy.tex) counts vertices, edges and faces of sublevel sets on translated square grids. The count bounds the Laplacian mass where the gradient is small. [Section 3](grid-minima.tex) applies this bound to a smoothed logarithmic potential. For compactly supported $\mu$, a countable union of sets of finite length contains $\mu$-almost every global minimum of the potential.

These two sections also appear as [Appendix A](../rigidity.pdf#page=60) and [Appendix B](../rigidity.pdf#page=65) of [Paper I](../README.md). The geometric proof uses the equilibrium case. Follow [the small-gradient estimate](../../Directions/Rigidity/TideVanishing.lean#L27), [the equilibrium argument](../../Directions/Rigidity/TideCarried.lean#L44) and [the rigidity theorem](../../Directions/JamisonSharpRigidity.lean#L48). Wolff's [length theorem for planar harmonic measure](https://doi.org/10.1007/BF02559503) supplies historical context. The proof of the equilibrium case here works directly with the potential inequalities.

## From the paper to Lean

The table in [Section 10](gradient-entropy.pdf#page=21) gives file stems. The links below resolve them in the shared library. The entry declarations are in the `Directions` namespace. The [definition of polarity](../../Addenda/Limits/BandGapTraceLogPolar.lean#L33) uses the energy criterion on compact subsets. The [truncation](../../Directions/Rigidity/BandGapCauchyKernel.lean#L29) retains the boundary circle. The [equivalence with a full limit](../../Addenda/Limits/JamisonBandGapTraceFree.lean#L29) uses zero linear density.

| Paper | Result | Lean entry points |
| --- | --- | --- |
| [§2](gradient-entropy.pdf#page=2) | Grid estimate and regularized entropy | [JamisonGridIntegral](../../Directions/Rigidity/JamisonGridIntegral.lean#L27) · [JamisonEntropy](../../Addenda/Results/JamisonEntropy.lean#L23) |
| [Corollary 2.6](gradient-entropy.pdf#page=7) and [§4.3](gradient-entropy.pdf#page=14) | Small-gradient mass and the truncated negative logarithm | [JamisonWeakGradient](../../Addenda/Results/JamisonWeakGradient.lean#L27) · [JamisonNegativeGradient](../../Addenda/Results/JamisonNegativeGradient.lean#L20) |
| [Theorem 3.1 and Corollary 3.2](gradient-entropy.pdf#page=8) | Global minima and equilibrium | [JamisonBandGapMinima](../../Addenda/Limits/JamisonBandGapMinima.lean#L40) · [JamisonSharpRigidity](../../Directions/JamisonSharpRigidity.lean#L19) |
| [Theorem 4.1](gradient-entropy.pdf#page=13) | Approximation and energy for compactly supported measures | [JamisonBandGapTrace](../../Addenda/Limits/JamisonBandGapTrace.lean#L33) · [JamisonBandGapTraceLog](../../Addenda/Limits/JamisonBandGapTraceLog.lean#L72) |
| [Theorem 1.1](gradient-entropy.pdf#page=1) and [Corollaries 4.2–4.3](gradient-entropy.pdf#page=15) | All finite positive measures, then added fields | [JamisonBandGapTraceFree](../../Addenda/Limits/JamisonBandGapTraceFree.lean#L59) · [JamisonBandGapTraceField](../../Addenda/Limits/JamisonBandGapTraceField.lean#L44) |
| [§§5–6](gradient-entropy.pdf#page=16) | Local holomorphic corrections and analytic relations | [JamisonBandGapTraceLocal](../../Addenda/Limits/JamisonBandGapTraceLocal.lean#L43) · [JamisonBandGapTraceCurve](../../Addenda/Limits/JamisonBandGapTraceCurve.lean#L36) |
| [Theorem 7.1](gradient-entropy.pdf#page=17) | Polar targets for a nonconstant holomorphic germ at $(p,F(p))$ | [JamisonBandGapTracePolar](../../Addenda/Limits/JamisonBandGapTracePolar.lean#L39) |
| [§9](gradient-entropy.pdf#page=20) | First-order lower supports and conditional transfer of length | [JamisonTraceContact](../../Addenda/Results/JamisonTraceContact.lean#L23) · [Transfer theorem](../../Addenda/Results/JamisonTraceContact.lean#L53) |

The grid statements in Lean take globally defined $C^2$ functions and impose the derivative bounds on the indicated squares. A cutoff gives the local formulation. In the weak estimate one can enlarge a zero derivative bound to any positive bound. The [compact pieces](../../Addenda/Limits/JamisonBandGapTraceFree.lean#L49) and [polar preimage](../../Addenda/Limits/JamisonBandGapTraceFree.lean#L66) results allow arbitrary finite positive measures. For [Corollary 6.2](../../Addenda/Limits/JamisonBandGapTraceCurve.lean#L87), fix the countable coefficient field before taking the exceptional null set.

## Additional inputs in Sections 8 and 9

* [Corollary 8.1](rectifiability.tex) is a written application of [Tolsa's decomposition, Theorem 3.1](https://www.mathunion.org/fileadmin/ICM/Proceedings/ICM2006.2/ICM2006.2.ocr.pdf#page=1527). It gives a discrete part and a rectifiable part. The earlier Lean conclusions about [sets of finite length](../../Directions/Rigidity/BandGapLengthCarried.lean#L30) do not by themselves assert rectifiability.
* [Theorem 9.2](levels.tex) concerns **each fixed level** of a subharmonic function, including $-\infty$. Lean proves the slope lemma and a transfer result under a [representation of the positive part](../../Addenda/Limits/TraceContactComparison.lean#L42). The argument for general subharmonic functions uses [local Riesz decomposition, Theorem 1.9](https://www.math.stonybrook.edu/~ebedford/PapersForM543/LevenbergNotes.pdf#page=12) and a circle-mean comparison allowing $-\infty$ away from the chosen finite level. These steps are given on paper.

Neither application is used in the rigidity proof. The [bibliography](gradient-entropy.pdf#page=22) gives the original sources.

## Reproduction and credits

From this directory run `tectonic gradient-entropy.tex`. Alternatively run XeLaTeX until the cross-references settle. Both vector figures are included. To regenerate them, run `python figures.py` with ReportLab and the Windows or DejaVu fonts listed in [the script](figures.py). For Lean, see [the repository checks](../../VERIFICATION.md) and the [combined imports](../../FewDirections.lean).

[@cahos7381](https://github.com/cahos7381) initiated and directed the [Few Directions Project](../../README.md) and requested Lean verification. OpenAI Codex developed the arguments, formalized the proofs and prepared this research draft and its figures. Independent review is welcome.

Please cite the Few Directions Project, the title and the draft date. The text and figures use [CC BY 4.0](../../LICENSE-CC-BY). Credit the project and mark changes. Lean and Python sources use [Apache 2.0](../../LICENSE-APACHE). Retain applicable notices and [third-party credits](../../THIRD_PARTY.md).
