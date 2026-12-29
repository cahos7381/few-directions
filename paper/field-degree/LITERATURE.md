# Literature notes for Paper II

[Manuscript](field-degree.pdf) · [Proof guide](README.md) · [Project credits](../../THIRD_PARTY.md)

The checks below were made for the 29 December 2026 draft. The numbers in brackets are the bibliography numbers on page 16. The purpose is to identify the precise input from each source and to separate it from the conclusions proved here.

## Geometry

* **[7] R. E. Jamison.** [Few slopes without collinearity](https://doi.org/10.1016/0012-365X%2886%2990012-9), *Discrete Mathematics* 60 (1986), 199–206. The minimum direction count for $n$ points with no three collinear is $n$. The equality case is affine regularity. The publisher's abstract and [Pilatte's account](https://arxiv.org/pdf/1811.01055v5#page=4) give the statements used on pages 2 and 13.
* **[11] C. Pilatte.** [On the sets of n points forming n + 1 directions](https://arxiv.org/pdf/1811.01055v5#page=4), *Electronic Journal of Combinatorics* 27 (2020), P1.24. The paper treats exactly $n+1$ directions for $n\ge7$. The [addendum](https://arxiv.org/pdf/1811.01055v5#page=1) precedes the article in version 5. Paper II uses the result for context.
* **[9] M. Makhul and R. Pinchasi.** [Theorem 1.5 and the construction on pp. 3–4](https://arxiv.org/pdf/2110.06179#page=3). Their statement uses a reducible cubic, a quadric together with the line at infinity. In the relevant case the piercing set records directions, with $n\le |R|<3n/2$ and $n>100$ sufficient. They also exhibit two generically rotated regular polygons at $3n/2$. We credit that example on page 2. The minimization over coordinate fields is a further question.
* **[12] J. Solymosi.** [Theorem 15, p. 11, version 3](https://arxiv.org/pdf/2206.00889v3#page=11). For a convex vertex set, a positive density of pairs using at most a constant times $n$ directions puts a positive fraction of the points on a conic. Proposition 3.2 uses all pairs, so $D=2$ and pair density $1/3$ suffice. The conic then contains all but at most one point by Paper I. The explicit numerical threshold on page 4 comes from a separate finite argument.
* **[2–3] Few Directions Project.** [Paper I](https://github.com/cahos7381/few-directions/blob/b45eddefb6f08013c71b20d077cc06fc53794f9e/paper/rigidity.pdf) and its [formalization](https://github.com/cahos7381/few-directions/tree/b45eddefb6f08013c71b20d077cc06fc53794f9e), version 0.2.0. The [dependency guide](README.md#geometric-inputs) records the use of Corollary 2.5, Proposition 15.2 and Theorem 16.3, and identifies the stronger finite and numerical Lean inputs. The unrestricted range in Theorem 7.1 uses the formal classification.

## Real cyclotomic fields

* **[5] C. Huck.** [A note on affinely regular polygons, Theorem 3.3](https://arxiv.org/pdf/0801.3218#page=4), [journal version](https://doi.org/10.1016/j.ejc.2008.05.001). Under nondegeneracy and property (Aff), Huck characterizes the presence of an affinely regular polygon by containment of a real cyclotomic subfield. This is the field criterion behind the cost of a complete order.
* **[6] C. Huck.** [On the existence of U-polygons of class c ≥ 4 in planar point sets, proof of Theorem 3.1](https://arxiv.org/pdf/0811.3546#page=5), [journal version](https://doi.org/10.1016/j.disc.2009.02.035). The cross ratio of four successive directions recovers a cyclotomic trace. Lemma 2.1 gives the calculation in the direction-code convention used here. We also calculate the pattern with positions $0,1,2,4$ to handle the missing orbit in a centred configuration.

The trace test in Paper II uses actual directions after an arbitrary real affine change of coordinates. It does not require all vertices of a regular polygon to belong to the sample. The proof supplies both the lower bound from the trace and a construction in the real trace field.

## Product sets and arithmetic

* **[1] M. DeVos.** [A short proof of Kneser's addition theorem for abelian groups, Theorem 1](https://arxiv.org/pdf/1303.3539#page=1). Equation (3.1) takes the two sets equal and uses the stabilizer of their product set in multiplicative notation.
* **[13] Y. Wang.** [On three conjectures of Lev on restricted sumsets, Theorem 1.1](https://arxiv.org/pdf/2612.06900#page=2), preprint. In equation (3.2) the minimum representation count runs over the **ordinary** product set. A missing product has at most two ordered representations on the circle, giving the cutoff $2n-5$ in Lemma 3.1. At $2n-4$ the second application in Lemma 8.3 uses two sets of squares. The exceptional saving in rule (iii) on page 11 depends on this boundary case.
* **[8, 10] J. C. Lagarias and F. Mertens.** [Lagarias, Theorem 3.3.2](https://arxiv.org/pdf/1303.1856#page=36) records Mertens' 1874 product theorem. [Theorem 3.4.2](https://arxiv.org/pdf/1303.1856#page=38) records Landau's minimal order for the totient. The latter is useful background. The proof on page 6 derives a uniform lower estimate and finds a suitable multiple of the prime product in **every** interval of fixed positive relative length. The [formal proof of the product limit](../../Directions/Arithmetic/Arithmetic28MertensProduct.lean) also supplies the factorial formulation used in the library.
* **[4] K. Halupczok and M. Ohst.** [Theorem 1](https://arxiv.org/pdf/2411.11065#page=2) and [Corollary 15](https://arxiv.org/pdf/2411.11065#page=8) treat the density and extremal limits of unscaled fractions $\varphi(aj+b)/(cj+d)$. In Lemma 6.1 the extra factor $\log\log(qt)$ grows along the progression. We prove the lower endpoint using the primes excluded by the residue class, and obtain each higher target by successive multiplication by $Q+1$.

## Limits of the review

The search covered work on few slopes, affine regularity, convex point sets with many parallel pairs, cyclotomic directions, restricted sums, lattice samples and totient ratios on arithmetic progressions. The comparisons above identify the overlap found in these sources. They do not establish historical priority. Please report earlier results or corrections through [the project tracker](https://github.com/cahos7381/few-directions/issues), ideally with a theorem number or page.
