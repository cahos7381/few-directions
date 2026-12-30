# Large projective matches at a prescribed order

[Research questions](../README.md) · [Global exclusion of antipodes](Ten-en.md) · [Lean classification](../Torsion/FuUnpaired.lean)

This note gives the fixed-order theorem used to bound the total number of matches in the [global problem](Ten-en.md). The full proof appears in Appendix A of [*Eleven Roots of Unity Force Fourteen*](../../studies/eleven-roots/paper/eleven.pdf) ([LaTeX](../../studies/eleven-roots/paper/sections/appendix.tex)). The links below identify the corresponding declarations in the main Lean project.

## Which matches are counted?

Write $\mu_h$ for the group of complex roots of unity of order dividing $h$. Let $F$ be a Möbius transformation other than $\lambda X$ or $\lambda/X$. Set

$$
 D_h(F)=\{x\in\mu_h:F(x)\in\mu_h\},\qquad
 \Gamma_h(F)=\{(x,F(x)):x\in D_h(F)\}.
$$

The graph $\Gamma_\infty(F)$ is the union over all positive orders. Simultaneous antipodes are two matches $(x,y)$ and $(-x,-y)$. This condition concerns both coordinates of the same two matches.

We call $F$ and $G$ equivalent at order $h$ if for some $u,v\in\mu_h$ and $\varepsilon\in\{1,-1\}$ the identity

$$
 G(uX)=vF(X)^\varepsilon
$$

holds as an equality of rational functions. These transformations preserve the graph size and the presence of simultaneous antipodes at every order divisible by $h$.

## Classification at eleven matches

**Theorem.** The full graph $\Gamma_h(F)$ contains at least eleven matches and no simultaneous antipodes if and only if $30\mid h$, $60\nmid h$ and $F$ is equivalent at order $h$ to the following map for some primitive fifteenth root $x$.

$$
 R(Z)=\frac{(T+\omega)Z-\omega^2}{\omega Z+T-\omega^2},\qquad
 \omega=x^5,\quad t=x^2,\quad T=t-t^{-1}.
$$

In that case there are exactly twelve matches at order $h$. Neither coordinate set contains an antipodal pair at this order. Doubling the order gives all fourteen matches of $\Gamma_\infty(F)$.

### Why doubling makes a difference

Choose a primitive sixtieth root $w$ with $w^4=x$. The [complete list](../Torsion/FuTwelvePanel.lean) for $R$ consists of the pairs $(w^i,w^j)$ whose exponents occur in the same column below.

$$
\begin{array}{c|rrrrrrrrrrrr|rr}
 i&0&4&10&14&18&20&26&28&32&36&42&46&23&53\\
 j&0&2&6&10&16&20&34&38&44&48&52&54&27&57
\end{array}
$$

A column contributes at order $h$ exactly when $60\mid ih$ and $60\mid jh$. For every multiple of thirty the first twelve columns contribute. Neither row of those columns contains two entries differing by thirty. The last two columns form a pair of simultaneous antipodes. Their input exponents are coprime to sixty, so these columns first appear at order sixty. This proves the stated counts for the example. [`FuTwelveExample`](../Torsion/FuTwelveExample.lean) verifies membership and the counts at the allowed orders.

The theorem applies to the complete graph at the chosen order. A selected subset of eleven matches need not itself contain simultaneous antipodes. Conversely, if the entire graph over all roots of unity contains no simultaneous antipodes, eleven matches are impossible. Taking a common order for their coordinates would force twelve matches there and fourteen at twice that order, where the same theorem would again require twelve. This is the [ten-match bound](../Torsion/FuTenGlobal.lean).

## Main-project proof guide

Import `Frontier.Torsion.FuUnpaired`. The declarations below use the namespace `Directions.BandGap.Lift.Fu`. The [graph equation](../../Directions/Margin/TorsionGraph.lean) is `Directions.Torsion.Form.Holds`, with `Proper` for nondegeneracy and `Mixed` for the exclusion of monomial maps. The [finite domain](../../Lift30/Torsion/FuMaxGraph.lean) is `dom F h`. The [equivalence relation](../Torsion/FuTwelveRelation.lean) is `Panel.Relation h F G`.

| Step | Sources |
| --- | --- |
| Descent to twice an odd order | [Sign classes](../../Lift30/Torsion/FuSigns.lean) · [Descent and upper bound](../../Lift30/Torsion/FuMobius.lean) |
| Six matches in a column | [Cyclotomic criterion](../Torsion/FuSixSum.lean) · [Two triples](../Torsion/FuTriples.lean) · [Projective constraints](../Torsion/FuTwelveProjective.lean) |
| Recovering the involution | [Four plus two](../Torsion/FuTwelveReduction.lean) · [Opposite diagonal](../Torsion/FuTwelveCells.lean) · [Order restriction](../Torsion/FuTwelveOrder.lean) |
| Return to order $h$ | [Normalization](../Torsion/FuTwelveNormalize.lean) · [`unpaired_classification`, `unpaired_count`, `unpaired`](../Torsion/FuUnpaired.lean) |

The [independent paper and its proof guide](../../studies/eleven-roots/README.md) use the `Fourteen` library. See the [main verification guide](../../VERIFICATION.md) for the checks on the sources linked here.
