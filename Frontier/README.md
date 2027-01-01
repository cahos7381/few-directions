# Projections and projective matches

[Lean entry point](../Frontier.lean) · [Declaration audit](../CheckAll.lean) · [Verification guide and records](../VERIFICATION.md)

The [main Lean entry point](../FewDirections.lean) imports `Frontier`. The repository-wide declaration audit includes every module in this directory. The projection notes document the earlier reduction used in the [power theorem](../research/Power.md). The second question concerns the remaining small torsion domains.

## How large a subset must lie on a conic?

For fixed $D>0$, suppose $n$ planar points determine at most $Dn$ unoriented directions. With no bound on collinearity, [`elekes_any`](../Lift30/CapLinear.lean) gives $k$ points on a possibly degenerate conic for every fixed $k$ and sufficiently large $n$ depending on $D,k$. The [power theorem](../Power31/PowerMain.lean) now gives at least $n^{\delta(D)}$ points for some $\delta(D)>0$. The optimal exponent remains open.

One obstruction arises in a stationary limit of rotating projections. Assume a linear direction budget, subpower growth of the maximum line size and sublinear size of every full conic trace in general position, as specified in the [projection note](notes/Projections.md). If exactly two velocities occur with positive probability, [`Weak.two_to_hinges`](Flows/PredictTwo.lean) gives a positive proportion of ordered pairs $(x,y)$ with a third point $u$. The slope of $xu$ comes from a bounded list computed near the slope of $xy$, yet its index in the ordered slopes can be arbitrarily far away. For each prescribed distance this happens at infinitely many indices. The pairs may change with the distance. The [two-speed argument](../Power31/Limit/PowerAngular.lean) rules out the underlying limiting case. It does not require a separate claim that all events of this form have zero density.

## What does the absence of simultaneous antipodes imply?

A nonmonomial Möbius transformation $F$ matches a root of unity $x$ to $y$ if $F(x)=y$ and $y$ is also a root of unity. Simultaneous antipodes are two matches $(x,y)$ and $(-x,-y)$. Write $\mu_h$ for the roots of unity of order dividing $h$. The order at which one excludes simultaneous antipodes matters.

| Hypothesis | Conclusion |
| --- | --- |
| Among the roots in $\mu_h$ there are at least eleven matches and no simultaneous antipodes. | [Exactly twelve matches](notes/Unpaired-en.md) occur at order $h$. There are fourteen at order $2h$. Necessarily $30\mid h$ and $60\nmid h$. |
| The entire graph over all roots of unity has no simultaneous antipodes. | [At most ten matches](Torsion/FuTenGlobal.lean) occur. At size eight there are [infinitely many inequivalent input sets](Torsion/FuTenInfinite.lean), even under semilinear projectivities. |

Under the second hypothesis take $h=2m$ with $m$ odd and group matches at order $h$ by the signs $(x^m,y^m)$. If there are at least nine matches and one cell contains four, [the classification](notes/Ten-en.md) gives ten matches both at order $h$ and globally, in two explicit families. The nine- and ten-match cases with no four-entry cell remain unresolved here.

See also the [independent study of completion at eleven inputs](../studies/eleven-roots/README.md).
