# Beyond the strict bound

Fix a real number $c$ with

$$
\frac32<c<\frac{69880}{45961}=1.520419486\ldots
$$

There is an integer $N(c)$ such that the following statements hold for all $n\ge N(c)$. A **failure** is a set of $n$ real planar points, no three collinear, with exactly $m$ unoriented directions that does not lie among the vertices of any affinely regular $m$-gon.

## Which configurations fail?

Assume $m\le cn$. Failure is possible only when $m=3h$. Write $H_h=\{z\in\mathbb C:z^h=1\}$. Up to an invertible real affine transformation, the failures are precisely the following sets.

1. **Two rotations.** Take any $n$ points of $H_h\cup gH_h$, where $|g|=1$ and $1,g^h,g^{2h},g^{3h}$ are pairwise distinct.
2. **A quarter turn and a centre.** For odd $h$, take $0$ and any $n-1$ points of $H_h\cup iH_h$.

The unrestricted choice of retained vertices in these descriptions uses the stated size and direction bounds. In particular, a small or sparse subset of either model need not realize all $3h$ directions.

At $2m=3(n-1)$ the first model has room for only $2h=n-1$ points. The second must be full. Consequently, for sufficiently large $n$, equality can fail exactly when $n\equiv3\pmod4$, and then there is one affine equivalence class of failures. The strict inequality in the main theorem remains sharp.

## Which counts occur?

Let $T(n)$ denote the smallest direction count of a failure of size $n$. The formula for this minimum has no upper cutoff on $m$.

$$
T(n)=6\left\lfloor\frac n4\right\rfloor+3\mathbf{1}_{4\nmid n}.
$$

| Size $n$ | $4a$ | $4a+1$ | $4a+2$ | $4a+3$ |
| --- | ---: | ---: | ---: | ---: |
| First failure $T(n)$ | $6a$ | $6a+3$ | $6a+3$ | $6a+3$ |

For any particular $m\le cn$, a failure of size $n$ exists exactly when $3\mid m$ and $m\ge T(n)$. These are minima and counts for **failures**, so this does not give a new lower bound for arbitrary point sets.

## What is proved where?

The [manuscript](paper/rigidity.pdf) proves the classification for an unspecified positive margin above $3/2$. The formal development also gives the interval in this note. It does not assign a numerical value to $N(c)$ or assert optimality of the upper endpoint.

The geometric reduction produces a principal conic containing all but at most two points. If this fails for arbitrarily large configurations, the [compactness argument](Directions/Classification/Escape28.lean) produces a continuous limit without increasing the limiting direction ratio. The [rotation bound](Directions/JamisonRotationBudget.lean) excludes these limits below the displayed endpoint. The [finite classification](Directions/JamisonFirstFailure.lean) then identifies the two models.

| Formal statement | Location |
| --- | --- |
| Strict rigidity and infinitely many counterexamples | [JamisonLiteral.lean](Directions/JamisonLiteral.lean) |
| Meaning of the five conclusions | [RimSpectrumLimit.lean](Directions/Conic/RimSpectrumLimit.lean) |
| Classification with some positive margin | [JamisonSharpRigidity.lean](Directions/JamisonSharpRigidity.lean) |
| Classification throughout the displayed range | [JamisonEscapeClassification.lean](Directions/JamisonEscapeClassification.lean) |
| Coordinate reformulation of the models, equality and minimum | [CheckStatement.lean](scripts/CheckStatement.lean) |

To check the last row after building the library, run `lake env lean -DautoImplicit=false scripts/CheckStatement.lean`. It derives the coordinate statement from the formal classification in the library.
