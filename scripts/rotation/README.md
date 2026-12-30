# How far can the single-tail rotation estimate go?

This optional appendix to Paper I improves the
[rotating cut estimate](../../Directions/Rotation/Kinetic27Conclusion.lean)
from $69880/45961$ to

$$
C_-=\frac{17464090661565}{11484818243323}
    =1.520624035275282365\ldots .
$$

The remaining improvement available from the same single-tail formula is
less than $2.8\times 10^{-14}$. **This upper bound applies only to the
method.** Paper III proves a stronger [principal conic theorem](../../Lift30/Linear.lean)
for every fixed linear direction budget. In particular, its
[exclusion theorem](../../Lift30/BelowCorollary.lean) covers every fixed
ratio below two. Its [two staircase laws](../../Lift30/StairLimits.lean)
give the [cluster set formula](../../Directions/Staircase/StaircaseGraph.lean)
throughout $1<\alpha<2$.

## The lower bound

In [Rotation29.lean](Rotation29.lean), `Directions.Volterra.interval_bound29`
takes a finite atomless measure $\gamma$ on the line with positive first
absolute moment $D$, [median at zero](../../Directions/Reduction/Trace27Median.lean)
and [interval tests](../../Directions/Reduction/Trace27Endpoint.lean) at
budget $L$. It gives $C_-D\le L$. Under the
[rotating cut hypotheses](../../Directions/Rotation/Kinetic27Lower.lean),
`Directions.Kinetic.Setting.lower_bound29` gives $\Lambda(\mathbb R)\ge C_-$.
In fact `sharp_ac29` produces an absolutely continuous measure satisfying
the observation bound with mass between $C_-$ and $\Lambda(\mathbb R)$.

The calculation uses one tail of length $b$ and a test on the whole
interval with parameter $t$. For integer $N\ge 1$ put

$$
P_N(x)=\sum_{j=2}^N\frac{x^j}{2j(j-1)(1-2^{1-j})},
\qquad r(b,t,H)=\frac{b-1/2+2t}{t+H}.
$$

Lean's `part n` is $P_{n+1}$. The following choices give the two ratios.
All entries are exact.

| Degree | $b$ | $t$ | $H$ | $r(b,t,H)$ |
| --- | --- | --- | --- | --- |
| 6 | 0.52 | 0.3394 | 0.12021 | $69880/45961$ |
| 30 | 0.520625 | 0.3389693132313 | 0.12042341650162 | $C_-$ |

For $N\ge 2$ and $x_0\ge 0$, keeping the quadratic term and replacing
each higher power by its tangent at $x_0$ gives $bx-P_N(x)\le H$ on
$[0,1]$ whenever

$$
b x_0-P_N(x_0)+\tfrac12\bigl(b-P_N'(x_0)\bigr)^2\le H.
$$

The two tangent points are $0.4375$ and $0.434709676$, respectively.

To see how the ratio arises, let $q$ be the normalized, nonnegative
nondecreasing average of the two quantiles and set $d=\int_0^1 q=D/L$.
When $d\le 5/8$ the desired bound follows immediately. Otherwise, for
the choices in the table, write $u=1-b$. The whole interval test and
the tail estimate give

$$
d/2+(d-1)t\le\int_0^1 |s-t|q(s)\,ds,\qquad
\int_u^1(s-u)q(s)\,ds\le H.
$$

Subtract $(u-t)d$ from the first inequality. On $[0,u]$ the weight
$|s-t|-(u-t)$ changes sign from positive to negative and has integral
$t^2-u^2/2\le 0$. Monotonicity of $q$ keeps this contribution nonpositive.
On $[u,1]$ the remaining term is the tail integral, so
$(b-1/2+2t)d\le t+H$ and $L/D\ge r(b,t,H)$.

## The upper bound

Let $S$ be the supremum of $r$ over all finite truncations subject to

$$
0\le b\le 1,\quad 2t^2\le(1-b)^2,\quad t+H>0,\quad
H\ge bx-P_N(x)\quad(0\le x\le1).
$$

[Envelope29.lean](Envelope29.lean) proves that every such ratio is strictly
below $C_+=1.52062403527531$ (`all_degrees`). The same bound holds for the
infinite series (`limit_series`). Degree six alone gives a strict upper
bound of $1.520449014841$ (`six`).

One evaluation suffices. For $X=0.4347096910681466$ and
$Y=0.10589731641074166$, every truncation is bounded at $X$ by

$$
P_{34}(X)+\frac{X^{35}}{1190(1-X)}\le Y.
$$

With $V=0.70710678118654753$ we have $t\le V(1-b)$ and $H\ge bX-Y$.
Substitution bounds $b-1/2+2t-C_+(t+H)$ by an affine function of $b$
whose values at zero and one are both strictly negative.

[Audit29.lean](Audit29.lean) places the two witnesses in this same family.
Its theorem `Directions.RotationEnvelope29.range_width` gives

$$
0\le S-C_-<\frac{28}{10^{15}}.
$$

## Local verification

Run from the repository root. The first command uses only the Python
standard library. The second requires the repository's Lean toolchain and
a prior build of `Directions.Rotation.Kinetic27Conclusion`.

```sh
python scripts/rotation/bounds.py
lake env python scripts/rotation/verify.py
```

[bounds.py](bounds.py) checks the numerical inequalities with exact fractions.
[verify.py](verify.py) compiles the three files sequentially in a temporary
directory, checks twelve axiom reports against `propext`, `Classical.choice`
and `Quot.sound`, and replays all three local modules in Lean’s kernel.
The [record](../../verification/rotation.txt) uses the built dependencies.
This optional check runs separately from [CheckAll.lean](../../CheckAll.lean).
