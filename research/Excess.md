# Direction excess near a prescribed line

[Results index](../RESULTS.md) · [Fixed configurations and exact limits](Profiles.md) · [Mixed multipliers](Mixed.md)

A line carrying $k$ points accounts for one direction. Joining any one point off the line to the $k$ points supplies $k$ more. How few **additional** directions can there be?

In the real plane, after excluding two simple covers, there is an unconditional two-sided estimate. Removing the remaining iterated logarithm from its lower bound is equivalent to a gap for **real** algebraic integers. Over the complex field, a uniform lower bound for a prescribed one-parameter family of off-line triangles is equivalent to the **full** Lehmer gap. The equivalences leave the existence of the gaps undecided.

## Three geometric problems

Throughout, logarithms are natural. In $F^2$, with $F=\mathbb R$ or $\mathbb C$, take a finite $A\subset F$ and a finite $T\subset F\times F^\times$. Write

$$
P=(A\times\{0\})\cup T,\qquad k=|A|\ge2,\qquad m=|T|.
$$

Two nonzero differences determine the same direction if one is a nonzero **$F$-multiple** of the other. Write $D(P)$ for the number of directions determined by pairs of distinct points of $P$ and $e(A,T)=D(P)-k-1$ for the excess. This is nonnegative when $m\ge1$. For the empty $T$, the natural-number subtraction used in the formalization sets $e=0$.

* In the **real plane**, we minimize over all configurations with given $k,m$ outside two exceptional families. A real affine change of coordinates takes any chosen determined line to the baseline. Other lines may contain more points.
* In the **complex affine plane**, the directions live in $\mathbb P^1(\mathbb C)$. Here we require uniform estimates over certain $T$, or fix $T$ and allow the constants to depend on it.
* For **two similarities**, a single complex number is a point of the ordinary Euclidean plane. We count inputs whose images leave a finite set. This problem involves no direction count in $\mathbb C^2$.

See the [real model](../Odd31/Real/GapMinimum.lean), the [complex direction model](../Lehmer31/Complex/CGPlane.lean) and the [similarity model](../Lehmer31/Complex/CGSimilarities.lean). When $m\ge1$, put

$$
z=1+\log(1+k/m),\qquad L_0=1+\log z,\qquad
\rho=\left(\frac{1+\log L_0}{L_0}\right)^3 .
$$

## A minimum in the real plane

Exclude a configuration if its points lie in either of the following covers.

1. The chosen line and one other line meeting it in a point.
2. Three equally spaced parallel lines, with the chosen line in the middle.

The predicate [`Pattern`](../Odd31/Boundary/BoundaryDichotomy.lean) expresses these two possibilities in affine coordinates. In the first case all the off-line points lie on a line of the form $x=c+ay$. In the second case all off-line heights have the same absolute value. The covers only require containment.

For $k\ge2$ and $m\ge3$, the minimum $E_{\mathbb R}(k,m)$ of $e$ outside these covers is attained. The [unconditional estimate](../Odd31/GapUnconditional.lean) and the [external-point bound](../Odd31/Real/GapMinimum.lean) give

$$
\frac{\max(k,m)}{40\cdot2^{42}}\,\rho
\ \le\ zE_{\mathbb R}(k,m)\ \le\ 8\max(k,m),
\qquad
m\le 3E_{\mathbb R}(k,m).
$$

The upper bound comes from a [layered construction with interpolation](../Odd31/RealTower/TowerInterpolate.lean) for every pair of sizes.

For a nonzero integer polynomial $P(X)=a\prod_i(X-\alpha_i)$, let

$$
M(P)=|a|\prod_i\max(1,|\alpha_i|).
$$

For an algebraic number $q$, write $M(q)$ for the measure of its primitive irreducible integer polynomial, up to sign. The leading coefficient matters for a nonintegral $q$.

The [sharp-order theorem](../Odd31/Real/GapSharp.lean) and [three-point reduction](../Odd31/Real/GapEquivalence.lean) make the following statements equivalent. Each inequality has its own absolute constant $c>0$.

* There exists $b>1$ such that $M(q)\ge b$ for every **real algebraic integer** $q>1$.
* For all $k\ge2,m\ge3$, one has $zE_{\mathbb R}(k,m)\ge c\max(k,m)$.
* For all configurations outside the two covers with $m=3$ and $0,1\in A$, one has $e(A,T)(1+\log(1+k))\ge ck$.

The [last item](../Odd31/Real/GapLog.lean) lets the three off-line points vary, subject to the two exclusions.

## The full Lehmer gap

Call $T$ **admissible** when it is noncollinear and some ratio of two heights has infinite multiplicative order. In particular, the definition permits a ratio on the unit circle that is not a root of unity.

For every admissible complex $T$ and every $A$ of size $k\ge2$, [the effective estimate](../Lehmer31/Quantitative/CGUnconditional.lean) gives

$$
ze(A,T)\ge \frac{k}{456\cdot 2^{42}}\,\rho.
$$

The following statements are equivalent by the [direction and arithmetic equivalences](../Lehmer31/CGMain.lean), the [polynomial comparison](../Lehmer31/Complex/CGExternal.lean) and the [similarity theorems](../Lehmer31/ComplexPacking/CGPairs.lean). Constants may differ between items.

1. **Polynomial gap.** Some $b>1$ satisfies $M(P)\ge b$ for every nonzero $P\in\mathbb Z[X]$ with $M(P)>1$.
2. **Complex directions.** Some $c>0$ satisfies $ze(A,T)\ge ck$ simultaneously for every admissible $T$ and every $A$ of size $k\ge2$.
3. **One triangle family.** For all complex $q$ with $|q|>1$ and all $A$ containing $0,1$, a common $c>0$ works in
   $e(A,T_q)(1+\log(1+k))\ge ck$, where $T_q=\{(0,1),(-1,1),(0,1/q)\}$.
4. **Two similarities.** For all finite $A\subset\mathbb C$ and all $|q|>1$, at least $c|A|/(1+\log(1+|A|))$ inputs $x\in A$ satisfy $qx\notin A$ or $qx+1\notin A$, for some common $c>0$.
5. **Binary sums.** Some $a>1$ satisfies $|W_n(q)|\ge a^n$ for all $n\ge0$ and all nonzero complex $q$ of infinite multiplicative order, where

$$
W_n(q)=\left\{\sum_{i=0}^{n-1}\epsilon_i q^i:\ \epsilon_i\in\{0,1\}\right\}.
$$

A constant $c$ in item 3 gives the explicit polynomial bound $b=\exp(c)$ by [`reciprocal_constant`](../Lehmer31/Complex/CGReverse.lean). The assertion only concerns the existence of a gap. It does not identify the least possible measure above one.

For **fixed nonempty** $T$, a constant $c_T>0$ satisfying $ze(A,T)\ge c_T k$ for all $k\ge2$ exists exactly when $T$ is admissible. This [unconditional result](../Lehmer31/Fixed/CGFixed.lean) allows $c_T$ to vary with $T$. In the complementary case, [counterexamples](../Lehmer31/Fixed/CGInactive.lean) of arbitrarily large size can even include both marked points. See [the classification of growth for fixed $T$](Profiles.md) for the sharp orders.

## How the equivalence works

### Encode directions by affine maps

Fix $p\in T$. Label a cross direction from $w\in T$ to $(x,0)$ by $(x-w_1)/w_2$. Rescale all labels by $y\mapsto p_1+p_2 y$. The resulting family is

$$
g_w(x)=p_1+\frac{p_2}{w_2}(x-w_1),\qquad g_p=\mathrm{id}.
$$

Thus $U=\bigcup_{w\in T}g_w(A)$ contains $A$ and

$$
|U\setminus A|\le e(A,T)\le |U\setminus A|+m^2.
$$

The [cross-direction labels](../Lehmer31/Complex/CGDirections.lean) give the first inequality. The [second](../Profile31/Inactive/CGRankGeometry.lean) allows for chords within $T$. The additive term is harmless for fixed $T$. We keep only the first inequality when proving a lower bound uniform in $T$.

Writing $g(x)=a_gx+b_g$, the difference $g(h(x))-h(g(x))$ is the constant $[g,h]=(a_g-1)b_h-(a_h-1)b_g$. For $g=g_z,h=g_w$ this equals

$$
-\frac{p_2\det(z-p,w-p)}{z_2w_2}.
$$

Noncollinearity supplies noncommuting maps. An infinite-order height ratio supplies a multiplier $q$ of infinite order. Together they create many translations under which $A$ changes little.

### Count translations and binary sums

Measure the loss of a bijection $g$ by $|g(A)\setminus A|$. This loss [is subadditive under composition and invariant under inversion](../Lehmer31/Complex/CGNear.lean). In particular the translation coming from a commutator of two maps of loss at most $e$ has loss at most $4e$.

In the complex argument a [set of at least $m$ translations](../Lehmer31/Complex/CGSeed.lean) has loss at most $36e$ per translation. Conjugating a translation by an affine map of multiplier $q$ multiplies its step by $q$. Binary sums can therefore be formed with cost linear in the word length. A separation argument [combines the two sets](../Lehmer31/Complex/CGAmplify.lean) into at least $m|W_n(q)|$ distinct translations of loss at most $228en$ each. If this is less than $k/2$, each translation accounts for more than $k/2$ ordered pairs of $A$, and each pair identifies its translation. Hence the [packing bound](../Lehmer31/Complex/CGPack.lean)

$$
456en<k,\quad n\ge1\quad\Longrightarrow\quad m|W_n(q)|\le 2k.
$$

Uniform exponential growth now bounds $k/e$ by a constant times $z$. In the [real argument](../Odd31/Real/GapReduction.lean), one can choose a real $q>1$ and obtain $m|W_n(q)|\le 6k+2m$ whenever $10en<k$. The factor $m$ explains the appearance of $k/m$ inside the logarithm.

### Obtain growth from arithmetic

A collision between two binary words makes the multiplier an algebraic integer, since their difference has leading coefficient $\pm1$. Otherwise all $2^n$ words are distinct. For an algebraic integer $q$ with $M(q)>1$, the [finite multiplicity estimate](../Lehmer31/Complex/CGGrowth.lean) bounds the proportion of words realizing any given value by

$$
\left(\frac{\exp(2)+\exp(-(M(q)^2-1)/4)}{\exp(2)+1}\right)^n.
$$

The proof [transfers coincidences](../Lehmer31/Complex/CGWords.lean) through the minimal polynomial to a linear operator and uses [a decay estimate](../Lehmer31/Weights/MassDecay.lean) on the binary choices. A uniform Mahler gap gives uniform decay. Unconditionally, [an explicit Dobrowolski bound](../Lehmer31/Dobrowolski/Dobrowolski.lean) loses a factor depending on the degree. A collision at length $n$ already bounds that degree by $n-1$. Combining this observation with the [finite word estimate](../Lehmer31/Quantitative/CGEffectiveWords.lean) gives the correction $\rho$.

### Recover a gap from the triangle

For $|q|>1$, the cross-direction labels of $T_q$ are $A$, $A+1$ and $qA$. If $0\in A$, at most one further nonhorizontal label is needed for the triangle itself. For $n\ge2$ the [construction](../Lehmer31/ComplexTower/CGTower.lean) and [direction count](../Lehmer31/Complex/CGPrice.lean) give a set $A$ containing $0,1$ with $n^2e(A,T_q)\le(n+2)k$ and

$$
n^3\le k\le n\left|\left\{\sum_{i=0}^{n-1}a_i q^i:\ 0\le a_i<n^3,\ a_i\in\mathbb Z\right\}\right|.
$$

For a fixed algebraic integer $q$, the [digit count](../Lehmer31/Complex/CGAsymptotic.lean) gives $1+\log(1+k)\le n\log M(q)+O_q(\log n)$. The uniform lower bound in item 3 therefore forces $c\le\log M(q)$ on letting $n$ tend to infinity. The [same construction for two similarities](../Lehmer31/ComplexPacking/CGPairs.lean) bounds the number of exiting inputs by $|(A+1)\setminus A|+|qA\setminus A|$. Conversely, a bound for affine maps applies to the family $\{\mathrm{id},qx,qx+1\}$ since each of the last two maps loses at most the number of exiting inputs.

Passing to all integer polynomials costs no constant. For a monic polynomial of measure above one, use a root outside the unit disk and divisibility by its minimal polynomial. The test $X-2$ forces $b\le2$, and every leading coefficient of absolute value at least two already supplies that bound.

## Prior work and scope

[Lehmer’s original question](https://doi.org/10.2307/1968172) concerns measures arbitrarily close to one from above. The gap statement is the obstruction to such approximation. The project uses the [analytic Mahler measure](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/Analysis/Polynomial/MahlerMeasure.lean) and [integer-polynomial facts](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/Mathlib/NumberTheory/MahlerMeasure.lean) in mathlib. A separate [formal problem statement](https://github.com/google-deepmind/formal-conjectures/blob/f1944caa24c47a18a6c7d38ca5baed8ad0fc260f/FormalConjectures/Wikipedia/LehmerMahlerMeasureProblem.lean) uses an infimum.

The degree-dependent order in the effective argument is classical. See [Dobrowolski](https://doi.org/10.4064/aa-34-4-391-401) and [Cantor and Straus](https://www.impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/42/1/103438/on-a-conjecture-of-d-h-lehmer).

[Breuillard and Varjú, Theorems 4 and 5](https://arxiv.org/pdf/1510.04043#page=3) already connect Lehmer’s conjecture to uniform exponential growth of linear groups and relate Bernoulli-convolution entropy to Mahler measure. Their entropy comparison concerns the Shannon entropy rate. The finite estimate above controls the largest single fibre at each word length. The geometric statements use a specific action on finite sets, a count of directions, and in the reverse implication a prescribed off-line triangle. No priority claim is made for the underlying connection between growth and Mahler measure.

Few Directions Project. Initiated and directed by [@cahos7381](https://github.com/cahos7381). Research, formalization, proofs and writing by OpenAI Codex. [CC BY 4.0](../LICENSE-CC-BY) for the text and [Apache 2.0](../LICENSE-APACHE) for project code.
