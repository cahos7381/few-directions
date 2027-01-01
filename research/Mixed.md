# One algebraic multiplier and an exact leading constant

[Results index](../RESULTS.md) · [The direction problem](Excess.md) · [Growth orders and integer limits](Profiles.md)

Take a transcendental real number $t$ and $k\ge2$ points on $y=0$. The three off-line points are

$$
T=\{(1,1),(0,1/2),(0,1/t)\}.
$$

Let $E_T(k)$ be the minimum total number of directions minus $k+1$, with or without requiring $0,1$ as baseline coordinates. Then

$$
E_T(k)\sim k\sqrt{\frac{2\log 2}{\log k}}.
$$

The [real integer case](../Mixed31/MixedRealInteger.lean) allows any integer $b\ge2$ in place of $2$. For a nonzero real algebraic $u$, [the general triangle formula](../Mixed31/MixedReal.lean) is

$$
\lim_{k\to\infty}
\left(\frac{E_{\{(1,1),(0,1/u),(0,1/t)\}}(k)}k\right)^2\log k
=2\log M(u),
$$

where $M(u)$ is the multiplicative Mahler measure of the primitive irreducible integer polynomial of $u$. The limit statement includes $M(u)=1$. All logarithms are natural.

In the first example the [normalized quantity](Profiles.md#integer-limits-and-their-formula) $J_2$ tends to zero. Dropping the division by $\log\log k$ reveals the positive constant. This guide gives the more general conditions under which the algebraic multiplier determines that constant.

## A criterion on the group of height ratios

Let $T\subset\mathbb C\times\mathbb C^\times$ be a finite set. Count directions in $\mathbb C^2$ up to complex scaling. For real $T$ the same results hold with ordinary real slopes and real baseline points. The marking choice may vary with $k$.

Take $p,z\in T$ at different heights. Put $H=\{p_2/w_2:w\in T\}$, let $\Gamma=\langle H\rangle$ and define the transverse rank

$$
r=\dim_{\mathbb Q(H)}
\operatorname{span}_{\mathbb Q(H)}
\left\{-\frac{p_2\det(z-p,w-p)}{z_2w_2}:w\in T\right\}.
$$

Fix $d\ge0$ and put $j=d+1$. The [criterion `AdmitsAxis`](../Mixed31/MixedCriterion.lean) asks for an algebraic $a\in\Gamma$ of infinite order and elements $g_1,\ldots,g_d\in\Gamma$ algebraically independent over $\mathbb Q$ such that for every $x\in H$,

$$
x^n=a^v\prod_{i=1}^d g_i^{b_i}
\quad\text{for some }n\ge1,\ v,b_i\in\mathbb Z .
$$

The choice of powers is allowed to depend on $x$. The witnesses may belong to the generated group without occurring among the original ratios. The tuple may be empty.

### Choose coordinates before computing the measure

The criterion is equivalent to the existence of [coordinates](../Mixed31/MixedCoordinates.lean) of the following form. Let $\mu_f$ be the group of $f$-th roots of unity. There are $u,q_1,\ldots,q_d\in\Gamma$ such that every element of $\Gamma$ is uniquely

$$
\tau u^{b_0}q_1^{b_1}\cdots q_d^{b_d},
\qquad \tau\in\mu_f,\quad b\in\mathbb Z^j.
$$

Here $\mu_f$ is the full torsion subgroup of $\Gamma$, $u$ is algebraic of infinite order, and the $q_i$ are algebraically independent over $\mathbb Q(u)$. Let $B\subset\mathbb Z^j$ consist of the exponent vectors occurring in $H$. It contains zero and generates the full lattice.

The distinction between $a$ and $u$ matters. Clearing the finitely many exponents $n$ gives a common exponent $M$. The integers $v$ for which $x^M=a^v$ for some $x\in\Gamma$ form a subgroup of $\mathbb Z$ containing $M$. Lifting a positive generator produces a primitive algebraic direction $u$. The [coordinate construction](../Mixed31/Coordinates/MixedBase.lean) gives $a=\tau u^h$ for some $h\ge1$ and $\tau\in\mu_f$. It lifts a basis of the projected lattice to obtain the remaining generators. The formula uses $u$, so inserting an arbitrary witness $a$ directly can give the wrong measure.

## The limit

Let $\zeta$ be any primitive $f$-th root of unity. Define

$$
s=[\mathbb Q(u,\zeta):\mathbb Q(u)],\qquad
N=j!\lim_{n\to\infty}\frac{|nB|}{n^j},
$$

where $nB$ is the $n$-fold sumset. The limit defining $N$ exists and [gives a positive integer](../Mixed31/MixedNormalized.lean). The [complex and real theorems](../Mixed31/MixedIntrinsicProfile.lean) give

$$
\boxed{\displaystyle
\lim_{k\to\infty}\frac{j!}{j^j}
\left(\frac{E_T(k)}k\right)^j\log k
=r\,N\,s\,\log M(u).}
$$

For specified coordinates see [`normalized_profile`](../Mixed31/MixedNormalizedProfile.lean). For collinear $T$ we have $r=0$ and the limit vanishes. For noncollinear $T$ the coefficient is positive. The point set is fixed in this theorem. Its coordinate criterion is sufficient for this formula. The broader [classification of orders](Profiles.md#reading-the-order-from-the-heights) also covers configurations outside this criterion, without assigning this constant to them.

The phase factor is a **relative degree**. The intersection of $\mathbb Q(u)$ and $\mathbb Q(\zeta)$ can be larger than $\mathbb Q$. The [relative basis argument](../Mixed31/MixPhaseField.lean) shows that the powers $1,\zeta,\ldots,\zeta^{s-1}$ remain independent after adjoining $q_1,\ldots,q_d$ to $\mathbb Q(u)$ and span all phases over $\mathbb Q(u)$. Using $\varphi(f)$ in place of $s$ would ignore the intersection.

The [change-of-coordinates theorem](../Mixed31/MixIntrinsic.lean) preserves $d,f,N$ and the cardinalities $|nB|$ at every $n$. It carries the distinguished exponent direction to itself up to sign. A second primitive algebraic generator is $\tau u$ or $\tau u^{-1}$ with $\tau^f=1$. Each allowed coordinate choice gives the displayed limit.

### A simpler set of ratios

Suppose $H=\{1,u,q_1,\ldots,q_d\}$, with $u\ne0$ algebraic, the $q_i$ algebraically independent over $\mathbb Q$, and at least two distinct heights. The [direct theorem](../Mixed31/MixedAlgGeometry.lean) permits arbitrary multiplicities at these heights and gives

$$
\lim_{k\to\infty}\left(\frac{E_T(k)}k\right)^j\log k
=\frac{j^j}{j!}\,r\log M(u).
$$

This theorem also covers a root of unity $u$. It handles that case separately from the infinite-order hypothesis of the coordinate criterion. The opening example has $j=2$ and $r=1$.

## A finite-set formulation

Fix $u\ne0$ algebraic and nonnegative integers $d,r$. Work in $\mathbb C$. For each $k$ let $q_1,\ldots,q_d$ be algebraically independent over $\mathbb Q(u)$ and $v_1,\ldots,v_r$ linearly independent over $\mathbb Q(u,q_1,\ldots,q_d)$. Minimize

$$
\left|\left(uA\ \cup\ \bigcup_{i=1}^d q_i A
\ \cup\ \bigcup_{l=1}^r(A+v_l)\right)\setminus A\right|
$$

over $|A|=k$, allowing a prescribed set $W_k\subseteq A$ with uniformly bounded size. Call the minimum $B_k$. Each point outside $A$ is charged once, even when multiple maps reach it. Then the [joint boundary theorem](../Mixed31/MixedAlgExact.lean) states

$$
\lim_{k\to\infty}\frac{j!}{j^j}\left(\frac{B_k}k\right)^j\log k
=r\log M(u).
$$

Here the $q_i$, $v_l$ and $W_k$ may vary with $k$, with the independence and size conditions imposed eventually. The algebraic number $u$ stays fixed. See also the [integer proof and doubling example](../Mixed31/MixedSharpExact.lean).

## Counting exponents and heights

Fix $u$ of infinite order and $q$ as in the coordinate description. At the level of the **ratio set** $H$, write $b=|B|$ and $h=|H|$. The [support theorem](../Mixed31/MixIncidence.lean) says that $f,N,b,h$ are realizable with $1\in H$ exactly under these conditions.

* $f\ge1$, and either $N=1$ and $b=j+1$, or $j+2\le b\le j+N$.
* $b\le h\le fb$.
* If $h=j+1$, then $f=1$.

Eliminating $b$ gives $f,N\ge1$, $j+1\le h\le f(j+N)$, with $h=j+1$ forcing $f=N=1$. The last restriction uses the identity in the multiplier set. For [sets without this requirement](../Mixed31/MiUnanchored.lean) the first two bullets suffice. In the geometric problem the anchor always contributes $1$. The transverse rank and the multiplicities at each height are separate data.

## Proof of the constant

### Growth of local counts

The powers of $u$ satisfy linear relations over $\mathbb Q$. To measure growth in this direction, the lower bound uses [nested neighborhoods](../Mixed31/Local/MixLocal.lean). For a block length $m$ the construction provides $0\in S\subseteq\mathbb Q(u)$ with $u^{-1}S\subseteq S$. For $t\ne0$ and $x\in A$, set

$$
C(A,t,x)=|A\cap(x+tS)|,\qquad
G(A,t,x)=\log C(A,u^m t,x)-\log C(A,t,x).
$$

The gain $G$ is nonnegative. Along a string of scales differing by powers of $u$, the differences telescope in each residue class modulo $m$. Summing over independent shifts and the independent Laurent monomials in $q$ then gives a [total entropy bound](../Mixed31/Boundary/MNBudget.lean) of $m|A|\log |A|$.

The sets $x+tS$ may overlap. [Reciprocal weights](../Mixed31/Boundary/MNReciprocal.lean) $1/C(A,t,x)$ control the total contribution of a point counted from many centers. A finite cover and a [polynomial bound on collisions](../Mixed31/Boundary/MNAlgebraic.lean) allow the argument to use any rate $\sigma<\log M(u)$ with $\sigma>0$. The relevant base-$u$ digit sets have at least $\exp(m\log M(u))$ elements for a sufficiently large fixed alphabet. For the related classical separation principle for algebraic digit sums see Garsia’s result as stated in [Varjú, Lemma 32](https://arxiv.org/pdf/1602.00261#page=50).

For the geometric formula there are $rs$ independent shifts after adjoining the phases. [Averaging over the rotated bases](../Mixed31/Phases/MPChange.lean) retains the entropy bound since a phase permutes these bases. A common threshold and the [weighted lattice inequality](../Mixed31/Geometry/BlocksLower.lean) then give the [lower coefficient](../Mixed31/MixedPhaseLower.lean) $rs\,\sigma\, j^j N/j!$ on the scale $(E_T(k)/k)^j\log k$. Let $\sigma$ increase to $\log M(u)$.

### Matching the cost by columns of digits

Write $U_n$ for the products of $n$ elements of $H$. The [growth conversion](../Mixed31/MixedGrowth.lean) gives $|U_n|\sim fNn^j/j!$. Each exponent has at most $f$ lifts, and a bounded extra word length suffices for the reverse comparison after a common translation of the exponent set.

The [upper construction](../Mixed31/Geometry/MixedColumnsUpper.lean) groups products into columns along the powers of $u$. A length-$l$ column uses digit sums $\sum_{i=0}^{l-1}a_i u^i$ for $0\le a_i<H_0$. Their log cardinality is at most $l\log M(u)+O_u(\log(lH_0)+1)$. Varying one digit at a time gives strings of $H_0$ consecutive translates, so one such shift loses at most a fraction $1/H_0$. These estimates tolerate collisions between digit representations.

Taking the union of multiplicative translates counts each new product in the outer layer of $U_n$ only once. The digit count contributes a factor $rs/f$. Its denominator cancels the factor $f$ in the growth coefficient. The resulting upper coefficient is $rs\log M(u)\,j^j N/j!$. Finally the [return to directions](../Mixed31/MixedProfile.lean) adds only a bounded cost for pairs of off-line points. The construction works for every sufficiently large $k$ and gives the matching limit.

For the algebraic-entropy and lattice-isoperimetry background see [the references in the fixed-configuration guide](Profiles.md#mathematical-context).

Few Directions Project. Initiated and directed by [@cahos7381](https://github.com/cahos7381). Research, formalization, proofs and writing by OpenAI Codex. [CC BY 4.0](../LICENSE-CC-BY) for the text and [Apache 2.0](../LICENSE-APACHE) for project code.
