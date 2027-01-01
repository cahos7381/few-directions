# Growth and exact constants for a fixed off-line set

[Results index](../RESULTS.md) · [Uniform bounds and Lehmer’s problem](Excess.md) · [Mixed multipliers](Mixed.md)

Fix a finite $T\subset F\times F^\times$ over $F=\mathbb R$ or $\mathbb C$. Place $k\ge2$ points $A\times\{0\}$ on the baseline, where $A\subset F$. Let $D(P)$ count directions determined by $P$ over $F$. We study

$$
E_T(k)=\min_{|A|=k} e(A,T),\qquad
e(A,T)=\max\{0,D((A\times\{0\})\cup T)-k-1\}.
$$

Choose either an unrestricted minimum or a minimum subject to $0,1\in A$. The choice may vary with $k$ in the limits below. The [minimum is attained](../Profile31/Fibres/FibreMin.lean). If $T$ is real, the [sets of attainable excesses](../Profile31/CGRealMin.lean) agree for real and complex $A$. Indeed, a [real-linear projection](../Profile31/Real/CGRealProject.lean) fixing the real line can avoid the finitely many coincidences between baseline coordinates and between direction labels. The [Cartesian formulation](../Facets31/Real/CGRealEnd.lean) uses ordinary real slopes.

Write $L=\log k$ and $\ell=\log L$. We use $L,\ell$ in asymptotics as $k\to\infty$.

## Reading the order from the heights

Call $T$ admissible if it is noncollinear and some height ratio has infinite multiplicative order. For any nonempty $T$ choose an anchor $p\in T$ and form

$$
\lambda_w=p_2/w_2,\qquad H=\{\lambda_w:w\in T\},\qquad
\Gamma=\langle H\rangle\subset\mathbb C^\times.
$$

For admissible $T$, let $q_1,\ldots,q_a$ be a maximal algebraically independent subfamily of $H$ over $\mathbb Q$. Test whether **every** $\lambda\in H$ satisfies

$$
\lambda^n=q_1^{b_1}\cdots q_a^{b_a}
\quad\text{for some }n\ge1,\quad b_i\in\mathbb Z.
$$

The integers may depend on $\lambda$. The [classification](../Profile31/TypeMain.lean) gives exactly two cases.

| Test | Growth of $E_T(k)$ |
| --- | --- |
| All pass | $\Theta_T\big(k(\ell/L)^{1/a}\big)$, with $a\ge1$ |
| At least one fails | $\Theta_T\big(k/L^{1/(a+1)}\big)$, including $a=0$ |

Both $a$ and the outcome of the test are independent of the anchor and the chosen subfamily. The [bounds for finite $k$](../Profile31/Types/TypeLaw.lean) use $1+\log(1+k)$ and its logarithm plus one, so the bounds make sense from $k=2$. The lower bound holds for every $A$, and the upper construction can include $0,1$. Fix $s\ge1$. With $1/s$ as the exponent on $\ell/L$ or $1/L$, each row is realizable with $m$ noncollinear points strictly above the baseline if and only if $m\ge\max(3,s+1)$. See [`example_iff`](../Facets31/Orders/ExampleCartesian.lean).

When the test succeeds, the multipliers have [Laurent monomial coordinates](../Profile31/Types/TypeBase.lean) up to roots of unity. [The lower bound for independent height ratios](../Profile31/Orders/CGDimension.lean) and [finite boxes of monomials](../Profile31/Laurent/CGBoxEnd.lean) give matching inequalities. When the test fails, the upper bound uses a [filtered vector space construction](../Profile31/Orders/CGTranscendence.lean) over a field of transcendence degree $a$. For a failing ratio, a [polynomial specialization argument](../Profile31/Specialization/CGAmoeba.lean) gives either an algebraic element of infinite order in $\Gamma$ or a locally expanding branch. In the first case the [algebraic multiplier](../Profile31/Orders/CGMixedRank.lean) supplies growth in one extra direction. In the second case [expansion after specialization](../Profile31/Torus/ExpandGeometry.lean) controls collisions between finite words. Both lead to the power $a+1$ in the bound $e^{a+1}L\gg_T k^{a+1}$.

### The other configurations

The [full classification](../Profile31/TypeComplete.lean) includes all $T$ that fail admissibility.

* Suppose every height ratio is a root of unity and $w_1=c+bw_2$ for all $w\in T$ and some $c,b$. Then $E_T(k)=O_T(1)$. With **no** marked points the minimum is zero exactly when $f\mid k-1$, where $f$ is the order of the group of height ratios. Use $f=1$ for the empty set. See the [cyclic criterion](../Profile31/Inactive/CGRankZero.lean) and [period theorem](../Profile31/Inactive/CGRank.lean).
* In all other nonadmissible cases there is a unique positive integer $t$ with $E_T(k)=\Theta_T(k^{1-1/t})$. This allows $t=1$, giving bounded excess with a positive lower bound.

To recover $t$, use the [affine maps from directions](Excess.md#encode-directions-by-affine-maps) with multipliers $\lambda_w$ and translations $b_w=p_1-\lambda_w w_1$. If all multipliers are one, take the additive rank of the translations. For a common fixed point and some infinite-order multiplier, take the multiplicative rank of $\Gamma$. In the remaining case choose a map $g$ of multiplier different from one and take the additive rank of $\{[g,g_w]/u:w\in T,\ u\in\Gamma\}$. These [rank rules](../Profile31/Inactive/CGRankCharts.lean) use integer independence. The finite-rank lattice supplies the exponent through its boundary growth.

## Two heights and the cost of overlap

Suppose $T$ is noncollinear and uses just two heights with ratio $q$. Define

$$
R=\dim_{\mathbb Q(q)}\operatorname{span}_{\mathbb Q(q)}
\{w_1-v_1:w,v\in T,\ w_2=v_2\}.
$$

The [two-height limits](../Profile31/LevelLimit.lean) and [gap-rank identity](../Profile31/LevelGaps.lean) give

$$
\begin{aligned}
E_T(k)L/k &\longrightarrow R\log M(q) &&\text{for algebraic }q,\\
E_T(k)L/(k\ell)&\longrightarrow R &&\text{for transcendental }q.
\end{aligned}
$$

Here $M(q)$ uses the [primitive integer polynomial](../Profile31/Mahler/AQBasic.lean) of $q$. A root of unity gives zero in the first limit. For the same form of limits at more than two heights with $\Gamma$ of free rank one, the [cyclic progression theorem](../Facets31/StripMain.lean) chooses two extreme exponents for $q$ and computes the dimension from a [finite set of rescaled translations](../Facets31/Cyclic/StripBase.lean).

The triangle $T_q=\{(0,1),(-1,1),(0,1/q)\}$ distinguishes several possible boundary counts. For $q\ne0$ and $|A|=k$, put

$$
X=(A+1)\setminus A,\quad Y=qA\setminus A,\quad
I=\{x\in A:qx\notin A\text{ or }qx+1\notin A\}.
$$

For each row let $B(k)$ be the minimum of the indicated quantity over $A\subset\mathbb C$. For fixed algebraic $q\ne0$, [all five limits](../Profile31/LCMain.lean) of $B(k)L/k$ equal $\log M(q)$. For transcendental $q$ we have the following [finer estimates](../Facets31/CGSeparateEnd.lean), even if $q$ changes with $k$ and is only eventually transcendental.

| Quantity minimized | $B(k)L/k$ |
| --- | --- |
| Triangle direction excess $e(A,T_q)$ | $\ell+o(1)$ |
| Joint outer boundary $\lvert X\cup Y\rvert$ | $\ell+o(1)$ |
| Exiting inputs $\lvert I\rvert$ | $\ell+o(1)$ |
| Sum $\lvert X\rvert+\lvert Y\rvert$ | $\ell+1+o(1)$ |
| Maximum $\max(\lvert X\rvert,\lvert Y\rvert)$ | $\ell-\log\ell+o(1)$ |

The two losses can overlap. Charging them separately changes the additive term. A [higher-dimensional translation estimate](../Facets31/CGSharpDEnd.lean) also allows $b\ge1$ independent shifts $v_i$ over $\mathbb Q(q)$ for real transcendental $q$. Take $(0,1),(0,1/q)$ and $(-v_i,1)$ for $1\le i\le b$. For $\ell\ge64$ and $b^2\le L$,

$$
-\frac{16b}{\ell}\le \frac{E_T(k)L}{k}-b\ell+\log(b!)\le\frac{28b}{\ell}.
$$

This bound is uniform in the multipliers and shifts under these hypotheses. The number of multiplicatively independent height ratios stays one.

## Integer limits and their formula

For each fixed $d\ge1$, define

$$
J_d(T,k)=\frac{d!}{d^{d-1}}\left(\frac{E_T(k)}{k}\right)^d\frac{L}{\ell}.
$$

For **every** fixed real or complex $T$, $J_d(T,k)$ converges to a nonnegative integer or to $+\infty$. One finite positive subsequential limit already forces that limit along the whole sequence, for either marking choice. See the [complex trichotomy](../Toric31/ToricQuantized.lean), [rigidity](../Toric31/ToricRigidity.lean) and [real statement](../Toric31/ToricReal.lean).

The growth table locates the nonzero cases. For an admissible $T$, write $s=a$ in the first row and $s=a+1$ in the second. For $s>d$ the limit is infinite. For $s<d$ it vanishes. At $s=d$ the first row gives a positive integer, and the second gives zero. All nonadmissible $T$ give zero.

### Computing the positive integer

Suppose $T$ is admissible, every ratio passes the test and $a=d$. Keep $p\in T$ and choose $z\in T$ with $z_2\ne p_2$. Define

$$
c_w=-\frac{p_2\det(z-p,w-p)}{z_2w_2},
\qquad r=\dim_{\mathbb Q(H)}\operatorname{span}_{\mathbb Q(H)}\{c_w:w\in T\}.
$$

This [transverse rank](../Toric31/Coordinates/ToricModel.lean) measures the independent additive directions of the commutators. Let $f$ be the order of the torsion subgroup of $\Gamma$. Choose lifts $t_1,\ldots,t_d$ of a basis of the free quotient. Write each element of $H$ as $\tau t_1^{b_1}\cdots t_d^{b_d}$ with $\tau^f=1$. The set $B\subset\mathbb Z^d$ of exponent vectors contains zero and generates the whole lattice. The $t_i$ can be chosen algebraically independent. See [coordinate existence](../Toric31/ToricBase.lean), the [coordinate conditions](../Toric31/ToricCoordinates.lean) and [change of basis](../Toric31/ToricUniqueness.lean).

Define the normalized volume by the sumsets $nB=B+\cdots+B$ with $n$ summands. The [exact formula](../Toric31/ToricProfile.lean) is

$$
V=d!\lim_{n\to\infty}\frac{|nB|}{n^d}\in\mathbb Z_{>0},\qquad
\lim_{k\to\infty}J_d(T,k)=r\varphi(f)V.
$$

Here $\varphi$ denotes Euler’s totient. The formal proof uses a discrete definition of volume. [Eventual polynomiality](../Toric31/Growth/CGKhov.lean) and [finite differences](../Toric31/ToricIntegral.lean) turn the positive leading coefficient into an integer after multiplication by $d!$.

**Example.** For algebraically independent positive real $u,v$ and an integer $D\ge2$, take

$$
T=\{(1,1),(0,1/u),(0,1/v),(0,1/u^D)\}.
$$

Here $f=r=1$ and $B=\{0,(1,0),(0,1),(D,0)\}$. Its normalized volume is $D$, so $E_T(k)\sim k\sqrt{D\ell/L}$. For $D=1$ use $(2,1)$ as the fourth point. The exponent support is then the standard simplex.

### Why this coefficient appears

Conjugating the affine maps by $x\mapsto(\lambda_z-1)x+b_z$ replaces their translation terms by $c_w$. The independent translation directions over $\mathbb Q(H)$ split into $r\varphi(f)$ directions over $\mathbb Q(t_1,\ldots,t_d)$ when one expands the roots of unity in a rational basis. See the [frame construction](../Toric31/Coordinates/ToricFrame.lean).

Let $U$ be the rational span of these expanded translation directions. The spaces $t^n U$ for $n\in\mathbb Z^d$ form a direct sum, where $t^n=\prod_i t_i^{n_i}$. For finite $I\subset\mathbb Z^d$, the [entropy bound](../Toric31/Entropy/GLBlock.lean) is

$$
\sum_{n\in I}\sum_{x\in A}\log |A\cap(x+t^nU)|\le k\log k.
$$

Each affine map of exponent $b$ moves these cosets from index $n$ to index $n+b$. A common threshold on the logarithmic counts yields sets of lattice indices whose growth is controlled by the excess. Averaging over thresholds bounds the number of changes of membership. Applying [weighted lattice isoperimetry](../Toric31/Boundary/IsoWeight.lean) to these sets gives the [lower bound](../Toric31/GLLower.lean). With $\kappa=V/d!$ the coefficient before the normalization $d!/d^{d-1}$ is $r\varphi(f)d^{d-1}\kappa$.

For the [matching upper construction](../Toric31/ToricUpper.lean), the distinct multiplicative products grow with coefficient $f\kappa$. Representing the $f$ phases in a space of dimension $\varphi(f)$ changes this coefficient by a factor $\varphi(f)/f$. Finite sets of prescribed baseline points can be included. Chords inside $T$ cost at most $|T|^2$ extra labels. Together these estimates give the [same constant from both sides](../Toric31/ToricLimit.lean).

## Prescribing points and heights

Let $m\ge3$ and $2\le h\le m$. Require $T$ to be noncollinear, with $m$ points at exactly $h$ distinct nonzero heights. Zero always occurs. The table lists **all other** limits of $J_d$, writing $D$ for a positive integer.

| Heights | Positive real | Either sign allowed | Complex |
| --- | --- | --- | --- |
| $h\le d$ | None | None | None |
| $h=d+1$ | $1,\ldots,m-2$ | $1,\ldots,m-2$ | $1,\ldots,m-2$ |
| $h\ge d+2$ | $+\infty$ and $h\le d+D$ | $+\infty$ and $h\le2(d+D)$ | $+\infty$ and $h\le C_d(D)$ |

See the [positive-height](../Toric31/HeightJoint.lean), [signed-height](../Toric31/HeightSigned.lean) and [complex-height](../Toric31/HeightComplex.lean) theorems. The complex case uses the finite bound

$$
C_d(D)=\max_{\substack{1\le f\le2D^2\\\varphi(f)\mid D}}
f\left(d+\frac{D}{\varphi(f)}\right).
$$

For a finite positive limit $D$, every exponent has at most $f$ lifts to $H$. The [support inequality](../Toric31/ToricExponentSupport.lean) gives $|B|\le d+V$, so $h\le f(d+V)$. In the positive real case $f=1$, and for real heights of either sign $f\le2$. In the complex case $\varphi(f)\mid D$ and $f\le2\varphi(f)^2$. For $h\ge d+2$, stretched simplices with a [choice of roots of unity above each exponent](../Toric31/Coordinates/ToricPhaseSupport.lean) realize the required counts. For a set $H$ obtained this way with $1\in H$, take the points $(0,1/u)$ for $u\in H\setminus\{1\}$ and $(j,1)$ for $1\le j\le m-h+1$. These configurations have transverse rank one. At $h=d+1$ the range comes from varying that rank. Even [prescribed multiplicities at independent heights](../Facets31/FreeHeightRealize.lean) permit every positive value up to $m-2$.

For odd $D$ the [complex bound](../Toric31/Spectrum/HJCap.lean) is $2(d+D)$. For even $D$ the choice $f=6$ gives at least $6d+3D$. For example $d=2$ and $m=h=12$ allow $2$ and $4$, while $3$ is impossible. More generally, for each $d$ and nonnegative integers $b,D_0$, [arbitrarily isolated coefficients](../Toric31/HeightIsolated.lean) occur. There are $D>\max(b,D_0)$ and $h\ge d+2$ such that for every $m\ge h$, the only attainable integer in $[D-b,D+b]$ is $D$.

If only $m$ is specified, [positive real heights suffice](../Toric31/ToricReal.lean). The range is $\{0\}$ for $m\le d$, then $\{0,1,\ldots,d-1\}$ for $m=d+1$, and all nonnegative integers together with $+\infty$ for $m\ge d+2$.

## Taking the maximum after minimizing on the baseline

Fix $s\ge2$ and $1\le d\le s$. For each $k$, first choose a set $T$ of $s+1$ off-line points at **at most** $d+1$ heights, then minimize over $A$. The [maximal normalized minimum](../Facets31/FreeMinimax.lean) satisfies

$$
\lim_{k\to\infty}\max_T J_d(T,k)=s-1.
$$

This holds for unrestricted complex configurations and also for noncollinear real configurations using **exactly** $d+1$ positive heights. The fixed-configuration table gives examples approaching this constant. The upper bound in the maximum needs uniform control over all allowed coordinates.

One can even require each off-line point to have height $2^b$ and horizontal coordinate $0$ or $2^a$ for nonnegative integers $a,b$. In this [discrete family](../Toric31/DyadicReal.lean), every single fixed configuration has limit zero. Nevertheless the [maximum at each size](../Toric31/Dyadic/DyadicMaxPrices.lean) has the [same limiting constant](../Toric31/DyadicMaxLimit.lean), including when the minimizing baseline must be rational. Every exact maximizer eventually has [at least one coordinate above any given bound](../Toric31/DyadicMaxEnd.lean).

Here is how a discrete family can retain a large minimum. At a fixed $k$, testing whether two chords are parallel is an affine equation in the baseline coordinates, since the vertical differences are given. These equations and their negations, together with distinctness and marking constraints, describe all possible equality patterns. Elimination leaves finitely many coefficient tests. A [specialization preserving those tests](../Toric31/TransferGeometry.lean) preserves the whole attainable spectrum. [Power substitutions](../Toric31/Specialization/TransferPower.lean) can do this simultaneously through any fixed cutoff $K$. Indeed a [single sequence of configurations](../Toric31/DyadicMoving.lean) eventually reproduces every finite table through $K$ of a fixed example with limit $s-1$. The cutoff is fixed before taking the eventual agreement. [Descent to the coordinate field](../Toric31/TransferDescent.lean) explains the rational-baseline version.

## Mathematical context

Several ingredients have classical antecedents.

* [Erschler](https://link.springer.com/article/10.1023/A:1025849602376) studies isoperimetric profiles of wreath products up to multiplicative constants. [Stankov, Theorems 2.1, 2.2 and 2.6](https://arxiv.org/pdf/2111.09158#page=3), gives exact results for particular group boundaries, including an edge-boundary theorem for $\mathrm{BS}(1,2)$. Here the set being minimized over lies in a field on which affine maps act. The distinction between an outer boundary, exiting inputs and a sum of losses matters even in the second term.
* [Giordano Bruno and Virili](https://arxiv.org/abs/1111.1287) identify the algebraic entropy of a rational linear endomorphism with the logarithmic Mahler measure of its characteristic polynomial. This provides a comparison for the growth of digit sums.
* [Khovanskii’s polynomiality theorem](https://www.math.utoronto.ca/~askold/1995-Faa-2-english.pdf#page=1) underlies the discrete-volume calculation. [Koutsoukou-Argyraki and Paulson](https://isa-afp.org/entries/Khovanskii_Theorem.html) give an earlier formal proof in Isabelle.
* For lattice vertex boundaries see Ruzsa’s theorem as stated in [Barber and Erde, Theorem 2](https://arxiv.org/pdf/1707.04411#page=5). The iteration principle used in this setting appears in [Petridis, Theorem 3.1](https://arxiv.org/pdf/1101.3507#page=7). The finite sumset inequality behind the support bound is the equal-summand case of [Matolcsi and Ruzsa, Theorem 1.5](https://arxiv.org/pdf/0810.1485#page=2). The [finite inequality](../Toric31/Volume/TVDimension.lean) gives the [bound on the exponent support](../Toric31/Coordinates/ToricVolume.lean) directly from the discrete data.

Few Directions Project. Initiated and directed by [@cahos7381](https://github.com/cahos7381). Research, formalization, proofs and writing by OpenAI Codex. [CC BY 4.0](../LICENSE-CC-BY) for the text and [Apache 2.0](../LICENSE-APACHE) for project code.
