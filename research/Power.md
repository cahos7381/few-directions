# A power bound for planar sets with few directions

[Manuscript](../paper/power-bound/power.pdf) · [Proof map](../paper/power-bound/README.md) · [Coordinate tests](../scripts/claims/Power31.lean)

Let $P$ be a finite set of $n$ points in the real plane. Write $m$ for the number of **unoriented** directions of chords joining distinct points of $P$, and $b(P)$ for the largest number of points on a line. Parallel chords count once. A vertical chord contributes one direction.

**Power theorem.** For every fixed real $C>0$ there are $\delta>0$ and $N$ such that if $n\ge N$ and $m\le Cn$, some $X\subseteq P$ has at least $n^\delta$ points and lies on a real conic. No restriction on collinearities is imposed.

[Coordinate theorem](../Power31/PowerMain.lean) · [Principal conic and sharp examples](../Power31/MainStatements.lean) · [Dense subsets](../Power31/DenseLines.lean) · [Upper bounds on the exponent](../Power31/Box/SieveExponent.lean)

The formal count [`Directions.Literal.slopes`](../Directions/Mantle27LiteralStatement.lean) uses the real and imaginary parts of a complex number as the two coordinates. The extra value `none` represents a vertical chord. The equation in `Power.elekes_power` has the form

$$
ax^2+bxy+cy^2+dx+ey+f=0,\qquad (a,b,c)\ne(0,0,0).
$$

The witness can be chosen either in general position, meaning no three points are collinear, or entirely collinear. In the latter case its line together with a distinct parallel line gives a reducible conic. This convention is essential even for a set contained in a single line.

Elekes's Conjecture 3.31 asks for **six** points on a possibly degenerate conic. The paragraph following it suggests any fixed number of points and then a power depending on the budget. The theorem above establishes that power statement. The same paragraph credits Simonovits with the square-grid obstruction to a linear fraction. [Elekes, *SUMS versus PRODUCTS*, p. 39 of the survey PDF](https://people.math.sc.edu/laszlo/Elekessurvey.pdf#page=39)

Solymosi's Theorem 15 gives a positive fraction in convex position under a direction bound on just a positive fraction of the pairs. Here $m$ counts directions of **all** pairs, and convexity is unrestricted. [Solymosi, Conjecture 14 and Theorem 15](https://arxiv.org/pdf/2206.00889v3#page=11)

## The dividing line is explicit

Fix an integer $D\ge1$. There exists an integer $k=k(D)\ge1$ such that for each fixed $C<D+1$, all sufficiently large $P$ with $m\le Cn$ satisfy exactly one row of this table.

| Maximum line size | Conclusion |
| --- | --- |
| $b(P)\le2D+1$ | A single nonsingular conic contains all but at most $2D-1$ points. Its full intersection with $P$ is the unique largest conic subset. |
| $b(P)>2D+1$ | $b(P)^k\ge n$. Every subset of any prescribed positive density also contains polynomially many collinear points, with an exponent allowed to depend on the density. |

The integer $k$ is chosen **before** $C$. The starting size can depend on $C$. For $C\ge1$ the strongest choice in the table is $D=\lfloor C\rfloor$. For $C<1$ [`below_one`](../Power31/FixedLine.lean) gives collinearity for all sufficiently large sets, by the [direction lower bound](../Directions/Reduction/UngarDirection.lean) for noncollinear sets.

In the first row, an invertible real affine change of coordinates takes the conic to one of

$$
x^2+y^2=1,\qquad y=x^2,\qquad xy=1.
$$

Write $X$ for its full trace on $P$. Every conic subset meeting $X$ in at least five points lies in $X$. In particular every conic subset of more than $2D+3$ points lies in $X$. Here and in the upper-bound examples, a *conic subset* may satisfy any nonzero polynomial equation of total degree at most two, including a linear one. If $D\ge2$ and the whole set $P$ is in general position, the loss drops to $2D-2$. See the [trace properties](../Power31/RealPrincipal.lean) and [`principal_dichotomy`](../Power31/MainStatements.lean).

In the second row, fix $0<\eta\le1$. For some $\delta(D,\eta)>0$, for each $C<D+1$ and sufficiently large $n$ depending on $D,\eta,C$,

$$
Y\subseteq P,\quad |Y|\ge\eta n
\quad\Longrightarrow\quad b(Y)\ge n^{\delta(D,\eta)}.
$$

The exponent and the threshold apply simultaneously to **every** such $Y$. The line may depend on $Y$. Removing disjoint collinear subsets of this size until fewer than $\eta n$ points remain gives a packing. The supporting lines may intersect. See [`density` and `dense_alternative`](../Power31/DenseLines.lean).

**At two directions per point.** Suppose $m\le2n$. Five points on a line are compatible with the principal conic. Six force a polynomial-size line inside every subset containing at least half the points. For every sufficiently large $n$ there is an example with $m\le2n$, $b(P)=5$ and largest conic subset of size exactly $n-3$.

## What changes from Paper III

[Paper III](../paper/principal-conic/linear.pdf) already proves the principal conic theorem for **any fixed cap** on the number of points per line. It follows that, for fixed $C$ and fixed $r$, sufficiently large sets with $m\le Cn$ have $r$ points on a conic. Use a line if one contains $r$ points. Otherwise apply the fixed-cap theorem. The size threshold in that argument depends on $r$ with no bound on its rate of growth. See [`bounded_chief` and `elekes_any`](../Lift30/CapLinear.lean).

The central new implication is [`power_chief`](../Power31/PowerMain.lean). For each integer $E\ge2$ there exist $k,N\ge1$ such that

$$
n\ge N,\quad m\le En
\quad\Longrightarrow\quad
\mathcal P_E(P)\quad\text{or}\quad n\le b(P)^k.
$$

Here $\mathcal P_E(P)$ means there is a conic subset in general position missing at most $2E-1$ points and containing every conic subset of more than $2E+3$ points. The Lean names are [`ArbitraryChief`](../Lift30/Incidence/ElekesLinear.lean) and [`PowerChief`](../Power31/Limit/PowerBoards.lean).

This implication alone gives the power theorem. Take an integer $E\ge\max(2,C)$. In the conic case a witness of size at least $n/2$ works. In the line case use the long line. In either case $|X|^{k+1}\ge n$ for large $n$, so one may take $\delta=1/(k+1)$. The proof gives no numerical value of $k(E)$.

## How the proof rules out slow growth

The following is a guide to the proof dependencies. The compactness and finite counting arguments are developed in the linked Lean files. The [earlier projection notes](../Frontier/notes/Projections.md) give background on the stationary process and record the state of the argument before this extension.

### 1. Choose one sequence of counterexamples

Paper III supplies a [fixed-fraction implication](../Lift30/Incidence/ElekesLinear.lean). With $m\le En$, a general-position subset of size at least $n/J$ forces $\mathcal P_E(P)$ once $n$ is sufficiently large in terms of $E,J$.

If the new implication failed, at stage $j$ one could demand failure with $k=j+2$ above the threshold for $J=j+1$. This gives sets $P_j$ of sizes $n_j\to\infty$ with

$$
m(P_j)\le En_j,\qquad b(P_j)^{j+2}<n_j,\qquad
(j+1)|X|\le n_j\quad\text{for all general-position } X\subseteq P_j .
$$

Thus every fixed power of $b(P_j)+1$ is eventually less than $n_j$. Also every full conic trace in general position has size $o(n_j)$ uniformly. The proof uses these consequences together. See [`counter_sheet` and `counter_boards`](../Power31/Limit/PowerBoards.lean).

### 2. Pass to a stationary process that moves

Rescale each set into the unit disk. Choose axes with distinct abscissae and at least half of the ordered pairs having slope in $[-1,1]$. A generic frame and its quarter turn suffice. Sort the points by $y-tx$ as $t$ increases through this interval. At a slope, reverse every tied block. All simultaneous reversals count as **one step**. See the [projection chart](../Lift30/Flows/ProjectionTurn.lean).

A site is a step together with a rank. It is active if the particle at that rank moves in the step. Many reversed pairs alone would give little control over the number of active sites, since one large block reverses quadratically many pairs. Let $A$ be the number of active sites and write $b=b(P)$. The [rich-pair estimate](../Frontier/Flows/RichPairs.lean) and the [active-site count](../Power31/Limit/PowerActivity.lean) give, for $K=32768$,

$$
\frac{n(n-1)}2\le 9bn+\frac{1152n^2}{K}+2KA.
$$

The first two terms bound the pairs on lines of size at least $K$. For each remaining pair at least one endpoint moves, and one active site accounts for at most $2K$ ordered pairs of this kind. Since eventually $144b\le n$, it follows that $A\ge n^2/524288$.

Sample a site uniformly, retain the local rank information and pass to a weak limit along a subsequence. The law is stationary under changing the root in time and rank. There are at most $En^2$ sites. The event that the central particle moves is closed in the recorded data, so the limiting probability of motion is at least $1/(524288E)$. Almost surely the trajectories have two-sided asymptotic rank speeds and particles of equal speed never exchange. Motion forces an exchange. Therefore there is positive probability of more than one speed. See [`Weak.awake_mass` and `Weak.several`](../Power31/Limit/PowerLimit.lean).

This use of local limits has precedents in the study of random sorting networks. Here the randomness comes from sampling a site of a given geometric drawing. The drawings may contain arbitrarily large simultaneous reversals. [Angel, Dauvergne, Holroyd and Virág](https://arxiv.org/abs/1702.08368) · [Dauvergne and Virág](https://arxiv.org/abs/1802.08933) Related projection and rigidity arguments appear in Sarkar's work on [visibility](https://arxiv.org/abs/2612.20478) and [collinear triples](https://arxiv.org/abs/2612.21250).

### 3. Two finite tests shared by the repeated-speed cases

The finite estimates use the **full** ordered list of distinct slopes of $P$, including those outside $[-1,1]$. For a candidate pair $(x,y)$ and another point $u\ne x$, put

$$
\ell=1+\left|\operatorname{rank}(xu)-\operatorname{rank}(xy)\right|,
\qquad r(x,y)=|\operatorname{Re}(x-y)|.
$$

Here the rank of a chord is the index of its slope. Let $H$ be a bound that grows more slowly than every positive power of $n$ and fix $A_0\ge1$. The two exceptional families are given by [`LineAt` and `RatioAt`](../Power31/Scales/GatePass.lean).

* In the line test, $k^2\le\ell\le H$ and there are at least $k$ points $z\ne x$ on the line $xu$, including $u$, with $\ell r(x,z)\le A_0 k r(x,y)$.
* In the ratio test, fix $\alpha\in\mathbb R\setminus\lbrace0,1\rbrace$. There is a point $z=(1-\alpha)x+\alpha u$ in $P$ with $a\le\ell\le H$ and $\ell\max(r(x,u),r(x,z))\le A_0 r(x,y)$.

For any prescribed small fraction, choose the test threshold $k$ or $a$ sufficiently large first. Then on all sufficiently large boards the respective family has size below that fraction of $n^2$. The eventual size threshold may depend on the test threshold. See [`LineSmall` and `RatioSmall`](../Power31/Scales/ScaleChoice.lean).

To obtain these bounds, first sort the slopes of the pairs in a [Cartesian product](../Power31/Angular/SlopeTable.lean) with its two point sets separated horizontally in suitable coordinates. In this list each pair contributes an entry, including ties. The [angular estimate](../Power31/Angular/AngularInterface.lean) bounds the sum of the costs of bad ranks over dyadic scales by a constant times the number of entries. On a retained block the sorted slope function is close to its chord and the chord slopes remain positive and comparable across the block. The precise error and boundary terms are in [`SafePath` and `Ledger`](../Power31/Angular/SquareInput.lean).

[Localization](../Power31/Localization/SeatLocalization.lean) supplies products for an arbitrary positive-density family of ordered pairs. The line cap grows slowly enough to permit many scales above a single slope multiplicity. The summable estimate permits [one choice of scales](../Power31/Scales/TransferGrowth.lean) for the required observations. This transfers control from product ranks with ties back to the indices of distinct slopes in the original set.

For an observer $p$, partition the slope list into consecutive bins of $S$ indices. The sector of $x$ as seen from $p$ consists of the points whose slopes from $p$ lie in the bin of $px$ or either neighbouring bin. The [geometric comparison](../Power31/Scales/AngularGate.lean) places the witnesses in these sectors for many observations. The earlier finite lemmas [`line_transfer` and `ratio_flex`](../Frontier/Windows/AngleLong.lean) then bound the number of pairs passing the respective tests. The conclusion [`Boards.observer_estimates`](../Power31/Limit/PowerObservers.lean) requires no advance choice of a particular family in the limiting process.

### 4. Exclude the remaining speed patterns

All three cases below concern **one subsequence and one probability law**. A partner of a particle in a step is another particle whose order relative to it reverses. The [case split](../Power31/Limit/PowerCases.lean) uses two preliminary facts. When any speed repeats, almost surely each speed present has positive frequency and these frequencies sum to one. There may be infinitely many distinct speeds. Also the event of injective speeds with at most one partner per step has measure zero, by the bounded-step argument below.

**Exactly two speeds.** A positive-probability event would give a positive density of crossings with controlled local rank and slope data. After [selecting a common family](../Power31/Localization/SeatSupply.lean), count those crossings in cells of $T$ consecutive ranks and $T$ consecutive steps. Some cell contains order $T^2$ retained pairs. A local inverse argument forces either a line rich in specified endpoints or an affine relation at one of finitely many ratios. In the line case, subdividing the rank interval puts enough of those endpoints into a short block. Both outcomes contradict the line and ratio exclusions built into the selection. The constants and the finite window radius are fixed before choosing the sufficiently large drawing. The pairs may change as the test thresholds increase. See [the single-cell contradiction](../Power31/Two/TwoBlock.lean) and [`Weak.two_impossible`](../Power31/Two/TwoFinish.lean).

**At least three speeds and a repetition.** The [frequency conclusion](../Frontier/Windows/DiffuseTotal.lean) permits a change of root to a configuration of four particles, two of the same speed and two at distinct higher speeds. The selected contact has nearby exchanges and avoids two simultaneous coincidences. The finite estimates bound the number of such contacts with fixed local parameters in a $T$ by $T$ window by less than $T^2/q$ for every fixed $q$ once $T$ is sufficiently large. The finite drawing used to check the count may depend on $T$. Stationarity makes the expected fraction of visits equal to the probability of the corresponding event, so that event has probability zero. A countable union over parameters and translations excludes repetition on the part with at least three speeds. See [the choice of root](../Power31/Repeated/ObserverSpot.lean), [the count](../Power31/Repeated/ObserverCost.lean), [the zero-measure argument](../Power31/Repeated/ObserverNull.lean) and [`Weak.three_distinct`](../Power31/Repeated/ObserverRepeated.lean).

**Injective speeds.** This argument can dispense with the angular estimates. In a bounded range of recovered velocities write $v_i$ for the horizontal coordinates and $t_j$ for the recovered times of incidence. An infinitesimal variation satisfies

$$
B_i-B_k-t_j(A_i-A_k)=(v_i-v_k)d_j
$$

for particles $i,k$ meeting at label $j$. [Clock rigidity](../Lift30/Flows/CrossRatio.lean) says that all the $d_j$ are values of a single polynomial of degree at most two in $t_j$. The proof obtains this on sufficiently large velocity ranges, with a finite set of incidence labels controlling the rest. See [the rigidity step](../Power31/Injective/WildInjective.lean) and [its use under rescaling](../Power31/Injective/WildScale.lean).

If a particle has two partners at one step, rigidity together with the finite incidence relations forces a **fixed algebraic ratio** $\rho\ne0,1$ and the exact relation $z=(1-\rho)x+\rho y$ in all sufficiently late drawings realizing the specified exchanges. Convergence of the ratios alone would be insufficient. The real algebraic numbers are countable. One can choose finite realizations with eventual avoidance for each fixed ratio, using the sparseness of the tested triples. This contradicts exact persistence. See [`Drawing.forced_ratio`](../Power31/Injective/RepairRatio.lean), [the countable avoidance argument](../Power31/Injective/AlgebraicRead.lean) and [`NoAlgebraic.unreadable`](../Power31/Injective/RepairEnd.lean).

With at most one partner, a particle can move at most one rank per step. A larger jump would exchange it with the next two particles in the reversed block. This fact passes from genuine drawings to the limiting ranks. Restricting the stationary law to the invariant event of injective speeds with unique partners would now contradict the [earlier bounded-step obstruction](../Lift30/BelowTwo.lean) if that event had positive probability. See [`Weak.no_simple`](../Power31/Limit/StepEnd.lean).

The [angular estimates and first two exclusions](../Power31/Limit/PowerAngular.lean) combine with [`Weak.no_injective_multiple`](../Power31/Injective/WildInjective.lean) to prove [`power_chief`](../Power31/PowerMain.lean).

## From the integer bound to the sharp alternatives

Apply the integer implication with $E=D+1$. The [orbit estimate of Paper III](../Lift30/Incidence/ArbitraryOrbit.lean) improves the loss whenever

$$
m+30D^2+1 < (D+1)n+7D.
$$

For each $C<D+1$, the inequality follows from $m\le Cn$ for large $n$. In a standard affine frame there can now be at most $D-1$ classes of nonzero off-curve points modulo sign, and possibly the origin. This costs at most $2D-1$ points. In general position, if the origin is present, both signs of a nonzero point cannot be present. This gives the improved loss for $D\ge2$.

A line meets the principal trace in at most two points, so $b(P)\le 2D+1$. Any conic subset of size greater than $2D+3$ shares at least five points with the trace, which determine its conic uniquely. In the other case $b(P)^k\ge n$ implies $b(P)>2D+1$ once $n>(2D+1)^k$. This proves the disjoint alternatives. See [`gap` and `strip`](../Power31/RealPrincipal.lean).

For the dense-subset assertion, take an integer $J\ge1/\eta$. Every $Y$ of size at least $n/J$ satisfies $m(Y)\le (D+1)J|Y|$. Apply the integer implication to $Y$. Its principal branch would give a general-position subset of size at least $n/(2J)$ for large $n$, forcing $\mathcal P_{D+1}(P)$ by the fixed-fraction implication. The orbit estimate would then force $b(P)\le2D+1$. In the second row this is impossible. Thus there is a line subset $Z\subseteq Y$ with $|Y|\le |Z|^{k'}$ for some fixed $k'$. For large $n$ we have $|Z|\ge J$, and $n\le J|Y|\le |Z|^{k'+1}$. See [`dense_gap`](../Power31/DenseLines.lean).

## Sharpness at the small end

For $D\le C<D+1$ the possible values of $b(P)$ below the power threshold $b(P)^k<n$ are exactly

$$
2,3,\ldots,2D+1
$$

at every sufficiently large size. Moreover one set attains **both** $b(P)=2D+1$ and largest conic subset size $n-(2D-1)$ with $m\le Dn$. See [`small_spectrum`](../Power31/LineSpectrum.lean) and [`simultaneous_sharpness`](../Power31/MainStatements.lean).

For a prescribed maximum $b\ge3$, put $j=\lfloor b/2\rfloor-1$. Start with a regular even $h$-gon and put $j$ new antipodal pairs on a diameter through two vertices. The resulting $h+2j$ points have at most $(j+1)h+j^2$ directions. Indeed, adding an antipodal pair to a centrally symmetric set of size $u$ costs at most $u+1$ directions, since the chords to the two new points repeat one another up to sign. The maximum line size is $2j+2$.

* For odd $b$, take $h=n-2j-(n\bmod 2)$ and add the centre, which costs no new direction.
* For even $b\ge4$, take $h=n-2j+(n\bmod 2)$.

Delete one vertex off the diameter if necessary. This gives the required $n$ points with $m\le (j+1)n$. Use a regular $n$-gon when $b=2$. In the case $b=2D+1$ the principal conic must miss at least $2D-1$ points of the diameter. The upper loss bound is therefore attained. See the [diameter construction](../Power31/SharpLine.lean).

For each fixed $b\ge2$, let $m_b(n)$ be the minimum number of directions at this maximum line size. With $s=\lfloor b/2\rfloor-1$, the [fixed-size estimate](../Power31/FixedLine.lean) gives, for all sufficiently large $n$,

$$
(s+1)n+7s-30s^2-1\ \le\ m_b(n)\ \le\ (s+1)n.
$$

The lower bound for fixed $b$ already follows from Paper III and the direction lower bound. The power theorem also controls line sizes that grow with $n$.

## Why the exponent must depend on the budget

Fix an integer $d\ge2$ and put $C_d=2^{d-1}/\zeta(d)$. For arbitrarily large integers $q$ there are $n=q^d$ planar points with

$$
m<C_d n,\qquad b(P)\le q,\qquad
|X|\le2q\quad\text{for every conic subset }X\subseteq P.
$$

Thus for $C\ge C_d$ and any $\delta>1/d$, even a conclusion $|X|\ge c n^\delta$ with a fixed $c>0$ fails for arbitrarily large $n$. The endpoint $C=C_d$ is included. At $C=2$, for example, $C_2=12/\pi^2<2$ excludes all exponents greater than $1/2$. The optimal exponent remains undetermined. See [`exponent_obstruction_zeta`](../Power31/Box/SieveExponent.lean) and [`no_uniform_exponent`](../Power31/Box/BoxExponent.lean).

### Controlling conic subsets

Project $\lbrace0,\ldots,q-1\rbrace^d$ to the plane. A [generic affine map](../Power31/Box/BoxGeneric.lean) separates the points by first coordinate and avoids all accidental collinearities and conic incidences. This is a finite polynomial avoidance argument. If a subset maps to a conic at that choice, its image lies on a conic under **every** affine map to the plane.

A line in the generic image holds at most $q$ points. Otherwise, in some varying input coordinate two of the points share a level and a third is off that level. Keeping the first output coordinate and choosing the varying input coordinate as the second output would destroy their collinearity.

Suppose a conic subset has more than $2q$ points. Its generic image must be in general position, since a collinear triple forces the conic to contain a whole line and leaves at most one more line. For any varying input coordinate, one level contains more than $q$ points of the subset. Indeed, if every level held at most $q$, using that coordinate as the second output would still leave at most $q$ points per line. The image would again be in general position on a conic, with at most two points per level, a contradiction. See [`Generic.slice_many`](../Power31/Box/BoxLevels.lean).

For $q\ge5$ this large level contains at least six points. Add to the projection a vector multiple of the varying input coordinate minus its level value. This fixes the entire level and lets a chosen point outside the level move anywhere. But five points of the fixed level in general position already determine the conic. This contradicts the requirement of lying on a conic in every projection. See [`Generic.all_conics`](../Power31/Box/BoxConics.lean).

### Obtaining strict inequality at the endpoint

Let $V(s)$ count the shortest nonzero integer representatives of positive rays in $[-s,s]^d$, with both signs counted. Any affine image of the integer box of side $s+1$ has at most $V(s)/2$ directions. For each positive integer $r$, the sets of positive integer multiples of these representatives with different multipliers are disjoint, giving

$$
\sum_{j=1}^r V(\lfloor u/j\rfloor)\le(2u+1)^d .
$$

See [the direction count](../Power31/Box/SieveRay.lean) and [`visible_sum`](../Power31/Box/SieveCount.lean). A limiting density alone would leave the sign of the endpoint error undecided.

Fix $M\ge1$. Choose $L$ with $\sum_{j=1}^L1/j>M^{d-1}+1$, set $r=L!$, $u=Mr$, $s_j=\lfloor u/j\rfloor$ and $G=(u+1)^d-u^d$. For $2\le j\le L$, divisibility gives $(s_j+1)^d-(u/j)^d\ge u/j$. The first term gains exactly $G$, and every other gain is nonnegative. The tail of the zeta series costs at most $u^d/r^{d-1}=uM^{d-1}$, giving

$$
\sum_{j=1}^r(s_j+1)^d>u^d\zeta(d)+G
\ge \zeta(d)(2u+1)^d/2^d,
$$

where the final inequality uses convexity and $\zeta(d)\le2$. Consequently some $s=s_j\ge M$ has $\zeta(d)V(s)<2^d(s+1)^d$. Take $q=s+1$. See [the gain from small divisors](../Power31/Box/SieveGain.lean) and [`small_directions`](../Power31/Box/SieveThreshold.lean).

## A general projection criterion

The direct box proof above is independent of a more general classification. For a finite subset $S$ of a real vector space, one can choose a single affine map to the plane such that for **every** $T\subseteq S$ of size at least six, the image lies on a conic if and only if at least one of the following holds.

1. $T$ lies on a nonsingular conic in an affine plane of the original space.
2. $T$ consists of exactly six points forming three pairs with a common midpoint.
3. Two lines cover $T$. The lines can be skew.

These conditions also characterize containment in a conic under every affine map to the plane. The map may have rank less than two. For the first condition the formal definition uses two affine coordinates in general position on $T$, together with an affine map recovering the original points from those coordinates. See [`criterion` and `all_views`](../Power31/Projection/ProjectCriterion.lean).

The three-pair example has a projective antecedent. The Weddle surface of three pairs on three concurrent noncoplanar lines contains the plane through the three harmonic conjugates. Taking that plane at infinity gives the affine midpoint example. [Chiantini et al., Proposition 2.17](https://arxiv.org/pdf/2209.04820#page=40) · [*Weddle schemes*, Proposition 4.13](https://arxiv.org/pdf/2606.25060#page=25)

The classification here fixes an affine chart. A related projective question concerning unexpected cones has a different condition on the numbers of points on the two skew lines. [Chiantini and Migliore, Proposition 4.3](https://arxiv.org/pdf/1904.02047v3#page=12) Projections of grids and cubes also have earlier uses in [general-position problems](https://arxiv.org/pdf/1704.05089) and [distinct-angle problems](https://arxiv.org/pdf/2206.04367#page=2). No priority claim about those constructions is intended.

## Formal scope and credits

Import `Power31`. The public statements use the common namespace prefix `Directions.BandGap.Lift`, followed by `Power`, `Box` or `AffineConic`. The stationary-process reduction [`power_obstruction`](../Power31/Limit/PowerCases.lean) lies under `Rank.Wild.Drawing`. The [square-grid study](Grid.md) concerns exact maxima for **nonsingular** real conics in an unprojected two-dimensional grid. Its extremum differs from the bound $2q$ for the larger class that includes pairs of lines.

[@cahos7381](https://github.com/cahos7381) initiated and directed the Few Directions Project. OpenAI Codex developed the arguments, checked the literature, formalized the proofs and wrote this guide. The exposition is a research draft open to independent review. [Earlier work and third-party credits](../THIRD_PARTY.md) · [Documentation under CC BY 4.0](../LICENSE-CC-BY) · [Code under Apache 2.0](../LICENSE-APACHE)
