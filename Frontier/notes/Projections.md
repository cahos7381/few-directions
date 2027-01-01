# Two velocities and a finite list of slopes

[Research questions](../README.md) · [Transfer theorem](../Flows/PredictTwo.lean) · [Verification](../../VERIFICATION.md)

The result below relates a stationary limit of projections to an event in finite point sets. The relevant Lean namespace is `Directions.BandGap.Lift.Rank.Wild.Drawing`.

## The finite event

Work in coordinates with distinct abscissas. List the distinct slopes of a finite set $P$ in increasing order. Write $s(x,y)$ for the slope through distinct points $x,y$ and $t(x,y)$ for its index. Distance between indices counts steps in this ordering.

For an index $t$ and a nonnegative integer $H$, form the [window of slopes](../Flows/PredictList.lean) $W$ using indices from $\max(0,t-H)$ through $t+H$. The [indexing function](../../Directions/Conic/WireLevel.lean) returns zero for an index beyond the last slope. This set $W$ has at most $M=2H+1$ members. The [candidate list](../Flows/HiddenList.lean) $L(P,H,t)$ has size at most

$$
M^3+2M^6.
$$

Two elementary configurations account for the two terms. For each ordered triple $r,a,b\in W$ include the parallelogram candidate

$$
\frac{r(a+b)-2ab}{2r-a-b}.
$$

The formula uses the convention that division by zero gives zero. The geometric hypotheses ensure a nonzero denominator when applying the recovery lemma.

The second configuration consists of two points joined to three collinear points. For each pair of ordered triples $(r,s,t')$ and $(a,b,c)$ in $W^3$, keep the slopes $d$ of $P$ satisfying

$$
(t'-s)(r-a)(d-b)(d-c)
+(r-t')(s-b)(d-c)(d-a)
+(s-r)(t'-c)(d-a)(d-b)=0
$$

provided the left side is nonzero at $d=a$. There are at most two such slopes per choice. The [algebraic identities](../Flows/HiddenQuadratic.lean) and [geometric hypotheses](../Flows/HiddenDrawing.lean) give membership of the missing slope in the list in each configuration. The list is allowed to contain additional values.

Call an ordered pair $(x,y)$ a [hinge](../Flows/PredictHinge.lean) for $H,R$ if there exists $u\in P$ distinct from $x,y$ such that, with $t=t(x,y)$,

$$
|t(u,y)-t|\le H,\qquad |t(x,u)-t|>R,\qquad
s(x,u)\in L(P,H,t).
$$

Write $E(P,H,R)$ for the set of these pairs. A pair counts once regardless of the number of witnesses $u$.

## The limit hypothesis and the transfer

Let $P_n$ be finite point sets with $N_n=|P_n|$ tending to infinity. We use three assumptions.

1. [`Boards` and `Weak`](../Flows/WildWeak.lean) specify the bounded configurations, the projection counts and a subsequential weak limit of the probability measures obtained by sampling the projection process.
2. [`SlowLines`](../Flows/WildSubpower.lean) gives a fixed bound $DN_n$ on the number of directions and a line bound $b_n$ such that $(b_n+1)^k<N_n$ eventually for each fixed positive integer $k$.
3. [`ThinTraces`](../Windows/BudgetTypical.lean) says that for every fixed positive integer $r$, eventually $r|X|\le N_n$ for every [full conic trace](../../Directions/NearMinimum/JointChoice.lean) $X$ of $P_n$ that has no three collinear points. A full trace contains all the points of $P_n$ on the chosen conic.

Suppose the limit gives positive probability to states with exactly two distinct velocities. The Lean condition excludes both [one velocity](../Flows/PredictNecessity.lean) and [three pairwise distinct velocities](../Flows/WildPattern.lean). Then [`Weak.two_to_hinges`](../Flows/PredictTwo.lean) gives [`ManyHinges`](../Flows/PredictNecessity.lean). There exist fixed integers $H\ge0$ and $r>0$ such that for every integer $R\ge0$, infinitely many $n$ satisfy

$$
N_n^2 < r\,|E(P_n,H,R)|.
$$

The choice of $n$ and the witnesses may depend on $R$. The proof combines [two-velocity windows](../Flows/DuoLayouts.lean), [control of conic traces](../Windows/BudgetBridge.lean) and the [transfer from the limit to finite configurations](../Flows/PredictHinge.lean).

## From the earlier reduction to the power bound

A proof that the density above cannot occur would exclude the two-velocity case by [`Weak.one_or_three`](../Flows/PredictTwo.lean). For states with at least three distinct velocities, [`Weak.readback`](../Flows/WildReduction.lean) recovers finite samples under the hypotheses stated there. These reductions supply part of the input to [the proof of the power theorem](../../research/Power.md).

For injective velocities, [`Flow.Stationary.physical`](../Flows/InjectPhysical.lean) gives a law for crossing times under stationarity, integrable displacement, single crossings and the stated ray conditions. The [affine rigidity theorem](../Flows/RichLaw.lean) also assumes unit growth, two crossing equations, bounded marks and stationarity conditions for the marks and clock. The [injective case](../../Power31/Injective/WildInjective.lean) and the [two-speed and repeated-speed cases](../../Power31/Limit/PowerAngular.lean) now give the [unrestricted power bound](../../Power31/PowerMain.lean). The [earlier argument](../README.md) above records the quantifiers of the finite event.
