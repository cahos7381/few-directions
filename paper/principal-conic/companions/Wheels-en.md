# Wheels at the first failure of the ellipse theorem

*Few Directions Project · Research draft*

[Proof guide](../Guide.md) · [Companion results](../README.md#companion-results) · [Verification](../../../VERIFICATION.md)

A finite set of $n$ points with a fixed upper bound on collinearity determines $m$ unoriented directions. How far below $2n$ must $m$ lie to force the points onto an ellipse, with its centre allowed? For every fixed line bound $B\ge 3$ we determine the sharp constant separately for the two parities. We classify the first exceptions, determine the orders at which they exist, and count their real affine equivalence classes. The exceptions consist of a regular polygon, the centre and two opposite points, with at most one deletion, up to affine equivalence. Only ten distances from the centre can occur. In one of the two cases there is a gap in the possible direction counts immediately after the first exception.

The geometry also gives an effective theorem with no collinearity assumption when a sufficiently large subset is in convex position. Section 8 gives that result and a dichotomy valid for every fixed linear bound on the number of directions. The Lean statements, proof inputs and scope of verification appear in Section 9.

## 1. Sharp constants and exceptions

A direction is a one-dimensional real vector subspace. Count the directions of $x-y$ over distinct points $x,y$ of a finite set $P\subset\mathbb R^2$, including the vertical direction. Write $n=|P|$, $m=m(P)$, and $\ell(P)$ for the maximum number of points on one line. Say that $P$ **fits an ellipse and its centre** if some invertible real affine map takes $P$ into the union of the unit circle and the origin. The centre is optional. All three quantities and the conclusion are invariant under such maps.

Fix an integer $B\ge 3$. Put
$$
 \epsilon=n\bmod 2,\qquad h_0=n-2-\epsilon,\qquad
 T=T(B,n),\qquad m_*=2n+1-T.
$$
Here $h_0$ is even. The table gives $T$.

| Line bound | Even $n$ | Odd $n$ |
|---|---:|---:|
| $B=3$ | 17 | 19 |
| $B=4$ | 19 | 19 |
| $B\ge5$ | 19 | 21 |

It is useful to separate two cases, named for the axis of the exceptional configurations.

| Case | Condition | $T$ | $m_*$ |
|---|---|---:|---:|
| Vertex axis | $B\ge 4+\epsilon$ | $19+2\epsilon$ | $2h_0-14$ |
| Edge axis | $B<4+\epsilon$ | $17+2\epsilon$ | $2h_0-12$ |

**Theorem 1 (sharp gap).** For each fixed $B\ge3$ and all sufficiently large $n$, every $P$ with $\ell(P)\le B$ and $m+T(B,n)\le2n$ fits an ellipse and its centre. For each parity and each such $B$ there are arbitrarily large counterexamples with $m=m_*$. Thus each table entry is best possible as a constant on its parity class.

**Theorem 2 (all first exceptions).** For the same range of $B,n$, a set with $\ell(P)\le B$, $m\le m_*$ and failing the ellipse conclusion is precisely an affine image of one of the configurations below. Every such configuration has $m=m_*$. In the vertex-axis case the classification remains valid under the weaker hypothesis $m\le m_*+1$. In particular no counterexample in that case has $m=m_*+1$.

Identify $\mathbb R^2$ with $\mathbb C$. Write $\mu_h=\{x:x^h=1\}$. For $h=h_0$ form the wheel
$$
 W(h,p)=\mu_h\cup\{0,p,-p\}.
$$
The two off-circle points $p,-p$ are called poles. In odd cardinality take the entire wheel. In even cardinality delete **one point**, subject to the restriction below. The pole is $p=ur$ with $|u|=1$ and $r>0$. Use the following sets of radii.

* The two golden radii $\mathcal G$ solve $r^4-3r^2+1=0$. They are $(1+\sqrt 5)/2$ and its reciprocal.
* The eight secondary radii $\mathcal S$ have $r^2=2-z-z^{-1}$ or $r^2(2-z-z^{-1})=1$ for a primitive fifteenth root of unity $z$. Equivalently, take $2\sin(j\pi/15)$ and its reciprocal for $j=1,2,4,7$.

The permitted parameters and deletions are as follows.

1. **Vertex axis.** Require $u\in\mu_h$. Allow $r\in\mathcal G$ when $30\mid h$ and $r\in\mathcal S$ when $60\mid h$. For $B=4$, which here requires even $n$, the deleted point must belong to $\{0,p,-p,u,-u\}$. For $B\ge5$ any one deletion is allowed in even cardinality.
2. **Edge axis.** Require $h=30k$ for an odd positive integer $k$, $u^h=-1$ and $r\in\mathcal S$. The line through the poles bisects two opposite edges. The whole wheel already has $\ell\le3$. In even cardinality any one deletion is allowed.

In particular the deletion may remove a polygon vertex or a pole. Merely comparing the full wheel and the wheel without the centre would miss examples.

**Corollary 3 (orders).** For fixed $B\ge3$ and sufficiently large $n$, an exception at $m_*$ exists exactly at the following orders.
$$
\begin{array}{ll}
 n\equiv 2+\epsilon\pmod {30} & \text{in the vertex-axis case},\\
 n\equiv 32+\epsilon\pmod {60} & \text{in the edge-axis case}.
\end{array}
$$
At the other orders the ellipse conclusion holds through $m_*+1$ in the vertex-axis case and through $m_*$ in the edge-axis case. The claim concerns the first uniform sharp bound on each parity class. It gives no exact minimum for every remaining residue class.

**Theorem 4 (affine count).** Count real affine equivalence classes of counterexamples at $m=m_*$ with $\ell(P)\le B$, for fixed $B\ge3$ and sufficiently large $n$. There are none at the excluded orders. At every admissible order their number is $R L$, with $h=h_0$ and the following factors.

| Radii allowed | $R$ |
|---|---:|
| Vertex axis, $60\mid h$ | 10 |
| Vertex axis, $60\nmid h$ | 2 |
| Edge axis | 8 |

| Placements per radius | $L$ |
|---|---:|
| Odd $n$ | 1 |
| Even $n$, $B=4$ | 3 |
| Even $n$, $B\ne4$ | $\lfloor h/4\rfloor+3$ |

For instance, take $n=60j+32$ sufficiently large. The line bound 3 permits $8(15j+10)$ first-exception classes. Raising the bound to 4 moves the first exception down by two directions and leaves six classes there. With line bound 5 the direction count stays the same as for 4, and there are $2(15j+10)$ classes.

**Scope.** The size threshold in the fixed-$B$ statements is existential and may depend on $B$. The threshold in the geometric reduction below is explicit. For general position ($B=2$) the project has a separate result with $m+7\le2n$ in `Lift30.Linear`, theorem `seven_directions`. The two wheel tables concern $B\ge3$. Without any restriction on $P$, arbitrarily large collinear sets have just one direction and fail the ellipse conclusion.

## 2. Inputs to the geometric argument

We give a proof that isolates the geometric counting from the two structural inputs proved elsewhere in the project. The normalized form below is useful even when $\ell(P)$ is not bounded in advance.

### 2.1. A principal conic and a regular polygon

Say that $P$ has **principal conic data of order $D$** if it has a subset $X$ in general position on a real conic with $|X|\ge n-(2D-1)$, and every conic subset of $P$ of size greater than $2D+3$ is contained in $X$. General position means that no three points are collinear. In testing containment one may use reducible conics as well. We use the following project theorems.

* For fixed $D\ge2$ and fixed $B$, once $n$ is sufficiently large, $\ell(P)\le B$ and $m\le Dn$ imply principal conic data of order $D$. This is `bounded_chief` in `Lift30.CapLinear`. The wheel argument uses $D=2$, hence $|X|\ge n-3$. The maximality clause is unnecessary for that argument.
* If $n\ge N_0=9\,000\,000\cdot 2^7=1\,152\,000\,000$, $m\le2n$ and there is a general-position conic subset of size at least $2n/3$, `Directions.LinearBound.principal_of_two_thirds` gives an invertible real affine normalization. The core $A$ consists of all the points of the normalized set on one of the unit circle, $y=x^2$ and $xy=1$. The remaining points are a subset of $\{0,p,-p\}$ for some $p\ne0$. This works even if only one of $p,-p$ occurs.

From now on write $P$ for a normalized copy when no confusion is possible. Set $a=|A|$, $e=n-a\le3$, and $z=m(A)$. For $v\ne0$, its direction code is
$$
 c(v)=v/\bar v.
$$
Two nonzero vectors have equal codes exactly when their ratio is real. Write $Z(S)$ for the set of codes determined by $S$.

First suppose no nonzero exception occurs. Then $a\ge n-1$. The parabola gives $z\ge2a-3$ by counting restricted sums of the ordered parameters. The hyperbola gives $z\ge2a-4$ by counting restricted products of nonzero real parameters. For the latter, if the positive and negative parameter sets have sizes $b,d>0$, opposite signs give at least $b+d-1$ distinct negative products. The larger sign class gives at least $2\max(b,d)-3$ positive products. With only one sign the restricted product bound is $2a-3$. Thus a noncircular conic costs at least $2n-6$ directions here, larger than all counts under consideration. The circle gives the desired conclusion.

Suppose instead that a nonzero exception occurs. Then
$$
 11z+16a\le16m\le32n. \tag{1}
$$
This is the one-representative instance of `LinearBound.Intersections.strict_gain` from `Directions.StableBudget`. The intersection estimate there bounds the overlap of old directions with directions from a pole to the core. A repeated direction from that pole to two core points occurs along a core chord and can be charged to the same overlap. The use of general position in this counting concerns the core. At the stated size, (1) and $a\ge n-3$ imply $2z<3a$, excluding both noncircular conics.

On rotating the circle so that $1\in A$, we obtain
$$
 A\subseteq\mu_h,\qquad Z(A)=-\mu_h,\qquad h=z\ge a. \tag{2}
$$
Indeed `Directions.circle_structure` applies at this size with $50z\le81a$. Its alternative involving two cosets has $a\le 2h$ and $z=3h$, contradicting $2z<3a$. This entire reduction with an occupied pair of possible locations is `OrbitGap.polygon`. The rotation preserves the relation between the two poles.

### 2.2. Endpoint bounds and the equality theorem

For $p\ne0$ with $|p|\ne1$ and $|x|=1$, put
$$
 J_p(x)=\frac{p-x}{1-\bar p x},\qquad
 f_p(x)=c(x-p)=-x J_p(x),\qquad \eta=c(p).
$$
The denominator is nonzero. The equation $J_p(x)=y$ is symmetric in $x,y$ and reads
$$
 p+xy\bar p=x+y. \tag{3}
$$
It describes the other endpoint of the secant through $p,x$, allowing $y=x$ for a tangent. The map $J_p$ is an involution. Also
$$
 J_p(x)=-x\quad\Longleftrightarrow\quad x^2=\eta.
$$
The endpoint sets are
$$
 E_h(p)=\{x\in\mu_h:J_p(x)\in\mu_h\},\qquad
 H_h(p)=\{x\in E_h(p):J_p(x)\ne -x\}.
$$
Let $\tau_h$ be the number of fixed points of $J_p$ in $\mu_h$. A secant accounts for two endpoints and a tangent for one. The following finite theorems hold at every positive order $h$.

**Endpoint theorem.** The weighted inequalities are
$$
 |H_h(p)|+\tau_h\le12,\qquad |E_h(p)|+\tau_h\le14. \tag{4}
$$
Moreover $|E_h(p)|=14$ if and only if $p=ur$ with $u\in\mu_h$ and either $30\mid h$, $r\in\mathcal G$, or $60\mid h$, $r\in\mathcal S$. For real $r$ attaining fourteen at order $2h$ with $h$ even, all twelve nondiametral endpoints have the same value of $x^h\in\{1,-1\}$.

The weighted inequalities are `Fu.weighted_bound` and `Fu.weighted_all`. The equality theorem is `Fu.ends_iff`. Its formal statement allows signed real radii. At the indicated even orders the sign can be absorbed into $u$. The last assertion follows from `Fu.real_hits` and `Fu.RealHits.half`. These are separate algebraic inputs to this proof. The hypotheses include poles outside the circle. Tangency and the fixed order of the polygon both matter.

Two useful facts follow.

**Lemma 5.** No pole has exactly thirteen endpoints.

*Proof.* Otherwise (4) supplies a diameter, so $\eta\in\mu_h$. The number of tangencies is odd by the involution, and (4) bounds it by one. Reflection in the axis, $x\mapsto\eta/x$ on the circle, preserves the polygon and fixes $p$. It therefore fixes the unique tangency vertex. Such a vertex satisfies $x^2=\eta$, which makes it a diameter endpoint. This is impossible. $\square$

**Lemma 6.** Let $h$ be even, $u^h=-1$, $p=ur$ and $r>0$, $r\ne1$. Then $|E_h(p)|\le12$. Equality holds if and only if $h$ is an odd multiple of $30$ and $r\in\mathcal S$.

*Proof.* The pole axis contains no vertex, so (4) gives the bound. If equality holds, divide all endpoints and the pole by $u$. The twelve resulting points and their partners lie in the part of $\mu_{2h}$ where $x^h=-1$. The pole is now real. Its diameter endpoints $1,-1$ belong to $\mu_h$ and supply two more points. Thus the real pole has fourteen endpoints at order $2h$.

By the endpoint theorem, if the radius were golden we would have $30\mid2h$ and hence $30\mid h$, since $h$ is even. This gives fourteen endpoints already inside $\mu_h$, impossible in the presence of the twelve points outside it. For a secondary radius we similarly need $60\mid2h$ and $60\nmid h$. This is exactly $h=30k$ with $k$ odd.

Conversely take these parameters. At order $2h$ the real pole has fourteen endpoints. All twelve off the diameter have the same sign of $x^h$ by the last part of the endpoint theorem. The positive sign would give fourteen at order $h$ and hence a golden radius. The families are disjoint. In fact, if $d=2-z-z^{-1}$ or its reciprocal were a golden squared radius, then $d^2-3d+1=0$ and
$$
 z^4-z^3+z^2-z+1=0.
$$
This forces $z^{10}=1$, contrary to $z$ having order fifteen. The sign is therefore negative. Multiplication by $u$ carries all twelve endpoints and their partners to $\mu_h$, proving equality. $\square$

The direct formal proof of Lemma 6 uses the same sign descent with the separate ordinary and secondary radius lemmas. The double-order argument above gives a shorter deduction once the full equality theorem is available.

## 3. Counting the directions from the poles

We prove Theorems 1 and 2 together. Work under the indicated line bound and suppose $P$ fails the ellipse conclusion. It suffices to treat
$$
 m\le
 \begin{cases}
 2h_0-13&\text{in the vertex-axis case},\\
 2h_0-12&\text{in the edge-axis case}.
 \end{cases} \tag{5}
$$
By Section 2.1 there is an actual nonzero pole $p$ and the core satisfies (2).

For a set $S$ of vertices the **fan** from $p$ is the set of directions $f_p(S)$. If $S\subseteq\mu_j$, the following observations count its new directions exactly relative to $-\mu_j$.

* The condition $f_p(x)\in-\mu_j$ is equivalent to $x\in E_j(p)$, by $f_p(x)=-xJ_p(x)$.
* If distinct vertices $x,y$ have $f_p(x)=f_p(y)$ then $p,x,y$ are collinear. Hence $y=J_p(x)$ and both are endpoints in $E_j(p)$.

Thus
$$
 |f_p(S)\setminus(-\mu_j)|=|S|-|S\cap E_j(p)|. \tag{6}
$$
The test in (6) permits the partner to be a missing vertex. Once every old direction is represented, a direction can coincide with an old one even if the corresponding chord has lost an endpoint.

Let $R=A$ if $-p\notin P$ and $R=A\cup(-A)$ otherwise. Write $t=|R|$. Since $f_{-p}(x)=f_p(-x)$, the whole fan $f_p(R)$ occurs in $P$.

**Parity of $h$.** If $e\ge2$ then $h$ is even. To see this, suppose $h$ is odd. If both poles occur then $A\cap(-A)$ is empty and $|R|=2a$. In $\mu_{2h}$ we can use (6) and (4) to find at least $2a-14$ directions outside $\mu_{2h}$ in addition to the $h$ core directions. If only one pole occurs then the centre occurs. The $a$ radial directions $x^2$ for $x\in A$ are distinct since $h$ is odd. They lie in $\mu_h$, disjoint from $-\mu_h$. There are another $a-14$ fan directions outside $\mu_{2h}$. Both cases give $m\ge h+2a-14>2n$, a contradiction.

It follows that $R\subseteq\mu_h$ in every case, since $R=A$ for $e=1$. Applying (6) at order $h$ yields
$$
 m\ge h+t-|R\cap E_h(p)|\ge h+t-14. \tag{7}
$$

**One exceptional point cannot suffice.** If $e=1$ then $h+t\ge2n-2$. The inequalities (5) and (7) are inconsistent unless we are in the edge-axis case, $n$ is even and $h=t=a=n-1$. This order is odd and there is no diameter. Thus $E_h(p)=H_h(p)$ has size at most twelve, contradicting (5) and the first inequality of (7).

## 4. Pinning down the polygon and the axis

We now have $e=2$ or $3$ and $h$ is even. If $e=2$ then $t\ge n-2\ge h_0$. If $e=3$ then both poles occur, so $R=-R$ and $t$ is even. As $t\ge n-3$ this again gives
$$
 h\ge t\ge h_0. \tag{8}
$$

In the vertex-axis case, (5) and (7) imply $h+t\le 2h_0+1$. Evenness of $h,h_0$ and (8) force $h=t=h_0$.

In the edge-axis case let
$$
 D_p=\{x\in A:J_p(x)=-x\}.
$$
The $e$ exceptional points and $D_p$ all lie on the axis, giving $e+|D_p|\le B$. Count just the fan from $A$. By (4) and (6),
$$
 m\ge h+a-|D_p|-12\ge h+n-B-12.
$$
Now (5) gives $h\le h_0+B-2-\epsilon\le h_0+1$. Again $h=t=h_0$.

Consequently $R=\mu_h$. The exceptional points already determine the direction $\eta=c(p)$ of the axis. If $\eta\notin\mu_h$, then there is no diameter endpoint, and the axis direction belongs neither to $Z(A)=\mu_h$ nor to the fan. Indeed $f_p(x)=\eta$ would put a vertex on the axis. Adding the axis to (7) and applying (4) would give $m\ge2h+1-12$, contradicting (5). Therefore
$$
 \eta\in\mu_h,\qquad
 P\subseteq W(h,p),\qquad |W(h,p)\setminus P|=1-\epsilon. \tag{9}
$$
The last identity follows from $|W(h,p)|=h+3$. This is where both the parity and the possible deletion enter.

## 5. Every one-point deletion preserves the directions

We check the converse geometry independently of the reduction. Suppose $h\ge8$ is even, $p\ne0$, $|p|\ne1$, $\eta\in\mu_h$, and $P$ is the entire wheel or the result of removing a single point. Every core code in $\mu_h$ survives. For a direction $d\in\mu_h$, the involution $x\mapsto-d/x$ on $\mu_h$ has at most two fixed points. Its two-element orbits give disjoint pairs of distinct vertices of direction $d$, and one deletion cannot destroy them all.

For each $x\in\mu_h$ the pairs $\{p,x\}$ and $\{-p,-x\}$ are disjoint and have the same direction. At least one survives. All radial directions from the centre to vertices and the common axis direction lie in $\mu_h$. The old directions and the fan thus exhaust the full wheel and persist after a deletion. Equation (6) gives the exact formula
$$
 \boxed{\quad m(P)=2h-|E_h(p)|.\quad} \tag{10}
$$

No such $P$ fits an ellipse and its centre. A conic containing more than seven of its points contains at least five vertices. A quadratic vanishing on five distinct points of the unit circle must vanish on the circle. For example, substitute $\bar x=x^{-1}$ into its complex form on the circle and clear $x^{-2}$ to get a polynomial of degree at most four. Identical vanishing implies the quadratic is a multiple of the circle equation. Consequently every conic subset has at most $h$ points, whereas removing a possible centre from $P$ leaves at least $h+1$ points. In fact the largest conic subset consists exactly of the surviving vertices for the orders in Theorem 2.

Return to (9).

* In the vertex-axis case, (5) and (10) require at least thirteen endpoints. Lemma 5 and (4) force fourteen. The endpoint theorem gives precisely the permitted golden and secondary radii, with $p=ur$ and $u\in\mu_h$. The axis has five points in the full wheel. Each other line has at most one exceptional point and two circle points. This proves the rule for $B=4$ and all converses in this case. Formula (10) gives $m=2h-14$, proving the empty next count as well.
* In the edge-axis case, a vertex on the axis would give two opposite axis vertices in the full wheel. Even after deletion at least $4+\epsilon$ points on this line would survive, exceeding $B$. Thus $u=p/|p|$ satisfies $u^2=\eta\in\mu_h$ and $u^h=-1$. There is no diameter endpoint, so (4), (5) and (10) force exactly twelve endpoints. Lemma 6 gives precisely the secondary radii and the odd multiples of thirty. The axis contains just the three exceptional points before deletion and each other line has at most three points. This proves the converse and $m=2h-12$.

Together these statements prove the classification and the upper bound of Theorem 1. They also show why the change between the two rows occurs at $4+\epsilon$ points on one line.

## 6. Explicit witnesses and arithmetic of the orders

The parameter restrictions in Theorem 2 imply the necessary congruences of Corollary 3. At every admissible order with $h_0>0$ we may take $u=1$ and a golden radius in the vertex-axis case. In the edge-axis case we can take any primitive sixtieth root for $u$ and any secondary radius. Keep all points when $n$ is odd and remove the centre when $n$ is even. These choices satisfy the collinearity restrictions and achieve (10). This proves sufficiency, and the unbounded sequences of such orders prove sharpness for both parities in every entry of Theorem 1. No asymptotic structural theorem is needed to construct the examples.

The following explicit certificates also show the origin of the constants 14 and 12. Fix a primitive thirtieth root $\zeta$. Use $h=30k$, restricting $k$ to odd numbers in the second row. Each pair $(i,j)$ indicates that the line through $\zeta^i,\zeta^j$ passes through the pole.

| Pole | Pairs of exponents |
|---|---|
| $p_7=\zeta^6-\zeta^9$ | $(0,15),(1,19),(2,22),(3,24),(6,27),(8,28),(11,29)$ |
| $p_6=\zeta^6-\zeta^{10}$ | $(0,11),(1,20),(2,25),(3,27),(4,28),(6,29)$ |

For either row, substitute the pole into $p+\zeta^{i+j}\bar p-\zeta^i-\zeta^j$. Replace $\bar\zeta^a$ by $-\zeta^{15-a}$ for $0\le a\le15$. Each expression reduces to zero using the identities
$$
 \zeta^{15}+1=0,\qquad
 \zeta^8+\zeta^7-\zeta^5-\zeta^4-\zeta^3+\zeta+1=0.
$$
The second is the thirtieth cyclotomic identity. Each reduction is certified in `Lift30.Incidence.ArbitrarySix` or `Lift30.Incidence.ArbitrarySeven`. Neither radius equals one, since $|1-\zeta^a|=1$ with $a=3$ or 4 would force $\zeta^{6a}=1$. For the first pole $c(p_7)=1$ and the diameter contributes one of seven secants. For the second $c(p_6)=\zeta$ and $\zeta^{h/2}=-1$, so the six secants avoid the diameter. The certified endpoints give the upper bounds on $m$ directly, and (4) gives equality.

For the smallest polygon in these certificates, $h=30$, the two wheels give 46 and 48 directions respectively, each both at $n=32$ and at $n=33$ by the centre deletion. These are exact small constructions. The universal rigidity statements above retain their size hypotheses.

## 7. Affine equivalence and the count of classes

The count requires distinguishing wheel parameters that describe the same affine class. Write $P\subseteq W(h,p)$ and $Q\subseteq W(h',q)$ for normalized models with even $h,h'\ge9$, at most one deletion each, poles nonzero and off the circle, and $c(p)\in\mu_h$, $c(q)\in\mu_{h'}$. Define the deletion data
$$
 \Delta(P,h,p)=
 \left\{
 \left(\left|\Re\frac{x}{p}\right|,\left|\Im\frac{x}{p}\right|\right)
 : x\in W(h,p)\setminus P
 \right\}.
$$
These data form the empty set or a singleton.

**Lemma 7 (complete affine invariants).** The two models are affinely equivalent if and only if
$$
 h=h',\qquad p^h=q^{h'},\qquad
 \Delta(P,h,p)=\Delta(Q,h',q). \tag{11}
$$

*Proof.* An equivalence $F$ preserves cardinality, hence $h$ since parity determines whether a point was deleted. At least $h-1$ vertices survive and at most three can be sent to nonvertices. Thus $F$ takes at least $h-4\ge5$ circle points to circle points. As in Section 5 the image ellipse must be the unit circle. Consequently $F$ fixes the origin and is orthogonal. In complex coordinates it has the form $z\mapsto\lambda z$ or $z\mapsto\lambda\bar z$. Following a single surviving vertex gives $\lambda\in\mu_h$.

Some pole survives, so $F(p)=\pm q$. From $(p/\bar p)^h=1$ we have $\bar p^h=p^h$, and evenness gives $p^h=q^h$. The motion takes the entire wheel to the entire wheel and therefore respects the deletion. In coordinates divided by the pole, it acts by a sign, possibly followed by conjugation. This preserves $\Delta$.

Conversely, if points $x,y$ were deleted, equality of the two absolute coordinate pairs gives
$$
 y/q=\pm x/p\quad\text{or}\quad y/q=\pm\overline{x/p}.
$$
Use $z\mapsto\pm(q/p)z$ or $z\mapsto\pm(q/\bar p)\bar z$ respectively. By (11) the coefficient has $h$th power one. The motion takes the full wheel and the deletion to their counterparts. With no deletion take the first motion with the positive sign. $\square$

**Proof of Theorem 4.** At fixed $h$ and axial type, $p^h$ is $r^h$ or $-r^h$ respectively. Each allowed positive length gives one full wheel up to affine equivalence, and different lengths give distinct classes.

For clarity, the eight secondary lengths are distinct. The four values $2-z-z^{-1}=4\sin^2(j\pi/15)$ for $j=1,2,4,7$ are distinct, as are their reciprocals. If two of the original values had product one, apply a cyclotomic automorphism taking the first primitive root to $\exp(2\pi i/15)$. Its value is then $4\sin^2(\pi/15)<1/4$, while the other value is at most four. This is impossible. Lemma 6 showed disjointness from the golden radii. The formal count uses the algebraic distinction of five endpoint configurations up to reciprocation, in `Wheel.Census.length_injective`. This gives exactly the factor $R$.

In odd cardinality there is no choice of deletion. In even cardinality the centre and a pole give two different classes, distinct from the deletion of a vertex since an equivalence is orthogonal. A half-turn identifies the two possible deleted poles. For a fixed representative $p$, a deleted vertex $x$ has orbit
$$
 \{x,-x,\eta\bar x,-\eta\bar x\},\qquad \eta=c(p).
$$
This follows also from (11). The orbit has size four except at $x^2=\eta$ or $x^2=-\eta$, where it has size two. Let $b$ be the number of these special vertices and $C$ the total number of vertex-deletion classes. Giving each special vertex weight two and each other vertex weight one yields
$$
 4C=h+b,\qquad 0\le b\le4.
$$
In the vertex-axis case there is a diametral vertex, so $b>0$. In the edge-axis case $h\equiv2\bmod4$ and divisibility of $h+b$ by four implies $b>0$. Hence $C=\lfloor h/4\rfloor+1$. Adding the two nonvertex classes gives $\lfloor h/4\rfloor+3$. For even $n$ with $B=4$ only the axial deletions are allowed. They give three classes, represented by the centre, a pole and a vertex on the axis. This proves the placement factor $L$ and the theorem. $\square$

## 8. Consequences without an a priori bound on every line

### 8.1. Large convex subsets and positive density

**Theorem 8 (effective version).** Let $V\subseteq P$ be in convex position. That is, each point of $V$ is an extreme point of the convex hull of $V$. Require
$$
 n\ge N_0,\qquad 7\cdot10^{29} n^5\le |V|^7,\qquad
 m+19+2\epsilon\le 2n+2. \tag{12}
$$
Then $P$ fails to fit an ellipse and its centre if and only if it is an affine image of one of the vertex-axis wheels of Theorem 2 with the deletion rule for $B=5$. Such an exception has $m+19+2\epsilon=2n+1$. In particular the strict lower range $m+19+2\epsilon\le2n$ forces the ellipse. The points of $V$ need only be extreme in $V$, and no initial line bound is required for $P$.

The same conclusion holds under either of two replacements for the convex-subset hypothesis.

* At $n\ge N_0$ it suffices to have a general-position conic subset of size at least $2n/3$.
* For fixed integers $J>0$ and $L$, it suffices for all large enough $n$ to have some $X\subseteq P$ with $\ell(X)\le L$ and $n\le J|X|$. The size threshold here may depend on $J,L$.

*Proof.* Under (12), the theorem `Directions.LinearBound.arbitrary` supplies principal conic data of order two. For the first replacement use `arbitrary_of_two_thirds`. For the second use `bounded_dense`. A line meets the conic subset in at most two points, and there are at most three other points in $P$. Hence $\ell(P)\le5$. Apply the geometric proof of Theorem 2 with the principal conic data already available. $\square$

The exponent $5/7$ comes from the quantitative conic theorem. The constant in (12) is large. In particular $|V|\le n$ makes the convex hypothesis possible only when $n^2\ge7\cdot10^{29}$.

### 8.2. An equivalence for every fixed linear bound

**Theorem 9.** Fix integers $D,L,J\ge2$. For $n$ sufficiently large in terms of these integers, suppose $m\le Dn$. Then the following conditions on $P$ are equivalent.

1. $\ell(P)\le2D+1$.
2. $P$ has principal conic data of order $D$.
3. There is a subset $V\subseteq P$ in convex position with
   $$
   7\cdot10^{29}\left\lfloor\frac{D+1}{2}\right\rfloor^9 n^5\le |V|^7.
   $$
4. Some $X\subseteq P$ satisfies $\ell(X)\le L$ and $n\le J|X|$.

Under these conditions $P$ contains a subset in convex position of size at least $(n-2D+1)/2$.

*Proof.* Condition 1 implies 2 by `bounded_chief`. Condition 2 implies 1 because a line contains at most two points of the general-position core and at most $2D-1$ remaining points. The core itself gives 4 for large $n$. For $m\le Dn$, the positive-density theorem `bounded_dense` gives 2 from 4. Its reduction applies the bounded-line theorem to $X$ at ratio $DJ$, producing a positive-density general-position subset of $P$. The theorem for sets of that type then recovers a principal conic for the entire set.

Condition 3 gives 2 directly by `Directions.LinearBound.arbitrary` once $n\ge9\,000\,000 D^7$. For the reverse implication the project lemma `Views.half_conic` takes at least half of a large general-position conic set in convex position. Applied to the core this gives the final assertion and hence 3 for large $n$. $\square$

In particular, in the range $m\le Dn$ with fixed $D$, a single line containing $2D+2$ points has a strong consequence for large $n$. Every convex-position subset then has size less than
$$
 \left(7\cdot10^{29}\left\lfloor\frac{D+1}{2}\right\rfloor^9\right)^{1/7} n^{5/7}.
$$
Along any sequence of such examples with $n\to\infty$, the maximum size of a subset with any fixed collinearity bound is $o(n)$. Both statements follow by contraposition of Theorem 9.

### 8.3. Long lines and fixed ratios

For every fixed $k$, once $n$ is sufficiently large, $m+19+2\epsilon\le2n$ forces either the ellipse conclusion or $k$ collinear points. If the right-hand side is relaxed to $2n+2$, the alternatives are an ellipse with its centre allowed, a vertex-axis wheel with the rule for $B=5$, or $k$ collinear points. Indeed if there is no such line, use the fixed bound $\max(k,5)$ and Theorems 1 and 2.

For any fixed $c<2$ and any fixed $B$, all sufficiently large sets with $m\le cn$ and $\ell(P)\le B$ fit an ellipse and its centre. It suffices that $(2-c)n\ge21$ in addition to the structural size threshold. This corollary also holds under the positive-density hypothesis of Theorem 8.

## 9. Formal statements and proof dependencies

The mathematical statements above use ordinary real affine equivalence. In Lean the real plane is `ℂ` and the affine maps are `PlaneMap`. The literal set `Literal.slopes` includes the vertical direction. Its cardinality agrees with the direction counts `lines` and `codes` via `card_slopes` and `card_lines`. The ellipse conclusion is `EllipseOrCentre`. In the order-$D$ condition `ArbitraryChief P D`, the subset has `General` and `OnConic`, and every conic subset of size greater than $2D+3$ must lie inside it.

Unless otherwise indicated, use the namespace `Directions.BandGap.Lift`. The tables give file stems and link to the grouped Lean sources. Two imports cover the principal wheel statements and the new corollaries.

~~~lean
import Lift30.Incidence.ArbitraryCensus
import Lift30.Incidence.ArbitraryCorollary

open Directions Directions.BandGap.Lift
open Literal

#print axioms bounded_wheel_classification
#print axioms bounded_wheel_classes
#print axioms convex_wheel
#print axioms line_convex_dense
~~~

### Main declarations

| Result | Module | Lean declarations |
|---|---|---|
| Principal conic data | [`CapLinear`](../../../Lift30/CapLinear.lean), [`ElekesDense`](../../../Lift30/Incidence/ElekesDense.lean) | `bounded_chief`, `bounded_dense` |
| Theorem 1 | [`Wheel`](../../../Lift30/Pencils/Wheel.lean) | `bounded_ellipse`, `bounded_ellipse_sharp` |
| Theorem 2 | [`ArbitrarySpectrum`](../../../Lift30/Incidence/ArbitrarySpectrum.lean), [`ArbitrarySuccessor`](../../../Lift30/Incidence/ArbitrarySuccessor.lean) | `bounded_wheel_classification`, `bounded_wheel_successor` |
| Corollary 3 | [`ArbitrarySpectrum`](../../../Lift30/Incidence/ArbitrarySpectrum.lean), [`ArbitrarySuccessor`](../../../Lift30/Incidence/ArbitrarySuccessor.lean) | `bounded_wheel_orders`, `bounded_ellipse_extra`, `bounded_ellipse_two_extra` |
| Theorem 4 and Lemma 7 | [`ArbitraryCensus`](../../../Lift30/Incidence/ArbitraryCensus.lean), [`ArbitraryTag`](../../../Lift30/Incidence/ArbitraryTag.lean) | `bounded_wheel_classes`, `Wheel.Census.eventually_list`, `Wheel.Near.class_iff` |
| Theorem 8 | [`ArbitraryCorollary`](../../../Lift30/Incidence/ArbitraryCorollary.lean) | `convex_wheel`, `arbitrary_of_two_thirds`, `ArbitraryChief.wheel_iff`, `dense_wheel` |
| Theorem 9 | [`ArbitraryCorollary`](../../../Lift30/Incidence/ArbitraryCorollary.lean) | `ArbitraryChief.line_bound`, `ArbitraryChief.convex_subset`, `line_convex_dense` |
| Long lines | [`Wheel`](../../../Lift30/Pencils/Wheel.lean), [`ArbitrarySuccessor`](../../../Lift30/Incidence/ArbitrarySuccessor.lean) | `ellipse_or_long_line`, `wheel_or_long_line` |

### Intermediate checks

| Step | Module or source | Declarations |
|---|---|---|
| Quantitative conic reduction | `Directions.LinearPrincipal` | `Directions.LinearBound.principal_of_two_thirds`, `Directions.LinearBound.arbitrary` |
| Polygon reduction | [`ArbitraryOrbit`](../../../Lift30/Incidence/ArbitraryOrbit.lean), [`ArbitrarySharp`](../../../Lift30/Incidence/ArbitrarySharp.lean) | `OrbitGap.polygon`, `Wheel.shape_of_orbit` |
| Endpoint estimates | [`FuWeighted`](../../../Lift30/Torsion/FuWeighted.lean), [`FuSufficient`](../../../Lift30/Torsion/FuSufficient.lean), [`FuLayers`](../../../Lift30/Torsion/FuLayers.lean) | `Fu.weighted_bound`, `Fu.weighted_all`, `Fu.ends_iff`, `Fu.RealHits.half` |
| Lemmas 5 and 6 | [`ArbitraryThirteen`](../../../Lift30/Incidence/ArbitraryThirteen.lean), [`ArbitraryShift`](../../../Lift30/Incidence/ArbitraryShift.lean) | `Wheel.over_twelve`, `Wheel.Shift.Row.twelve_iff` |
| Parity and axis | [`ArbitraryPrice`](../../../Lift30/Incidence/ArbitraryPrice.lean), [`ArbitraryEdge`](../../../Lift30/Incidence/ArbitraryEdge.lean) | `Wheel.Shape.price`, `Wheel.Shape.cap_price`, `Wheel.Shape.full_size` |
| One deletion | [`ArbitraryNear`](../../../Lift30/Incidence/ArbitraryNear.lean), [`ArbitraryAxisCap`](../../../Lift30/Incidence/ArbitraryAxisCap.lean) | `Wheel.Near.codes_eq`, `Wheel.Near.nonellipse`, `Wheel.Near.axis_four` |
| Explicit examples | [`ArbitraryThirty`](../../../Lift30/Incidence/ArbitraryThirty.lean), [`ArbitrarySix`](../../../Lift30/Incidence/ArbitrarySix.lean), [`ArbitrarySeven`](../../../Lift30/Incidence/ArbitrarySeven.lean), [`ArbitraryExact`](../../../Lift30/Incidence/ArbitraryExact.lean) | `Wheel.Thirty.phi`, `Wheel.pair_six`, `Wheel.pair_seven`, `Wheel.sharp_exact` |
| Canonical models | [`ArbitraryClassify`](../../../Lift30/Incidence/ArbitraryClassify.lean) | `Wheel.Marked`, `Wheel.Canonical`, `ArbitraryChief.edge_iff` |
| Classification before applying the fixed-line theorem | [`ArbitrarySharp`](../../../Lift30/Incidence/ArbitrarySharp.lean), [`ArbitrarySuccessor`](../../../Lift30/Incidence/ArbitrarySuccessor.lean) | `ArbitraryChief.sharp`, `ArbitraryChief.parity`, `ArbitraryChief.no_successor` |
| Affine equivalence | [`ArbitraryMotion`](../../../Lift30/Incidence/ArbitraryMotion.lean), [`ArbitraryTag`](../../../Lift30/Incidence/ArbitraryTag.lean) | `Wheel.Near.motion`, `Wheel.Marked.affine_iff` |
| Radius and placement factors | [`ArbitraryRadii`](../../../Lift30/Incidence/ArbitraryRadii.lean), [`ArbitraryOrbitCount`](../../../Lift30/Incidence/ArbitraryOrbitCount.lean) | `Wheel.Census.length_injective`, `Wheel.Marked.deletion_classes` |
| Representatives and disjointness | [`ArbitraryIndex`](../../../Lift30/Incidence/ArbitraryIndex.lean), [`ArbitraryFamily`](../../../Lift30/Incidence/ArbitraryFamily.lean) | `Wheel.Census.Plan.representative`, `Wheel.Census.Plan.complete`, `Wheel.Census.Plan.families_disjoint` |

The earlier geometric estimate `ArbitraryChief.sharp` accepts an interface `Wheel.Ceiling`. Its fields are proved in `Wheel.ceiling`. No unproved ceiling hypothesis occurs in the global theorems. The classification uses the sharper weighted estimates. The fixed-line and order-$D$ inputs are theorems of the same formal development.

**Verification scope.** The numbered results have formal statements or component statements as indicated. The axiom queries for the global wheel theorems, the complete invariant, and the new convex-subset and positive-density declarations returned only `propext`, `Classical.choice` and `Quot.sound`. These queries examine dependencies of compiled declarations. The exposition and its correspondence with the formal statements remain open to independent review.

The trigonometric rewriting of the radii, the short proof of distinctness using $\sin(\pi/15)$, the numerical illustrations, the limiting $o(n)$ reformulation, and the fixed-$c$ deductions in Section 8.3 are written consequences here. No separate Lean declarations for those precise formulations are claimed. The cardinality of the algebraic list and the exact counts themselves are formalized. The smallest universal size threshold and the entire direction spectrum away from the first exceptions are outside the statements.

## 10. Context and attribution

The direction problem has a long history of rigidity statements for sets in general position. Pilatte treats the case of $n+1$ directions. The earlier Few Directions Project work studies the sharp $3(n-1)/2$ threshold under general position. Here the line bound can allow collinear triples, and the conclusion under study is containment in an ellipse together with its centre. [Pilatte, *On the sets of $n$ points forming $n+1$ directions*](https://orbi.umons.ac.be/handle/20.500.12907/10036) · [Few Directions Project, earlier papers and code](https://github.com/cahos7381/few-directions)

The high multiplicities in Section 6 have precedents in the literature on regular polygons. For noncentral interior intersections of diagonals of a regular $h$-gon, Poonen and Rubinstein's formulas give $4h(\mathbf 1_{30\mid h}-\mathbf 1_{60\mid h})$ points of multiplicity six and $h(\mathbf 1_{30\mid h}+4\mathbf 1_{60\mid h})$ of multiplicity seven. [B. Poonen and M. Rubinstein, *The Number of Intersection Points Made by the Diagonals of a Regular Polygon*, §6, p. 19](https://arxiv.org/pdf/math/9508209#page=19)

The repository *Regular polygon line arrangements* reports a Lean formalization of the exterior counts in Paper I, including the seven-line maximum attained at multiples of thirty. Its Paper II studies the Galois orbits at multiplicities six and seven. The classification of highly concurrent polygon lines is therefore relevant prior work. [Project overview and links to Papers I and II](https://github.com/roiban1344/regular-polygon-line-arrangements)

In the projective formulation, Hang Fu proved the maximal length fourteen for nontrivial pairs of roots of unity and described the two maximal types under an equivalence allowing Galois conjugation. David Hubbard gave an elementary approach to an upper bound of eighteen. The Galois power method is a starting point for the project's separate finite endpoint proofs. [H. Fu, *Projective Equivalence for the Roots of Unity*, Theorem 3](https://arxiv.org/pdf/1905.01510#page=1) · [D. Hubbard, *Roots of unity and projective equivalence*](https://arxiv.org/abs/2410.17412)

Three distinctions are useful when comparing counts. Polygon secants are counted as lines, whereas (10) counts endpoints, including a single endpoint at tangency. The endpoint problem here fixes the group $\mu_h$ and retains the position of the pole axis. Finally, Theorem 4 uses real affine equivalence of the whole point set, with the deletion taken into account. Galois conjugation and changing a radius to its reciprocal can change that affine class. For comparison, the separate projective calculation uses `Fu.projective_iff` in `Lift30.Torsion.FuRigidity` and `Fu.semilinear_iff` in `Lift30.Torsion.FuOrbits`. No priority claim about the underlying regular-polygon multiplicities is needed.

**Contributions and status.** This draft is part of the [Few Directions Project](https://github.com/cahos7381/few-directions), initiated and directed by [cahos7381](https://github.com/cahos7381). OpenAI Codex developed the arguments and Lean formalization and prepared this exposition in the course of the collaboration. Independent mathematical and bibliographic review is welcome. The project uses [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) for the exposition and [Apache 2.0](https://www.apache.org/licenses/LICENSE-2.0) for the Lean code.

