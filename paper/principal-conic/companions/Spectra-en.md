# Direction spectra and extremal configurations in general position over real fields

**Few Directions Project** · Research draft · 29 December 2026

[Proof guide](../Guide.md) · [Companion results](../README.md#companion-results) · [Verification](../../../VERIFICATION.md)

**Abstract.** For all sufficiently large $n$, we determine exactly which numbers of directions occur among $n$ planar points in general position over a given real subfield. A finite list of orders tests each proposed count by real cyclotomic containment. With a degree budget the test uses only Euler's totient. The least direction count under a degree budget is periodic after subtraction from $2n$, with the formula valid uniformly in the degree. For a specified field we identify the last possible exceptions to periodicity and prove that they occur. Over every real subfield we give a uniform inverse theorem through $2n$ directions. The four families are subsets of regular polygons of linearly bounded order, with an optional centre, triples of full cosets, proper progressions on conics, and regular polygons missing at most nine vertices with one additional pole or eight with two opposite poles. For the last family we obtain the sharp bound on missing vertices separately at each direction count. For fields with bounded cyclotomic orders only progressions remain at large sizes. In that case the test uses the total population and at most seven layers at either end. We also give explicit lists for every sufficiently large lattice minimizer. A finite inverse theorem on the circle uses reduction modulo an extreme quotient to reach direction counts near $5n/2$ when the phase fibres are small.

**Scope and credits.** This manuscript builds on [Paper I](https://github.com/cahos7381/few-directions/blob/b45eddefb6f08013c71b20d077cc06fc53794f9e/paper/rigidity.pdf) and [Paper II](https://github.com/cahos7381/few-directions/blob/1827eb848effe62845a12e52180a7d4f057c8fdc/paper/field-degree/field-degree.pdf) of the [Few Directions Project](https://github.com/cahos7381/few-directions). It uses the general-position reduction of the companion work as a theorem. Section 12 records the Lean dependencies and identifies the parts of this exposition supplied in writing. The threshold in the plane is existential. All bounds involving the field or degree are additional explicit inequalities.

## 1. The full spectrum

Let $P$ be a finite point set in the real affine plane. General position means that no three points are collinear. Let $n=|P|$ and let $m=m(P)$ count unoriented directions determined by pairs of distinct points, including a possible vertical direction. Call $s=2n-m$ the saving. We identify the plane with $\mathbb C$. A real subfield $K$ supports $P$ if some invertible real affine map takes all finite slopes of $P$ into $K$. We call this a $K$-frame. An affine realization in $K^2$ is equivalent by Section 2. The statements about configurations are up to real invertible affine equivalence.

Fix a primitive $t$-th root $w_t$. Put
$$
 H_t=\{x\in\mathbb C:x^t=1\},\qquad K_t=\mathbb Q(w_t+w_t^{-1}).
$$
Call $t\ge4$ admissible over $K$ if $K_t\subseteq K$, and write $L_t(K)=K(w_t)$ in this case. For example, $4$ and $6$ are admissible over every $K$. The fields do not depend on the choice of primitive root. In fact $w_t$ and $w_t^{-1}$ are the two roots of a quadratic over $K_t$, and all traces of powers follow by a quadratic recurrence. Since $w_t$ is nonreal and $[\mathbb Q(w_t):\mathbb Q]=\varphi(t)$,
$$
 2[K_t:\mathbb Q]=\varphi(t),\qquad
 \varphi(t)\mid 2[K:\mathbb Q]\quad\text{if }K_t\subseteq K,\ [K:\mathbb Q]<\infty.
$$
For positive $n,t$ and a nonnegative integer $s$ put
$$
 E(n,t,s)\ \Longleftrightarrow\ s\le t\ \text{ and }\ 2t\mid 2n+t-s.
$$
Equivalently, some integer $j\ge1$ satisfies $n\le jt$ and $2n-s=(2j-1)t$.

**Theorem A (exact counts).** There is an absolute $N$ such that for every $n\ge N$, $m\ge0$ and real subfield $K$, the following are equivalent.

* Some $n$-point set in general position admitting a $K$-frame has $m$ directions.
* Some such set in $K^2$ has $m$ directions.
* At least one order $t\ge4$ in the following table is admissible over $K$.

| Count | Candidate orders |
| --- | --- |
| $2n-3\le m\le\binom n2$ | $6$ |
| $m=2n-4$ | $6$ if $n$ is even. All $t$ with $E(n,t,4)$. All even $t$ having a nontrivial odd divisor and $E(n,t,2)$. The order $n-1$, and also $n$ if $5\mid n$. |
| $m\le2n-5$ | All $t$ with $E(n,t,2n-m)$. All $t=2qh$ with $q\ge2$ even, $h$ odd, $n\le qh+1$ and $m=(2q-1)h$. Also $n-2$ if $m=2n-6$ and $n$ is even. |
| $m>\binom n2$ | None |

All candidate orders satisfy $3t\le8n$. For ordinary offsets $t\le 2n$. In the centred case $3t=6qh\le4(2q-1)h=4m$. The remaining cases are immediate. For realization in some real field of degree **at most** $d$, replace admissibility by $\varphi(t)\le2d$. Necessity follows by divisibility, and $K_t$ witnesses sufficiency.

For a direction budget $M\ge n$, take the union of the lists for $m\le M$ and minimize $\varphi(t)/2$ there. This is exactly the least possible degree, and $t=n$ at $m=n$ guarantees a candidate. Section 4 gives a second formula simultaneously for all degree and direction budgets. Throughout the paper $N$ may be enlarged by an absolute amount to cover the finitely many general-position theorems.

### Background

[Jamison](https://www.sciencedirect.com/science/article/pii/0012365X86900129) proved $m\ge n$ for $n\ge3$ and characterized equality by affine regularity. [Makhul and Pinchasi, Theorem 1.5 and the example following it](https://arxiv.org/pdf/2110.06179#page=3) treat a quadric with the line at infinity below $3n/2$, and give a configuration of two rotated regular polygons at the boundary. [Huck, Theorem 3.3](https://arxiv.org/pdf/0801.3218#page=4) characterizes the existence of affinely regular polygons under his nondegeneracy and affinity hypotheses by real cyclotomic containment. The cross ratio of four successive directions appears in [Huck's proof of Theorem 3.1](https://arxiv.org/pdf/0811.3546#page=5).

[Paper II, Theorem 8.1 and Corollary 8.2](https://github.com/cahos7381/few-directions/blob/1827eb848effe62845a12e52180a7d4f057c8fdc/paper/field-degree/field-degree.tex#L684-L733) give the fixed-field minimum on conics and for large convex sets. [Section 9](https://github.com/cahos7381/few-directions/blob/1827eb848effe62845a12e52180a7d4f057c8fdc/paper/field-degree/field-degree.tex#L966-L970) asks about large lattice sets in general position. Here the conic reduction is uniform over all fields. It permits exceptional points, which contribute actual further counts in Theorem A. Sections 7–9 also determine the minimizing shapes.

## 2. Recovering the field

### Coordinates and directions

A $K$-frame on a general-position set with at least two points gives actual $K$-coordinates. In this frame translate one point to the origin and dilate so that a second point has coordinates in $K$, using its direction. Every remaining point is the intersection of distinct lines through these two anchors with direction vectors in $K^2$. Solving by determinants gives its coordinates in $K$. For $K=\mathbb Q$ a common dilation clears all denominators. The same intersection argument shows that adding points in general position with no new direction preserves an **existing** coordinate field in the original chart.

The code of a nonzero direction vector $z$ is $z/\bar z$. On the unit circle the chord of distinct points $x,y$ has code $-xy$. We write
$$
 XY=\{xy:x\in X,\ y\in Y\},\qquad X^2=XX,\qquad
 R(X)=\{xy:x,y\in X,\ x\ne y\}.
$$
Thus the code set is $-R(X)$. Adding the origin adds the codes $x^2$. For any four direction codes in an affine image of a set admitting a $K$-frame,
$$
  [a,b,c,d]=\frac{(c-a)(d-b)}{(b-a)(d-c)}\in K
$$
when the denominator is nonzero. Indeed this is a projective cross ratio. Replacing differences by determinants of homogeneous representatives cancels the two determinants of a frame change, and vertical directions have representatives in $K^2$ as well. For $w=w_t$ the four positions $0,1,2,3$ in an orbit $zw^i$ give $2+w+w^{-1}$. Positions $0,1,2,4$ give $1+w+w^{-1}$. In particular, density greater than $3/4$ inside a union of full $H_t$-orbits forces admissibility. Translate the four-position test through the union and count the failures from the complement.

### The least field on a circle

**Lemma 2.1.** Let $P$ lie on the unit circle with $|P|\ge5$. There is no restriction on the number of directions. The least field over which the slopes can be defined after an affine change is
$$
 \mathbb Q\big(\operatorname{Re}(x/y):x,y\in P\big).
 \tag{2.1}
$$

To prove necessity, let $D(x,y)=2-2\operatorname{Re}(x/y)$, the squared chord length. For four distinct points $x,y,a,b$, the cross ratio of the directions of the four cross edges is
$$
 \frac{D(x,y)}{D(a,b)}.
$$
Indeed their circle codes are $-yb,-ya,-xb,-xa$, in that order. Substitution in $(c-a)(d-b)/((b-a)(d-c))$ proves the formula. These cross ratios lie in every field of definition of the directions. In this calculation cross edges may be parallel, since the two factors in the denominator are nonzero.

Take a triangle $x,y,z$ and a disjoint reference chord $a,b$. All three squared side lengths of the triangle have the form $tD,uD,vD$, with $D=D(a,b)$ and $t,u,v$ nonzero in the given field. The identity for a triangle of circumradius one yields
$$
 D=\frac{(t+u+v)^2-2(t^2+u^2+v^2)}{tuv}.
$$
One can also verify it directly with $D(x,y)=-(x-y)^2/(xy)$. Thus $D$ and all three squared side lengths lie in the field. Any chosen pair is covered by such a triangle and reference chord.

Conversely, choose $a,b\in P$ with $b\ne\pm a$. Write $w=b/a$, $u=\operatorname{Im}w$. Then $u\ne0$ and $u^2=1-(\operatorname{Re}w)^2\in K$. For $v=x/a$,
$$
 \frac{\operatorname{Im}v}{u}
   =\frac{\operatorname{Re}(v/w)-\operatorname{Re}v\,\operatorname{Re}w}{u^2}\in K.
$$
The real and scaled imaginary coordinates of every $x/a$ belong to $K$, proving sufficiency. All quotients of elements of $P$ consequently belong to the same field $K+i u K$. This proof works for arbitrary real subfields.

For later use, if $t$ is admissible and $u=\operatorname{Im}w_t$, then
$$
 L_t(K)=K+i uK,\qquad u^2\in K.
$$
A unit complex number $v$ belongs to this field precisely when $\operatorname{Re}v$ and $\operatorname{Re}(w_tv)$ belong to $K$. The chart $z\mapsto(\operatorname{Re}z,\operatorname{Im}z/u)$ places the whole field in $K^2$. Any finite collection of roots of unity inside $K+i uK$ generates a cyclic group. If its order $h$ is at least four, a generator has trace in $K$, so $h$ is admissible. In particular, an upper bound $B$ for the admissible orders bounds the size of every class of points whose pairwise ratios are roots of unity.

A unit step $g\in L_t(K)$ of infinite order always exists. For instance the numbers $(1+i u x)/(1-i u x)$ for rational $x$ are distinct and lie in $\mathbb Q(w_t)$. Only finitely many are roots of unity, by the degree formula and $j\le2\varphi(j)^2$. For unit steps with rational coordinates the same argument works over $\mathbb Q(i)$.

## 3. Proof of the full spectrum

### 3.1. Geometric and additive inputs

We use the following proved reduction from the companion work. For $n\ge N$ in general position with $m\le2n$, an affine image of $P$ satisfies at least one of the following descriptions.

1. It lies on the unit circle, with the origin also allowed.
2. It lies on the parabola $(x,x^2)$.
3. It lies on the hyperbola $(x,1/x)$, with the origin also allowed.
4. Its circular part lies in $H_t$ for some $t$, has more than $2t/3$ members and determines the full regular code set $-H_t$. The other points belong to $\{0,p,-p\}$, with $p$ present, nonzero and off the circle.

In the last case $t\ge n-3$ and $t$ is admissible. The reduction is `Five` in the Lean library. It follows from `linear_chief` at coefficient two and `Arithmetic.near_alternatives`. We use the finite results on the central and outlying cases of this reduction below, spelling out the relevant hypotheses and outputs. Their geometric proofs are separate inputs.

Two additive bounds will be used. For nonempty finite subsets of an abelian group, written multiplicatively, and $H$ the stabilizer of $XY$, we have
$$
 |XH|+|YH|\le |XY|+|H|.
 \tag{3.1}
$$
This is [Kneser's theorem](https://doi.org/10.1007/BF01174162) in the formulation of [DeVos, Theorem 1](https://arxiv.org/pdf/1303.3539#page=1). By [Wang, Theorem 1.1](https://arxiv.org/pdf/2612.06900#page=2), if some element of $XY$ has just $r$ ordered representations in $X\times Y$, then
$$
 |\{xy:x\in X,\ y\in Y,\ x\ne y\}|\ge |X|+|Y|-2-r.
 \tag{3.2}
$$
Here the minimum number of representations in the theorem is at most $r$.

### 3.2. Ordinary products and the critical diagonal

For $X$ on the unit circle with $|X^2|<2|X|$, write $H_t$ for the full stabilizer of $X^2$. It is finite because multiplication acts freely on the nonempty finite set $X^2$. Put $Z=XH_t$, $|Z|=jt$. Then $Z^2=X^2$. By (3.1), $2|Z|\le|X^2|+t$, and $|X^2|<2|Z|$. Both sides are multiples of $t$, giving
$$
 |X^2|=(2j-1)t,\qquad |X|\le jt.
 \tag{3.3}
$$

**Lemma 3.1 (the critical diagonal).** Suppose $|X|=n$ and $|R(X)|\le2n-4$. Either $R(X)=X^2$ or exactly two products are missing, $|R(X)|=2n-4$ and $|X^2|=2n-2$. In the latter case $t$ in (3.3) is even, and if $t>2$ then $t$ has an odd divisor greater than one.

We recall the argument of [Paper II, Lemma 8.3](https://github.com/cahos7381/few-directions/blob/1827eb848effe62845a12e52180a7d4f057c8fdc/paper/field-degree/field-degree.tex#L740-L794). A missing product $v$ has at most two representations, the squares of opposite points. By (3.2) both must occur, and the restricted count is $2n-4$. Put
$$
 U=\{x^2:x\in X\},\qquad V=\{x^2:x,-x\in X\}.
$$
Then $|U|+|V|=n$. In $U\times V$ only $(v,v)$ represents $v^2$, since one may choose the sign of the second square root to obtain the missing product $v$. By (3.2) at least $n-3$ products of unequal members occur. Each lifts to both signs in $R(X)$. Thus $|R(X)\cap(-R(X))|\ge2n-6$. Negation sends each missing product into $R(X)\setminus(-R(X))$, leaving at most two missing.

If only one were missing, (3.3) would give $(2j-1)t=2n-3$, so $t$ would be odd. Every occupied coset would have at least $(t+3)/2$ members. On the coset of a square root of $v$ the involution $x\mapsto v/x$ has one fixed point. Avoiding unequal partners permits at most $(t+1)/2$ members. Hence exactly two products are missing, and $t$ is even.

Now suppose $t>2$. The $t/2-1$ vacancies all lie in the square-root coset for each missing product, by the same involution with two fixed points. Normalize that common coset to $H_t$ and the missing products to $1,w$. For $F=X\cap H_t$ we have $|F|=t/2+1$, $F\cap F^{-1}=\{1,-1\}$ and $F\cup F^{-1}=H_t$. If $x\in F$ and $x^2\ne w$, then $w/x\notin F$, hence $x/w\in F$. Were $w$ of even order, no $w^{-i}$ could square to $w$. Iteration from $1$ gives all powers of $w$ in $F$, contradicting the missing product $w\ne1$. This proves the lemma.

### 3.3. Elliptic witnesses

For $s\ge4$ with every diagonal represented, (3.3) gives the ordinary condition $E(n,t,s)$. Since $t\ge s$, a full direction orbit recovers its trace. Conversely let $E(n,t,s)$ hold, with witness $j$. Form the $j$ layers $g^iH_t$, $0\le i<j$, with $g$ a unit of infinite order in $L_t(K)$, and remove any $jt-n=(t-s)/2$ points. Before deletion all $(2j-1)t$ ordinary products occur. For any one product $xy$, the pairs $(ux,u^{-1}y)$, $u\in H_t$, give $t$ representations. At most two have equal components, and each deletion destroys at most two more. At least $s-2>0$ survive. Thus the count is exact and the field chart of Section 2 suffices.

If two diagonal labels are missing and $n$ is odd, $2n-2=(2j-1)t$ excludes $t=2$. Lemma 3.1 gives the odd divisor and $E(n,t,2)$. More than three quarters of $-X^2$ still occur, so Section 2 again recovers the trace. For the converse write $2r\mid t$ with $r>1$ odd. Choose $\zeta$ primitive of order $2r$. In the initial layer keep
$$
 F=\{\pm\zeta^i:0\le i\le(r-1)/2\}
 \ \cup\ \{z\in H_t:\operatorname{Im}(z^r)>0\}.
$$
Keep all other layers full. The two disjoint parts of $F$ have sizes $r+1$ and $(t-2r)/2$, so the required number of points remains. The products $1$ and $\zeta^{r-1}$ have only diagonal representations in $F$. Indeed both have $r$-th power $1$, excluding the open half of the construction. In the paired arc the two extreme exponent sums force equal indices and equal signs. Since $2|F|>t$, $F^2=H_t$. The two missing labels reduce the restricted count to at most $2n-4$, and Lemma 3.1 gives equality.

### 3.4. The centre and the poles

For $s\ge5$, the finite geometric classification (`Alternatives.five`, `centred_cyclic_five` and `Outlying.twin`) leaves, besides the uncentred ellipse, exactly the following two models.

**Centred polygon.** Take even $q\ge2$ and odd $h>0$. Pick an antipodal transversal $S\subset H_{2q}$ with $|S^2|=2q-1$. Take the $h$-th roots of all members of $S$, delete $e$ arbitrary points with $2e+3\le h$, and add the origin. This is `InPattern`. Its size is $n=qh+1-e$ and its count is $m=(2q-1)h$. To see the count, every ordinary product of the initial rim survives as a distinct-pair product by the $H_h$ representation argument. Radial codes add nothing. Indeed $-x^2$ has $h$-th power $-(x^h)^2$, which belongs to $S^2$. In the cyclic indices modulo $2q$, each even target has two square roots or fixed indices of its partner involution. These are opposite, so the transversal meets one. Thus all even targets occur, including the negatives of squares because $q$ is even. Antipode-freeness gives general position.

Conversely the centred line of Theorem A gives $e=qh+1-n\ge0$, with $2e+3\le h$ by $s\ge5$. Taking consecutive indices $0,\ldots,q-1$ gives an eligible transversal. The full ambient order $t=2qh$ suffices by the field chart. It is necessary as well. The code set is $H_h$-periodic inside $H_t$ with density $1-1/(2q)$. For $q>2$ apply the four-position test. For $q=2$ there are three consecutive positions, and the fourth power of the primitive step belongs to $H_h$. Use positions $0,1,2,4$ instead.

**Opposite poles.** Take even $t=n-2$ and the full $H_t$ with two opposite intersections $p,-p$ of tangents, in general position. These are the valid two-pole configurations of `Twin.Valid`. For contacts $a,b$ at $p$ the tangent equations give
$$
 (a+b)p=2ab,\qquad a+b\ne0.
$$
Thus both poles belong to $L_t(K)$ when $t$ is admissible. The $t$ polygon directions force admissibility. The lines from $p$ to the polygon have distinct directions. A direction already in the polygon is possible only at one of the two contacts, since the second intersection of a parallel chord through a polygon vertex is again a polygon vertex, or the chord is tangent. The opposite pole adds the same directions by symmetry. The line of the poles has code $ab\in H_t=-H_t$, so the total is $2t-2=2n-6$. In short separation $r$ steps, $1\le r<t/2$, validity for large even $t$ requires and suffices that $r$ be odd and that $t=4r$ imply $3\nmid t$ (`Twin.Short.valid_iff`). In particular adjacent contacts always work here.

### 3.5. Four savings at odd cardinality

For $m=2n-4$ and $n$ odd, the parabola is excluded by its $2n-3$ lower bound, and the hyperbola by the equality condition in Section 7.6. A hyperbola with its centre also fails that count. Section 3.3 covers the ellipse without its centre.

For a centred ellipse, the odd case of the pentagon theorem (`centred_four_odd`) forces $5\mid n$. After normalization, sign the points of $H_n\setminus\{1\}$ and add the origin. On $H_5\setminus\{1\}$ give the two inverse pairs opposite signs, constant on each pair. On the other cosets of $H_5$ use constant signs opposite on inverse cosets. The code set is
$$
 H_n\ \cup\ -\big(H_n\setminus(H_5\setminus\{1\})\big).
$$
This gives the required count and trace. Indeed squares from the origin give $H_n\setminus\{1\}$ and a pair from inverse noncentral cosets supplies the code $1$. For a product in $H_5\setminus\{1\}$, factors in noncentral inverse cosets have different signs. Within the central pentagon the only distinct pairs of the same sign have product $1$. Every element outside $H_5$ is a product of a member of the punctured pentagon and a member of the corresponding noncentral coset with the same sign. Thus the negatives present are exactly those displayed. Oddness prevents antipodes, and the field chart for $n$ contains all signed representatives.

For off-circle poles the odd boundary theorem (`Outlying.odd_boundary` and `Solo.normalized`) gives either a valid pair of poles with one polygon vertex deleted, or a single pole on a polygon from which one endpoint of every secant through the pole has been removed. In the first case $t=n-1$. In the second case the finite secant count for contacts $r$ steps apart gives
$$
 n+\mathbf 1_{2\mid t,\ 2\mid r}
   +2\mathbf 1_{t=4r,\ 3\mid t}=t+1.
$$
With $n$ odd, $t$ must be even and the first indicator zero. Hence $t=n-1$ or $6\mid n+1$. In the latter case $E(n,6,4)$ holds. In the former the regular directions recover the trace of order $n-1$. Conversely one pole with adjacent contacts on the full even $(n-1)$-gon gives $2(n-1)-2$ directions by Section 3.4.

### 3.6. Integer witnesses and the upper interval

For even $n=2k$ take both signs of $g^i$ for $0\le i<k$, where $g$ is a rational-coordinate unit of infinite order. Each interior product exponent $1,\ldots,2k-3$ contributes both signs. Each extreme exponent contributes one sign. The count is $2(2k-3)+2=2n-4$.

For $2n-3\le m\le\binom n2$ take $n$ nonnegative integers having exactly $m$ sums of distinct elements. To see that all such numbers occur, start from $n=3$. The sets
$$
 \{0,\ldots,n-2\}\cup\{L\},\qquad n-1\le L\le 2n-4,
$$
give all counts from $2n-3$ through $3n-6$. The remaining interval starts at $3n-6$ and follows by adjoining a sufficiently distant new integer to each example of size $n-1$, which adds $n-1$ sums. Map an integer $i$ to $g^i$. Infinite order makes the count exact on the circle. Dilation clears denominators in both constructions. This proves Theorem A.

## 4. Periodic savings and the last exceptions

### 4.1. The periodic table

Write $\mathcal T_K$ for the set of admissible orders of a real number field $K$ and $B_K=\max \mathcal T_K$. For a degree budget $d\ge1$ put
$$
 \mathcal T_d=\{t\ge4\mid \varphi(t)\le2d\},\qquad B_d=\max \mathcal T_d.
$$
The subscript $d$ refers to all real number fields of degree **at most** $d$. The set $\mathcal T_d$ is the union of their admissible order sets. Indeed admissibility forces $\varphi(t)\mid 2[K:\mathbb Q]$, and the real trace field $K_t=\mathbb Q(w_t+w_t^{-1})$ has degree $\varphi(t)/2$. The orders $4$ and $6$ belong to both tables. Both sets are finite by $t\le2\varphi(t)^2$. Indeed $\varphi(p^e)^2/p^e=p^{e-2}(p-1)^2$ is at least one except at $p^e=2$, where it is $1/2$. In particular $t\le\varphi(t)^2$ for odd $t$.

For either table $\mathcal T$, let $R_{\mathcal T}(n)$ consist of the savings from the following three rules.

1. Include $3$. Include $4$ when $n$ is even.
2. Include $s\ge4$ if $E(n,t,s)$ holds for some $t\in\mathcal T$.
3. Include $4$ if $E(n,t,2)$ holds for some even $t\in\mathcal T$ having an odd divisor greater than one.

Write $b_{\mathcal T}(n)=\max R_{\mathcal T}(n)$. Each table has period $\operatorname{lcm}(\mathcal T)$, by the offset test and the inclusion of $6$. For $B=\max\mathcal T$ one has
$$
 3\le b_{\mathcal T}(n)\le B,\qquad b_{\mathcal T}(n)=B\iff B\mid n .
$$
Only rule 2 can attain $B$, and its congruence then reduces to $B\mid n$.

**Theorem B (fixed orders).** For $n\ge N$ the following hold for each table. The attainable counts refer to the fixed field for $\mathcal T_K$ and to the union over fields of degree at most $d$ for $\mathcal T_d$.

* For $n>B+2$ the attainable savings $s\ge3$ are exactly $R_{\mathcal T}(n)$.
* Already for $2n>B+2$ the only possible additions are $4$ when $n-1\in\mathcal T$ or when $5\mid n$ and $n\in\mathcal T$, and $6$ when $n$ is even and $n-2\in\mathcal T$. Each addition is attainable under its stated condition.
* Every configuration satisfies $m+B\ge2n$. Equality is possible exactly when $B\mid n$.

For the second assertion the centred candidate of order $2jh$ would require $n\le jh+1$. For the third assertion an ordinary candidate satisfies $s\le t$. A centred candidate has $s\le h+2<2jh$ because $j\ge2$ and $h\ge1$. The two-pole candidate has $s=6<n-2$ in this range. The other families save at most four. This reasoning also proves the equality test without any requirement that $n$ exceed $B$. In particular the fixed-field minimum for $n>B_K+2$ is $2n-b_{\mathcal T_K}(n)$.

### 4.2. A single minimum formula

**Theorem C (all degree budgets).** For every $n\ge N$ and $d\ge1$ the least possible count over all fields of degree at most $d$ is
$$
                       2n-b_{\mathcal T_d}(n).
$$
It is the same for directions in a field after an affine change, coordinates in a field, convex position with such coordinates, and points on an ellipse with such coordinates. For any $M\ge n$ the least degree for at most $M$ directions is therefore
$$
       \min\{d\ge1\mid 2n\le M+b_{\mathcal T_d}(n)\}.
$$
The four geometric formulations again agree. These identities hold simultaneously for all $d$ and $M$.

**Proof.** The periodic saving for a degree budget is the largest $b_{\mathcal T_K}(n)$ among fields of degree at most $d$. Each single rule uses at most one order. The fixed-field conic construction of Paper II thus realizes the proposed minimum on an ellipse. For $n>B_d+2$ the lower bound follows from Theorem B.

Consider $1000\le n\le B_d+2$. We first check two elementary estimates. Every even $t\le4d$ with $t\ge4$ lies in $\mathcal T_d$, since $\varphi(t)\le t/2$. Also $B_d\le2d^2$ for $d\ge3$. Here are details for the latter bound.

For odd $a\ge7$ one has $4a\le\varphi(a)^2$. There is a divisor $u$ equal to a prime at least seven, or to one of $9,15,25$. Each satisfies $4u\le\varphi(u)^2$. The general estimate $v\le\varphi(v)^2$ for odd $v$ and $\varphi(uv)\ge\varphi(u)\varphi(v)$ give the claim. For $a\ge7$ of either parity one gets $a\le\varphi(a)^2$. Indeed for $a=2v$ with $v$ even this follows from $v\le2\varphi(v)^2$, and for $v$ odd use the preceding odd estimate or check $v=5$. Finally for $a\ge13$ one has $2a\le\varphi(a)^2$. In the even case write $a=2v$, so $v\ge7$, and apply the appropriate estimate to $v$ according to its parity. This proves the bound on $B_d$ by considering $B_d\le12$ and $B_d\ge13$ separately.

In particular $d\ge12$ in the range under consideration. Set
$$
             k=\left\lceil\frac n{4d}\right\rceil,\qquad
             t=2\left\lceil\frac n{2k}\right\rceil.
$$
Then $t\le4d$, $n\le kt<n+2k$ and $2k\le d+2$. If $k\le3$ then $t\ge n/3$. For $k\ge4$ use $n>4d(k-1)\ge3dk$, hence $t>3d$. In both cases $t\ge4k+7$. Rule 2 therefore supplies a saving
$$
                   t-2(kt-n)>t-4k\ge7 .
$$

Any improvement on the proposed minimum would save at least seven. An ordinary witness is already covered by rule 2. For a centred witness write $j=2a$, $v=ah$, so its order is $4v$, its size is at most $2v+1$, and its count is $4v-h\ge3v$. There is a replacement $2v+1\le u\le3v$ with $\varphi(u)\le\varphi(4v)$. Take $u=3v$ if $v$ is even or $3\nmid v$. For even $v$ we have $\varphi(3v)\le3\varphi(v)<4\varphi(v)=\varphi(4v)$, and in the odd case coprime to three both totients are $2\varphi(v)$. If $v=3z$ is odd take $u=8z$, using $4\varphi(z)\le2\varphi(3z)=\varphi(4v)$. Rule 2 with a single $u$-gon gives a count at most the centred count. Thus the periodic maximum cannot be improved. This proves the theorem.

### 4.3. A sharp cutoff over specified fields

For even $t\ge6$ let $w=w_t$. The trace field $K_t$ has exactly the admissible orders
$$
          \{4,6\}\ \cup\ \{s\ge4\mid s\mid t\}.
$$
To see this let a primitive $s$-th root $v$ have trace in $K_t$. If $\gcd(s,t)>2$, the fields $K_t(v)$ and $K_t(w)$ contain a common nonreal root of unity and hence coincide. Every root of unity in $\mathbb Q(w)$ has order dividing the even integer $t$. Indeed a further root would generate with $w$ a root of order a proper multiple of $t$, whose totient would be strictly larger. If $\gcd(s,t)\le2$, adjoining $v$ to $\mathbb Q(w)$ costs degree at most two. Consequently
$$
 \varphi(t)\varphi(s)=\varphi(\operatorname{lcm}(s,t))\le2\varphi(t).
$$
This leaves $4$ and $6$. The divisors of $t$ are immediate from powers of $w$.

**Theorem D (last fixed-field exceptions).** Take any sufficiently large multiple $t$ of six. Then $B_{K_t}=t$. At $n=t+1,t+2$ the periodic table has respective maxima $3,4$. For every divisor $u\ge4$ of $t$ one can reduce the offset test to size $1$ or $2$, where even the offset $2$ is impossible. The additional order $4$ has no odd divisor greater than one and adds no saving here. The last exceptional rules from Theorem B give actual maxima $4,6$. Thus both sizes have the same minimum $2t-2$ and the cutoff $n>B_K+2$ is sharp.

There is also an exact geometric correspondence. At size $t+2$ a minimizer is a regular $t$-gon with a valid pair of opposite tangent intersections in some affine chart. At size $t+1$ the minimizers are precisely all one-point deletions of these sets. All deletions preserve the entire direction set. The upper and lower bounds force this equality. Conversely the odd-boundary classification gives a single pole with a full polygon, or a pair of poles with one polygon vertex deleted. In the single-pole case the opposite pole completes the configuration.

Each minimizer of size $t+1$ has a **unique** real one-point extension preserving general position and introducing no new direction. Any such extension has the same slope field, hence must be a full two-pole minimizer. To see uniqueness, suppose there were two completions by central symmetry, with reflection maps $x\mapsto c-x$ and $x\mapsto b-x$. Outside at most four exceptional original points, both compositions send $x$ into the original set. If $b\ne c$, the three points $x,x+(b-c),x-(b-c)$ are distinct and collinear. With the same centre the missing partner is forced. The new point has the form $x+y-a$ for three earlier points, so it preserves the original coordinate field and any ambient lattice.

### 4.4. Exact boundary tests for a degree budget

**Proposition 4.1.** Let $B=B_d\ge N$. The two boundary sizes admit an exact arithmetic test for the full spectrum. At $n=B+2$ the only possible extra saving is $6$, and it is extra **if and only if $B-1$ is prime**. At $n=B+1$ the only possible extra saving is $4$. It is extra if and only if $B-1$ is prime and the odd part of $B$ has no factorization into two integers greater than one. These statements concern the full spectrum. Theorem C shows why the minimum is unaffected for large $n$.

In both ordinary offset tests, the count is $2(B-1)$ and the order must be $2e$ with $e\ge3$ dividing the odd integer $B-1$. Its totient is $\varphi(e)$. If $B-1$ is prime, $\varphi(e)=B-2>2d$, using $B\ge4d$ and $B\ge6$. Otherwise the smallest prime divisor is at most $2d$, by $B\le4d^2$ for $d\ge2$. The case $d=1$ has $B=6$.

At size $B+1$, rule 3 can also give $4$. Write the order as $2e$. Its offset condition is equivalent to $B=ue$ for an odd $u$. The inequality $2e\le B$ forces $u>1$, and $e$ must have an odd divisor greater than one. Conversely such a factorization gives $\varphi(2e)\le2\varphi(e)\le\varphi(u)\varphi(e)\le\varphi(B)$, so the proposed order is available.

## 5. Inverse theorem over every real subfield at five savings

### 5.1. An ordinary product theorem

Say that two points of the unit circle have the same **phase** when their ratio is a root of unity. A stack of order $h\ge1$ and width $k$ is the union of $ag^iH_h$, $0\le i<k$, with $|a|=|g|=1$. When used with multiple phases the step $g$ has infinite order. A layer is the full coset at one index.

We use the following finite theorem from the project (`Directions.Corona.product_classification` in `Corona28Class`). For a circle set $P$ of $k\ge2$ phases, $|P^2|<2|P|$ if and only if $P$ lies in a stack of width $k$ such that, writing $A$ for the retained points of its initial layer and $\ell$ for the number of omissions outside this layer,
$$
                  |A^2|+2\ell<2|A|.
 \tag{C}
$$
We call this a cut. The inequality gives $2\ell<|A|$. In particular every layer is occupied, any two distinct layers together retain more than $h$ points and every noninitial layer retains more than $h/2$ points. By the pigeonhole principle the ordinary square consists of $A^2$ and all $2k-2$ positive-exponent layers in the square of the stack. This proves the easy implication and records the precise additional information used from the classification.

### 5.2. The three families

**Theorem E.** For $n\ge N$, simultaneously for all real subfields $K$ and $s\ge5$, the sets in general position over $K$ with $2n-s$ directions are precisely the following three families. The only asymptotic input is the general-position structural theorem at $2n$. For sets on an ellipse the first family is exact at every size.

**1. The elliptic family.** Choose integers $r\ge s$, $d\ge1$, $k\ge1$ with $h=rd$ admissible. Choose a subset $A\subseteq H_d$ satisfying the two tests
$$
 |A^2|+1=2|A|,\qquad \{c\in\mathbb C^\times:cA^2=A^2\}=\{1\}.
 \tag{5.1}
$$
Choose $|a|=1$. For $k\ge2$ choose a unit step $g\in L_h(K)$ of infinite order. For $k=1$ the step has no effect. Form
$$
 E=\{z:(z/a)^r\in A\},\qquad
 X=E\ \cup\ \bigcup_{i=1}^{k-1}a g^i H_h.
 \tag{5.2}
$$
Take any invertible affine image of $X$ and delete any $(r-s)/2$ points. The parameters must satisfy
$$
 2\big((k-1)d+|A|\big)r+s=2n+r.
 \tag{5.3}
$$
This condition includes the parity constraint. The size of $X$ is $\big((k-1)d+|A|\big)r$. In particular $r$ is the full rotation order of the direction codes in the circle chart. The tests on $A$ involve only the finite cyclic group of order $d$.

**2. The centred family.** Take any of the centred patterns `InPattern` with even width $q\ge2$, odd base order $h$ and $(2q-1)h+s=2n$. The ambient order $2qh$ must be admissible. In these patterns one takes the centre and a lifted antipodal transversal of the $2qh$-gon with one missing product in the quotient, subject to the allowed deletions from the rim. The entire underlying polygon and the centre admit coordinates over $K$.

**3. Two opposite poles.** Here $s=6$ and $h=n-2$ is admissible. Take any affine image of the $h$-gon with two opposite valid poles as in Section 3.4. The admissibility test is necessary and sufficient for each such pair.

In the first family, the exact circle completion is $X$ even after arbitrary allowed deletions. Without a further size assumption this is a statement about extensions on the ellipse. Section 6 gives conditions under which this completion accounts for every extension in the plane.

### 5.3. Proof of the elliptic case

Normalize the ellipse to the unit circle and write $P$ for the normalized sample. The direction code of a distinct pair is minus its product. At saving at least five the restricted products already exhaust $P^2$. Let $H_r$ be the full stabilizer of $P^2$ and put $X=PH_r$. By Lemma 3.1 and (3.3) we have
$$
 X^2=P^2,\qquad |X^2|+r=2|X|,\qquad r\ge s.
 \tag{5.4}
$$
The direction orbit forces $r$ to be admissible. The completion is over $K$ since every added point is the intersection of two lines through original points having original directions. The set $X$ contains every extension on the circle preserving the directions. By Lemma 3.1 such an extension also preserves the ordinary square. Indeed any extending set with the same square has the same period and its completion has the same size by (5.4). This also proves uniqueness on the circle.

For a primitive $r$-th root $w$, every quotient $x/y$ of completed points belongs to $L_r(K)$. Indeed $wx\in X$, so Lemma 2.1 gives the two real parts of $x/y$ and $wx/y$ needed in Section 2.

If there is only one phase, take $a\in X$. All $x/a$ belong to $L_r(K)$ and have finite order. Take $h$ to be the least common multiple of $r$ and these finitely many orders. Combining primitive roots gives a primitive $h$-th root in $L_r(K)$, hence $h$ is admissible. We have $r\mid h$, $X\subseteq aH_h$ and can take $E=X$, $k=1$. This argument works also for ground fields with unbounded admissible orders.

Suppose there are $k\ge2$ phases. Apply Section 5.1 to $|X^2|<2|X|$. It gives a stack $\bigcup_{i=0}^{k-1}ag^iH_h$ containing $X$, with $g$ of infinite order. Put $E=X\cap aH_h$. The square is
$$
 X^2=E^2\ \cup\ \bigcup_{i=1}^{2k-2}a^2g^iH_h.
 \tag{5.5}
$$
Each missing point in a noninitial layer could therefore be added without changing the square or the directions. Maximality gives (5.2), with $E$ yet to be identified. Since $H_r$ preserves phases it preserves $E$, so $r\mid h$. By (5.4) and (5.5),
$$
 |E^2|+r=2|E|.
$$
Every rotation preserving $E^2$ lies in $H_h$ and hence fixes all the full layers of (5.5). Thus $E^2$ has full period $H_r$. Conversely, for a set of form (5.2) the full period of the square can be read off from $E^2$. A rotation preserving the square translates its finite set of phases in a torsion-free ordered quotient, hence fixes every phase. It must preserve $E^2$.

One full layer of (5.5) proves that $h$ is admissible by the direction-orbit test. For $x\in E$ the point $gx$ belongs to the next full layer. The quotient argument gives $g\in L_r(K)\subseteq L_h(K)$.

Finally project by $z\mapsto(z/a)^r$ and call the image of $E$ by this map $A$. Then $A\subseteq H_{h/r}$. Every fibre on $E$ is a full $H_r$-orbit and the analogous map on $E^2$ uses $a^2$ in place of $a$. This gives $|E|=r|A|$, $|E^2|=r|A^2|$. A nontrivial rotation preserving $A^2$ would lift to a rotation outside $H_r$ preserving $E^2$. This proves (5.1). The same argument in reverse proves the exact period and cardinality assertions for every template. With $|X|=((k-1)d+|A|)r$ and $|X^2|=2|X|-r$, the required size is exactly (5.3).

For sufficiency, (5.2) is contained in a stack admitting coordinates over $K$, by using the real basis $1,w_h$ and absorbing $a$ into the affine chart. Formula (5.5) follows because all positive phases of the tail are full. Each product $xy$ has the representations $(ux,u^{-1}y)$ for $u\in H_r$. At most two of these are diagonal. Each deleted point blocks at most two additional representations. Since $2+(r-s)<r$, some distinct pair survives for every product. The direction count and the freedom of the deletion set follow.

### 5.4. Finite lists at positive fractions of the order bound

Let $B$ be any upper bound for the admissible orders. Then $sd\le rd\le B$. Hence it suffices to test $1\le d\le\lfloor B/s\rfloor$, using at most $2^d$ subsets at order $d$. At any fixed positive lower bound on $s/B$ the lists are independent of $n$ and $K$. The step $g$ remains a geometric parameter. This count concerns discrete first-layer patterns, without any assertion that distinct data give inequivalent affine classes.

For $n>B+3$ and $s\ge5$ only the elliptic family occurs. More generally the same holds if
$$
 (B+2<2n\ \text{or}\ B+8<4s),\qquad
 (B+3<n\ \text{or}\ 7\le s).
$$
Indeed the centred family has $n\le qh+1$ and $s\le h+2$, with $4h\le2qh\le B$. Two poles require $s=6$ and $n-2\le B$.

For $d\le3$, (5.1) forces $|A|=1$. The only other possibility from cardinalities would be $d=3$, $|A|=2$, giving $A^2=H_3$ and violating the stabilizer test. Replacing $a$ by one point of $E$ leaves every full layer unchanged and makes $E=aH_r$. For all sufficiently large $n$ and $s\ge5$ this gives the following consequences.

* If $B<3s$ the completion consists of a single $r$-gon followed by full $r$-gons or full $2r$-gons. In each model the same tail size is used throughout.
* If $B+8<4s$ the list also permits full $3r$-gons in the tail.
* At $B+8=4s$ the elliptic list stays the same. The only additional family has $q=2$, $h=s-2$, $B=4h$ and $n=2h+1$. It is the undeleted two-phase centred pattern.

If $B<3s$, then either $s\ge8$ and $B+8<4s$, or $B$ is bounded absolutely so that $n>B+3$. At $B+8=4s$ the centred inequalities force $h=s-2$, $q=2$ and equality in $n\le qh+1$. The pole case here has $s=6$ and hence bounded $B$, excluded for large $n$.

The last boundary is attained for every odd $h\ge3$ over the trace field of order $4h$. Its largest admissible order is $4h$ by Section 4.3. The complete centred pattern has $2h+1$ points, $3h$ directions and a single interior point. Thus the strict inequality excluding this family is sharp.

## 6. Canonical completion near the largest saving

### 6.1. Completing the sample

**Theorem F (canonical completion).** Let $B$ bound all admissible orders over $K$. Assume $s\ge5$ and $2s>B$. For $n\ge N$, an $n$-point set $P$ is in general position over $K$ and has exactly $2n-s$ directions if and only if it has the following description.

* Choose an admissible order $r\ge s$ and a positive integer $q$ with $(2q-1)r=2n-s$.
* Write $H_r$ for the group of $r$-th roots of unity. Choose a unit complex number $g$ with $g^r\ne1$ and $g\in K+K w$ for a primitive $r$-th root $w$.
* Apply a real invertible affine map $T$ to $X=\bigcup_{i=0}^{q-1}g^iH_r$. Delete any $(r-s)/2$ points from $T(X)$.

Here $r$ is even and $g$ has infinite order, both consequences of $2r>B$. The one-layer case allows any such step because the set then does not depend on it. All these assertions include orders and numbers of layers growing with $n$.

The full set $Q=T(X)$ is intrinsic. It is exactly the set of real planar points $z$ such that $P\cup\{z\}$ remains in general position and has no more directions than $P$. All individually permitted additions therefore work simultaneously. Every intermediate set $P\subseteq R\subseteq Q$ has precisely the original directions. If the points of $P$ have coordinates in $K$, then so do the points of $Q$ in those same coordinates. The chart and step extend that coordinate realization through all larger widths.

**Proof.** By Section 5.4 only the ellipse occurs. Indeed $s\ge5$ and $B<2s$ give $B+8<4s$. If $s\le6$ then $B$ is bounded absolutely, which also rules out poles. In Theorem E the quotient $d$ satisfies $d\le B/s<2$, so $d=1$. Equation (5.2) now gives precisely the indicated stack.

Every root of unity in $L_r(K)$ has order dividing $r$. Otherwise, together with $w_r$ it generates a finite group of order a proper multiple of $r$, which would be admissible and larger than $B$. Taking the root $-1$ gives even $r$. This argument also proves infinite order for every allowed step.

An extension by a point without new directions still has a $K$-frame and has saving $s+2$. Thus it lies on an ellipse. Five original points in general position determine the conic, so that ellipse is the original one. In circle coordinates Section 5.3 proves that every such point belongs to the same completion. Conversely every point of that completion is individually permitted, and the entire completion is in general position with the same directions. In any prescribed description the full stack is this completion. Its ordinary square consists of $2q-1$ consecutive $H_r$-cosets. Its stabilizer fixes each phase, so is exactly $H_r$. The representation count in Section 3.3 shows that the deleted sample has this same square, and each layer still contains points. The completion is therefore intrinsic, as are $q$ and $r$.

Section 2 gives the old-coordinate assertion. Write $c=T(0)$. It is the midpoint of $T(1),T(-1)$. The vectors $T(1)-c,T(w_r)-c$ give a basis over $\mathbb R$ with coordinates in $K$. Hence $T(z)\in K^2$ for every $z\in L_r(K)$. This gives every wider stack in the same coordinates.

### 6.2. Fields and equivalence

In the notation of Theorem F and for $w=w_r$ the smallest real subfield supporting the directions in any affine frame is
$$
 L(P)=
 \begin{cases}
 K_r,&q=1,\\
 K_r\big(\operatorname{Re}g,\operatorname{Re}(wg)\big),&q\ge2.
 \end{cases}
$$
For **every** real subfield $L$, the directions are defined over $L$ in some affine frame if and only if $L(P)\subseteq L$. This holds without any degree restriction on $L$. For necessity apply Section 2 to the completion, which has exactly the same directions. The regular direction orbit gives $K_r$ and Lemma 2.1 gives the two indicated real parts. Conversely the displayed generators put $g$ in $L+Lw$ when $q\ge2$.

If $B=B_d$ and $[K:\mathbb Q]\le d$, the stronger conclusion $L(P)=K=K_r$ follows. Indeed $2r>B_d$ forces $\varphi(r)>d$, since $\varphi(2r)\le2\varphi(r)$. But $\varphi(r)\mid 2[K:\mathbb Q]$, forcing equality. This proves uniqueness of the supporting real number field among **all** fields of degree at most $d$. The threshold on $n$ is independent of $d$.

Compare two samples as in Theorem F. First compare their intrinsic values $r$ and $q$. For $q\ge2$ the two step parameters $g^r$ must agree up to inversion. In case of inversion, conjugate the second circle chart. With the full layers aligned, the two sets of missing points must be carried to one another by a motion from
$$
 z\longmapsto uz\quad\hbox{or}\quad z\longmapsto ug^{q-1}\bar z,\qquad u\in H_r.
$$
For $q=1$ there is no step constraint and the same dihedral test applies. These conditions are also sufficient. Every affine equivalence extends to the canonical completion and thus maps its missing set to the other missing set. The affine automorphisms of the complete stack are exactly the displayed $2r$ motions.

To see the last assertion, an affine map between normalized complete stacks must carry the unit circle to itself by uniqueness of the conic. It has the form $z\mapsto uz$ or $z\mapsto u\bar z$, $|u|=1$. On passing to phases these maps act by translation or translated reflection on a finite progression in a torsion-free group. There are $q-1$ translates of the step inside that progression. A nonzero difference with that multiplicity must be one step in either orientation. Thus matching the steps up to inversion is necessary, and matching their actual cosets requires $g^r=(g')^{\pm r}$. After a conjugation if required, the translation fixes the starting layer and a reflection exchanges the ends. This gives exactly the displayed maps, all of which work.

**Maximum saving.** For $B=B_K$ or $B=B_d$ and $n=qB$, Theorems B and F give precisely full stacks of order $B$ at $m=2n-B$. In the degree case the field is forced to be $K_B$ and the possible steps are the units of modulus one in $\mathbb Q(w_B)$ outside $H_B$. In the fixed-field case the same description uses $L_B(K)$. All full stacks extend in the original field retaining each earlier point.

### 6.3. One missing point

**Corollary 6.1 (one missing point).** Let $B$ be either $B_K$ or $B_d$ and $n=qB-1$ be sufficiently large. The first direction count is
$$
 (2q-1)B=2n-B+2.
$$
Every optimum is obtained by deleting one point from an optimal full $q$-layer stack of order $B$, and every deletion from every such stack works. The deleted point is the unique real point outside the sample that can be added without creating a new direction or violating general position. It has the form $x+y-a$ with $x,y,a$ in the original sample, so the completion even preserves an original integer lattice.

Deleting a single vertex from a full stack preserves all labels by Section 3.3. For $B\ge8$ the optimal saving is therefore at least $B-2$. A canonical completion has period $r\ge B-2>B/2$, hence $r$ is even. Its cardinality is therefore even. Since it contains $qB-1$ points and has at most $qB$ points by the balance identity, it has exactly $qB$ points. Equality then forces $r=B$ and the exact direction count. The same proof applies at $B=6$ once the four-saving boundary has been handled.

At $B=6$ the sample size is odd. The only improvement on four savings allowed by Theorem A in the bounded-order range is six, forcing $6\mid n$, impossible here. The parabola and hyperbola alternatives are excluded by the count and parity. A central exceptional point would give an admissible order $n$ and an outlying pattern would force $n\le9$. On the ellipse, a missing restricted product would give an even stabilizer order $r\ge4$ with an odd divisor greater than one. Under $r\le6$ only $6$ remains, and the missing-product balance $2n=(2j-1)6+2$ forces even $n$. Thus all products occur. Formula (3.3) gives a period $r\ge4$ with $r\le6$ and $r$ even, since the product count $2n-4$ is even. Its completion has even cardinality $(2n-4+r)/2\in[n,n+1]$, so $r=6$ and the size is $n+1$. An extra point without new directions would give $s=6$ and hence an elliptic set by Theorem E. Five old points force the same ellipse, giving uniqueness.

The affine classification for one hole is particularly simple. For $q\ge2$ there are precisely $\lceil q/2\rceil$ deletion classes above each full affine class. In addition to the step modulo inversion, the sole invariant is the index $i\in\{0,\ldots,q-1\}$ of the punctured layer modulo $i\leftrightarrow q-1-i$.

For $B\ge8$, the affine comparison above gives the claimed count of deletion classes immediately. At $B=6$ any equivalence of deleted samples also extends to their unique completions, so the same argument applies. Central symmetry writes the missing point as $x+y-a$ using an intact opposite pair $x,y$ and the unpaired survivor $a$. Thus the unique extension also preserves any ambient lattice.

## 7. The inverse theorem at three savings

### 7.1. The geometric list and a finite circle theorem

Let $B$ be an upper bound for all admissible orders over the real subfield $K$.

**Theorem G.** There is an absolute $N$ such that whenever $n\ge N$, $n>4B+1$ and $s\ge3$, the following list describes exactly the general-position sets admitting a $K$-frame and having $m(P)=2n-s$.

1. An elliptic stack passing the tests below.
2. For $s=4$, a hyperbolic run with both signs at every index.
3. For $s=3$, an arithmetic progression on a parabola, a hyperbolic run with one sign at every index, or a run with both signs except for one missing point at an end.

The parabola row has points $(i,i^2)$, $0\le i<n$. Write $v_i=(\alpha\beta^i,(\alpha\beta^i)^{-1})$, $0\le i<k$, where $\alpha\beta\ne0$, $\beta^2\ne1$, $\beta+\beta^{-1}\in K$. The single run consists of the $v_i$, with negative $\beta$ allowed. The paired run consists of all $v_i,-v_i$. In the last row one may delete $-v_0$ after reversing indices and changing the overall sign if needed.

For the elliptic test normalize to the unit circle and write $H_h=\{z:z^h=1\}$,
$$
 R(X)=\{xy:x,y\in X,\ x\ne y\}.
$$
The notation $XY$ allows all pairs. Choose $h\ge1$, $|a|=|g|=1$, $g$ of infinite order, and $k\ge0$. The stack consists of $k+2$ layers $ag^jH_h$, $0\le j\le k+1$. Require that $P$ be a subset, and that
$$
 \{g\}\cup H_h\subset K+i uK
 \quad\text{for some real }u\ne0\text{ with }u^2\in K. \tag{7.1}
$$
In particular $h\le B$. Let $A,C$ be the subsets retained at the first and last layers and let $\ell$ be the total number of points omitted **outside** the first layer. Require one of the following.

* **Cut.** $|AA|+2\ell<2|A|$.
* **Full interior.** $k\ge2$, both ends are nonempty and all $k$ interior layers are full.

In both cases the final test is the same,
$$
 |R(A)|+|R(C)|+2\ell+s=2|A|+h. \tag{7.2}
$$
These tests use the restricted products of at most two $h$-point subsets and the number of missing points. They do not require the global direction set. Repeated affine descriptions are allowed.

**Corollary.** In Theorem G substitute $s=b_{\mathcal T}(n)$ from Theorem B with $\mathcal T=\mathcal T_K$. This gives every minimizing affine class over the field. Under a degree budget substitute the maximum for $\mathcal T=\mathcal T_d$, set $B=B_d$ and use the same geometric test for each candidate $K$ of degree at most $d$. The latter test classifies minimizers even when $B_K<B_d$.

The key finite statement concerns the circle alone. Recall that equality of phases means a torsion ratio.

**Theorem H.** Suppose a finite set on the unit circle occupies at least five phases. If $|R(P)|\le 2|P|-3$, it has one of the two stack shapes above, without the field condition. If the set is antipode-free, adjoining the centre gives at least $2|P|$ directions.

The two conclusions of Theorem H are independent. There is no field or parity hypothesis. The use of five phases in this theorem accounts for the uniform bound $4B+1$ in Theorem G.

[Károlyi, Theorem 8](https://karolyigy.web.elte.hu/inverse4.pdf#page=4) characterizes restricted sums of size $2n-3$ by arithmetic progressions for $n\ge5$ when every nontrivial subgroup has order greater than $2n-3$. This covers real addition and positive real multiplication after taking logarithms. Small torsion permits other shapes. For example take $k$ full interior triangles and retain two vertices at both ends. Then $n=3k+4$, $|R(P)|=2n-3$ and $|PP|=2n+1$.

### 7.2. The endpoint estimate and transport

Take an additive phase map $\phi$ from the circle to $\mathbb R$ whose kernel consists exactly of the roots of unity. For instance project angles along $\mathbb Q$ onto a complementary rational vector space in $\mathbb R$. Temporarily write $A,B$ for the two extreme phase fibres, $M$ for the remaining points, and put
$$
 a=|A|,\quad b=|B|,\quad p=|R(A)|,\quad q=|R(B)|,\quad c=|AB|.
$$
The five subsets of $R(P)$
$$
 R(A),\quad AM,\quad AB,\quad BM,\quad R(B) \tag{7.3}
$$
lie in disjoint phase ranges. Their union is the fan. Since $c\ge \max(a,b)$, the bound on $|R(P)|$ implies
$$
 D=2a+2b-p-q-c-3\ge
 (|AM|-|M|)+(|BM|-|M|)\ge0. \tag{7.4}
$$
The unused part of this budget bounds the number of restricted products outside the fan.

We will use the following exact case several times. Suppose the fan exhausts $R(P)$ and $|AM|=|BM|=|M|$. In particular these assertions hold when $D=0$. For any $a_0\in A$, $b_0\in B$ we have $AM=a_0M$ and $BM=b_0M$. All ratios from $C=AB$ preserve $M$ and each of its fibres, since such ratios have phase zero. Let $\lambda,\rho$ be the extreme phases.

Let $X,Y$ denote the first and last fibres of $M$, and take $x\in X$, $y\in Y$. The phase of $xy$ exceeds all phases of $AM$ and is below every phase of $BM$. Thus $XY\subseteq C$. Conversely every nonempty fibre $Z$ of $M$ has at least $c$ elements by the action of $C/d$ for fixed $d\in C$. It follows that $|X|=|Y|=c$. Multiplying all elements of $Y$ before and after any ratio $e/d$ with $e,d\in C$ acts on $Y$ shows that $(e/d)^c=1$. Hence $C=a_0b_0H_c$. All fibres of $M$ are invariant under $H_c$. We may choose $x,y$ with $xy=a_0b_0$.

Set $r=x/a_0=b_0/y$. Its phase is positive. For $z\in M$ of phase strictly less than $\phi(y)$, with $z\ne x$, the product $zx$ has phase below the central value $\lambda+\rho$. By (7.3) it belongs to $a_0M$, giving $zr\in M$. Dually $z/r\in M$ when $\phi(z)>\phi(x)$ and $z\ne y$.

The first rule needs a proof when $z=x$. Take $w$ in the next occupied phase after $X$ inside $M$. There are at least three interior phases, so the second rule applies to $w$. The point $w/r$ lies in $M$ at a smaller phase and must belong to $X$. Both $xy$ and $(w/r)y$ belong to $C$, and their ratio $xr/w$ preserves $M$. Applied to $w$ this gives $xr\in M$ as required.

Consequently all occupied interior phases are consecutive with step $\phi(r)$, since repeated advancement from any phase ends at $\phi(y)$. Each fibre injects by advancement into $Y$ and has size at least $c$, so is a full $c$-gon. With $k$ interior fibres, $M$ consists of the layers $a_0r^i H_c$ for $1\le i\le k$. The two end fibres lie in $a_0H_c$ and $a_0r^{k+1}H_c$ by $C=a_0b_0H_c$ and $xy=a_0b_0$. This proves the required stack description.

### 7.3. Positive slack and one mixed period

Suppose $D>0$. By Jamison's bound each fibre of size at least three has at least as many restricted products as points. If both $a,b\ge3$, we have $p\ge a$, $q\ge b$, and
$$
 p+q+c+4\le2a+2b.
$$
Let $H=H_h$ be the full multiplicative stabilizer of $AB$. Write $d_A=|AH|-a$, $d_B=|BH|-b$. By [Kneser's addition theorem](https://doi.org/10.1007/BF01174162), in the form of [DeVos, Theorem 1](https://arxiv.org/pdf/1303.3539#page=1),
$$
 |AH|+|BH|\le c+h,\qquad
 h\ge d_A+d_B+(p-a)+(q-b)+4. \tag{7.5}
$$

**Claim.** $A$ lies in a single $H$-coset. Choose $x\in A$ in a least populated occupied coset. If $y\in A$ lies in a different coset, some $z\in A$ must satisfy $yz\notin xAH$. Otherwise $(y/x)A\subseteq AH$, so $(y/x)AB\subseteq AB$, contrary to the exact choice of $H$. In particular $z\notin xH$.

Each of $A\cap yH$ and $A\cap zH$ has size at least $h-d_A/2$, by comparing its deficit with that of $xH$. Thus each has more than $(h+2)/2$ elements. Their products cover $yzH$ even with equal factors forbidden. For different cosets this follows by the pigeonhole principle. For the same coset there are more than two ordered representations of each product, and at most two are diagonal. The whole coset $yzH$ misses $x(A\setminus\{x\})$, so $p\ge h+a-1$, contradicting (7.5).

The same holds for $B$. It follows that $AB$ is one full coset and $c=h$. For any occupied $H$-coset in $M$ let $Z$ be its intersection with $M$. Translating $M\setminus Z$ by one element of $A$ gives a set disjoint from $AZ$, hence $|AM|\ge |M|-|Z|+a$. Applying the same argument to $B$ and using (7.4) yields
$$
 2|Z|\ge a+b-D=p+q+h+3-a-b\ge h+3.
$$
Every interior diagonal product is consequently a restricted product.

Since $q\ge b$, $b\le h$ and $p+q+h+4\le2a+2b$, we have $p\le2a-4$ and likewise $q\le2b-4$. By Lemma 3.1 at most two diagonal products are missing at either end, and a positive loss requires equality in that end's estimate. If both lose a product then $h\le4$. The bounds $a\le p$, $b\le q$ force $a=b=h=4$, when the ends are full and lose nothing. Thus $|PP|\le |R(P)|+2<2n$, yielding the cut description by Section 5.1.

### 7.4. Opposite pairs at the ends

Suppose $D>0$ and at least one end has size at most two. The inequalities $c\ge a,b$ and the lower bounds $0,1,a$ for $p$ at $a=1,2,\ge3$ respectively, with the analogous bounds for $q$, leave only
$$
 a=b=c=2,\quad p=q=1,\quad D=1.
$$
Both ends are opposite pairs. Indeed the ratio of the two members of $A$ permutes $B$ without fixing either member, so the ratio is $-1$. Thus $AM$ and $BM$ are centrally symmetric and have even size. Equation (7.4) forces $|M|$ even and both sizes equal to $|M|$. It follows that $M$ and $P$ are centrally symmetric.

Put $U=\{x^2:x\in P\}$. This map doubles phases, so preserves their number and order. The end fibres of $U$ are singletons. Each member $x^2y^2$ of $R(U)$ comes from both $xy$ and $-xy$ in $R(P)$. At most one element of $R(P)$ is outside the fan. At least one of the two products is in the fan, and cannot be in either end square, since $x^2\ne y^2$. Thus $R(U)$ is exactly its fan. Both end translates of its interior have the size of the interior, so the zero-slack transport argument applies.

Every interior point of $U$ now has its square in $R(U)$. Indeed the corresponding exponent is a sum of distinct indices with at least one interior index, and the interior layers are full. Lifting both signs gives $z^2\in R(P)$ for every $z\in M$. Each original end, an opposite pair, loses just one diagonal product. Again $|PP|\le |R(P)|+2<2n$. This proves the first assertion of Theorem H, for either parity.

### 7.5. Exclusion of the centre

Let $P$ be antipode-free. For $X\subseteq P$ write
$$
 L(X)=R(X)\cup\{-x^2:x\in X\}.
$$
Then $|L(X)|=m(X\cup\{0\})$. In particular $|L(X)|\ge|X|$ by injectivity of squaring on $X$, and $|L(X)|\ge |X|+1$ when $|X|\ge2$ by general position.

Suppose $|L(P)|<2|P|$. The fan estimate with $L(A),L(B)$ replacing the two end sets gives
$$
 |L(A)|+|L(B)|+c+1\le2a+2b.
$$
Apply Kneser's theorem to $AB$ with the same notation as in Section 7.3. Now
$$
 h\ge d_A+d_B+(|L(A)|-a)+(|L(B)|-b)+1. \tag{7.6}
$$
If $h$ is even then both $AH,BH$ are centrally symmetric. Antipode-freeness forces $d_A,d_B\ge h/2$, impossible. So $h$ is odd. No two opposite cosets can be occupied in $A$, as otherwise those two cosets would have at least $h$ missing points. The same applies to $B$.

Fix $x\in A$. The radial products $-z^2$ for $z\in A\cap xH$ are all distinct and disjoint from $x(A\setminus\{x\})$. Equality $-z^2=xy$ would put $y$ in the opposite coset. Thus
$$
 |L(A)|\ge a-1+h-d_A,\qquad |L(B)|\ge b-1+h-d_B.
$$
Equation (7.6) gives $h=1$ and then $|L(A)|=a$, $|L(B)|=b$. Hence both ends are singletons, say $A=\{x\}$ and $B=\{y\}$.

The fan together with $-x^2,-y^2$ already has $2|P|-1$ members, exhausting $L(P)$. This is an exact fan for $R(P)$, so Section 7.2 applies. Take $u$ in the first interior fibre and use the step $r=u/x$ from that argument. With at least three interior phases the phase of $-u^2$ lies strictly between the initial and central phases of the fan. Consequently $-u^2\in xM$ and $-ur\in M$. The advancement argument gives $ur\in M$, a contradiction. This completes Theorem H.

### 7.6. Counting and transfer to the open conics

For either the cut or the full-interior shape the restricted product set contains all layers $a^2g^jH_h$ for $1\le j\le2k+1$. In a cut the deletion inequality implies that any two distinct occupied layers have combined size greater than $h$, so their products give a full layer. In the full-interior case every middle exponent uses two distinct indices, at least one interior. The two end exponents receive products only from the respective end fibres. Hence
$$
 n=(k+1)h+|A|-\ell,\qquad
 m=(2k+1)h+|R(A)|+|R(C)|.
$$
These are equivalent to (7.2) once $s=2n-m$ is fixed.

The field identity for five circle points in Section 2 puts all point ratios in one field $K+i uK$ with $u^2\in K$. For a cut there are consecutive full layers of ordinary products, and for the full-interior case there are two consecutive full point layers. Taking ratios gives (7.1). Conversely divide by $a$ and rescale the imaginary coordinate by $1/u$. Each phase fibre of any set in a $K$-frame has at most $B$ points, since its ratios generate a finite cyclic group whose primitive generator has real part in $K$. Thus $n>4B$ forces five phases.

For the two real open conics we use an exact finite character transfer. The labels for the parabola $(x,x^2)$ are the sums $x+y$, and those for the hyperbola $(x,1/x)$ are the products $xy$ after an invertible change of projective direction coordinate. Use
$$
 x\mapsto \exp(2\pi i t x),\qquad
 x\mapsto \operatorname{sgn}(x)\exp(2\pi i t\log |x|)
$$
respectively. In the second formula $x\ne0$. For a hyperbola with the origin included, the extra projective labels are $-x^2$, giving precisely the extra labels of Section 7.5 in the circle model. General position rules out opposite points on the hyperbola when the centre is present. Choose $t$ outside the countable set making a nonzero difference of the real parameters, or of the logarithms of distinct absolute values, rational after multiplication by $t$. Include in that choice all the pair labels as well as the individual parameters. The images preserve both the number of points and the number of distinct restricted labels. For multiplication the only possible coincidence of phases of distinct points is between opposite points.

For $n\ge9$ points on the conic the image has at least five phases. In the centred case apply Theorem H to the $n-1\ge9$ rim points. The total number of directions is at least $2(n-1)$. For uncentred sets at $m=2n-3$, Theorem H gives a stack. Its order satisfies $h\le2$. For the full-interior shape this follows from fibre size. In a cut all $k+2$ phases are occupied and $n>(k+1)h$ by the cut inequality. Combining this with $n\le2(k+2)$ and $k+2\ge5$ gives $h\le2$. Then $2\ell<|A|\le2$ forces $\ell=0$.

For $h=1$ there is a single progression. For $h=2$ the end sizes sum to three by (7.2). Reversing if necessary gives all opposite pairs except for one point missing at the initial index. The parabolic image has no opposite pair. In either case select one progression $ag^j$ and lift the equalities of products for indices $(j+1,0)$ and $(j,1)$. Injectivity on the chosen pair labels gives an arithmetic progression in real addition or a geometric progression in real multiplication. The optional opposite points lift to the negatives in the hyperbolic case.

The parabolic count is immediate from the index sums. For the hyperbola the four consecutive projective labels $\alpha^2\beta^j$, $1\le j\le4$, recover $2+\beta+\beta^{-1}$ by their cross ratio, using the convention of Section 2. Conversely $v_{j+2}=(\beta+\beta^{-1})v_{j+1}-v_j$ realizes all coordinates in the basis $v_0,v_1$. For a single run the products have exponents $1,\ldots,2k-3$, and the additional negative products for the run missing one point have exponents $1,\ldots,2k-2$. As $|\beta|\ne1$, both lists have the asserted cardinalities.

On a parabola the rows of the two extreme parameters already give $2n-3$ distinct sums. On the hyperbola a single sign gives the same bound by taking logarithms of absolute values. With both signs occurring $a,b$ times, the mixed products have at least $a+b-1$ values by the extreme-row argument, and the larger class contributes at least $2\max(a,b)-3$ of the opposite sign. This gives $m\ge2n-4$, with equality possible only for even $n$.

For $s=4$ on the hyperbola we may alternatively derive the shape directly from Theorem H. Each of the two phases at the ends of a stack of order two must then have two members, and all other layers are full, since the field-free version of (7.2) and the same size bounds apply. An order-one stack would give $s=3$. Thus the finite character transfer forces central symmetry. The signs recover opposites and a single choice of representatives. Here is a second argument identifying the progression once symmetry is known. Let $X$ be the set of positive first coordinates and write $k=|X|$, so $n=2k$. Negative reciprocal slopes are products of first coordinates. Within the positive branch at least $2k-3$ distinct products occur. Across branches all negatives of $X^2$ occur, so $|X^2|\le2k-1$.

The logarithms have a sumset of size at most $2k-1$. For an ordered real set of $k$ elements the rows of its smallest and largest summands already contain $2k-1$ distinct sums. Equality forces an arithmetic progression by considering the row of the second smallest summand. Thus $X=\{\alpha\beta^i:0\le i<k\}$ with $\alpha>0,\beta>1$. The factor $\alpha$ is removed by a diagonal affine change.

Conversely these signed runs have $2k-1$ products across branches and $2k-3$ within branches, with opposite signs. Four successive cross-branch labels have cross ratio $2+\beta+\beta^{-1}$, which proves the trace condition. The points $v_i=(\alpha\beta^i,(\alpha\beta^i)^{-1})$ satisfy
$$
 v_{i+2}=(\beta+\beta^{-1})v_{i+1}-v_i.
$$
In the basis $v_0,v_1$ all coordinates lie in the trace field, proving sufficiency.

### 7.7. Conclusion in the plane

The project's absolute linear-budget reduction puts every sufficiently large sample with $m\le2n$ on an ellipse, a parabola, a hyperbola, one of the central conics with its centre, or a large polygon with outlying points. In the last case the admissible order is at least $n-3$. An elliptic rim with its centre is excluded by Section 7.5 because the rim still has more than $4B$ points. A hyperbolic rim with its centre has the same lower bound by Section 7.6. Both centred bounds count at least $2n-2$ directions for a set of $n$ points. A parabola permits at most three savings, and a hyperbola at most four. This proves Theorem G.

## 8. A sharper list at exactly three savings

### 8.1. A single cyclic end or a saturated square

**Theorem I.** For $P$ on the unit circle occupying at least five phases and $K$ any real subfield, the conditions $P$ admits a $K$-frame and $|R(P)|=2|P|-3$ are equivalent to the following list, subject in each case to the common field condition (7.1). In every stack write $A$ for the first layer retained and $\ell$ for the number of omissions outside that layer.

* **Small orders.** Use the table in Section 8.2.
* **One end.** Take any $h\ge5$ with at least two interior layers. All layers except the first are full. In the first keep any nonempty subset $A$ satisfying $|R(A)|=2|A|-3$.
* **Deletions beyond the first layer.** Use a stack with at least two layers, with $\ell>0$ and
  $$
    |AA|+2\ell+3=2|A|. \tag{8.1}
  $$
  This equality already implies the cut inequality. The entire product set is saturated, $PP=R(P)$.

Descriptions can overlap. In the last row the position of the $\ell$ omissions beyond the first layer is immaterial. In the middle row, writing the first layer as $aH_h$, the equation is a finite problem in $\mathbb Z/h\mathbb Z$.

For fields of order bound $B$, use this list in the elliptic branch of the global classification for $n\ge N$, $n>4B+1$. The other two conics retain exactly the descriptions in Theorem G.

### 8.2. Small orders

Use the following rows in either orientation, with at least two complete interior layers. Every retained subset of the indicated size works, subject to the single extra condition shown.

| Order $h$ | End populations | Additional restriction |
| --- | --- | --- |
| $1$ | $(1,1)$ | None |
| $2$ | $(1,2)$ | None |
| $3$ | $(2,2),(2,3),(3,3)$ | None |
| $4$ | $(2,4),(3,4)$ | None |
| $6$ | $(2,6),(3,6),(4,6)$ | In the $(4,6)$ case the two missing vertices must be adjacent |

### 8.3. Proof

Let $A,C$ be the retained end sets of sizes $a,b$ and restricted product counts $p,q$. Let $\delta=\ell+b-h$ be the number of omissions strictly between the ends. Equation (7.2) reads
$$
 (2a-p)+(2b-q)=h+3+2\delta. \tag{8.2}
$$
For a nonempty subset of a layer of order $h$, size $v$ and restricted count $r$, one has $v\le h$. For $v=1,2,3$ the counts are $0,1,3$. In general $r\ge v$ when $v\ge3$, and $r=h$ if $2v>h+2$, by the representation count in the whole coset.

For clarity, the possible values of $2v-r$ in increasing order of $v=1,\ldots,h$ are shown below. In the six-vertex case the fourth entry depends on the two omissions.

| $h$ | Values of $2v-r$ |
| --- | --- |
| $1$ | $2$ |
| $2$ | $2,3$ |
| $3$ | $2,3,3$ |
| $4$ | $2,3,3,4$ |
| $6$ | $2,3,3,\{2,3,4\},4,6$ |

For $h=1,2,3,4,6$, substitution in (8.2) forces $\delta=0$ and gives exactly the table in Section 8.2, except for the need to interpret $r=5$ when $h=6$, $v=4$. Identify the layer with $\mathbb Z/6\mathbb Z$. Rotate and reverse so the deleted pair is $0,j$ with $j=1,2,3$. The retained sets have restricted sumsets of sizes $5,6,4$ respectively. Thus the deleted pair must be adjacent. This proves the small-order assertion, since Theorem H supplies the stack, all middle product layers, and the converse count.

Now assume $h\ge5$. The preceding bounds imply $2v-r\le h$, with equality only for $v=h$. The value $h-1$ is impossible. Indeed $v\le2$ gives at most three. Otherwise $2v-r\le v$, and for $v=h-1$ the strict density condition gives $r=h$ and hence $2v-r=h-2$.

If $2a-p\le4$, (8.2) forces $2b-q\ge h-1$, hence $b=h$. It follows that $\delta=0$ and $2a-p=3$. This gives the single critical end. Reverse the stack if the other endpoint has the small saving.

If both end savings are at least five, neither end misses a diagonal product. All interior products already lie in full direction layers. Consequently $PP=R(P)$. Apply Section 5.1 to get a cut, possibly in a new orientation or order. For a cut one has
$$
 |PP|=(2t-2)h+|AA|,\qquad |P|=(t-1)h+a-\ell,
$$
where $t$ is the total number of layers. Substitution gives (8.1). If $\ell=0$, the last layer is full and the endpoint formula gives either the small-order case or the one-end case above.

For sufficiency in the last row, (8.1) and $|AA|\ge a$ imply $2\ell+3\le a\le h$. The last layer has size at least $h-\ell$, so its restricted products fill the layer. At the initial end $p\le|AA|\le2a-5$, forcing $R(A)=AA$. The cut criterion gives full middle layers, so every product occurs off the diagonal and (8.1) gives exactly $2n-3$. Sufficiency for the one-end row is immediate from the full-interior count.

## 9. All lattice minimizers

**Theorem J (integer spectrum and minimizers).** For $\mathbb Q$ the only orders are $4$ and $6$. For all $n\ge N$ the rational-frame, rational-coordinate and integer-coordinate spectra coincide. They consist of the complete upper interval, together with $2n-4$ when $2\mid n$ or $6\mid n+1$, and $2n-6$ when $6\mid n$. All counts have integral elliptic witnesses. The minimum is
$$
  \begin{cases}
  2n-6 & n\equiv 0\pmod 6,\\
  2n-4 & n\equiv 2,4,5\pmod 6,\\
  2n-3 & n\equiv 1,3\pmod 6.
  \end{cases}
$$
Every rational-frame configuration with at most $2n-5$ directions is a full hexagonal stack as in Section 6, with $g\in\mathbb Q(\sqrt{-3})$. Conversely every such affine class has a lattice representative by clearing the two coordinates of the finite sample.

The same numerical spectrum holds for every real subfield with no admissible order above six. Under this hypothesis the following lists give every minimizing affine class, and indeed all equality configurations at each of $s=3,4,6$. Keep only entries of the required size. For $K=\mathbb Q$ these lists also give every lattice minimizer up to affine equivalence, since every rational-frame sample admits a lattice representative by the argument of Section 2.

### 9.1. The lists

The elliptic entries use an infinite-order unit step $g$ satisfying the following tests.

| Order | Test |
| --- | --- |
| $1,2$ | $\operatorname{Re}g\in K$ |
| $3,6$ | $g\in K+i\sqrt3 K$ |
| $4$ | $g\in K+iK$ |

For $h=1,2$ the real part of $g$ suffices in (7.1), taking $u=\operatorname{Im}g\ne0$. For $h=3,4,6$ a primitive root already fixes $u$ up to multiplication by a nonzero element of $K$. The order $5$ would allow $10$ by negating a primitive fifth root.

**Six savings.** A full hexagonal stack is the only possibility. This count minimizes when $6\mid n$.

**Four savings.** Take a full stack of order $2$ or $4$. Alternatively take an order-$6$ stack and remove one vertex anywhere, or remove two opposite vertices in the first or last layer. The only further possibility is a hyperbolic run with both signs at every index as in Theorem G. The four-saving rows minimize when $n\equiv2,4,5\pmod6$. In residue $5$ only a hexagonal stack with one omission is possible.

**Three savings.** Use the table in Section 8.2, a parabola progression, a single hyperbolic run or a hyperbolic run with opposite pairs except for a single missing point at one end. Impose the trace condition of Theorem G. This list works for either parity. It describes the minimum at $n\equiv1,3\pmod6$.

### 9.2. Proof

Theorem A with $t=4,6$ gives the counts. Explicitly, $E(n,4,s)$ with $s\ge4$ requires $4\mid n$ and $s=4$. At $t=6$ the savings beyond three are $4$ at $6\mid n+1$ and $6$ at $6\mid n$. The test $E(n,6,2)$ requires $6\mid n+2$ and adds no further count. Even $n$ always allows $s=4$. All these counts have integer elliptic witnesses by Sections 2 and 3. In the small-order table for three savings the final two alternatives of Theorem I cannot create further elliptic forms. Indeed applying the direct endpoint calculation of Section 8.3 to Theorem G already forces that table. Theorem F gives the full stack for six savings. It remains to justify the elliptic four-saving list.

When $B=6$, the possibilities for $h$ are $1,2,3,4,6$. An admissible odd order five would also give order ten by negating a primitive root. For any endpoint having $a$ points of an $h$-gon, the restricted product count is zero for $a=1$, one for $a=2$, at least $a$ for $a\ge3$, and $h$ as soon as $2a>h+2$. The last assertion follows by counting the at most two diagonal solutions of a given product.

For $s=4$, Lemma 3.1 always gives $|P^2|<2n$ for the normalized circle set. We may therefore use a cut as soon as there are two phases. For $n\ge7$ the bound of six gives this condition. The proof of (7.2) for a cut needs only two layers. Use the numerical table in Section 8.3 with $(2a-p)+(2b-q)=h+4+2\delta$, as follows from (7.2). For $h\le4$ only $h=2,4$ with both ends full attain the required sum. For $h=6$ we need $10$ or $12$. The first requires scores $4,6$ and the second two sixes with one interior omission. This leaves exactly the following possibilities.

* For $h=2,4$ the stack is full.
* For $h=6$ a single omission at any position works.
* For $h=6$ and two omissions, both must belong to one end layer, and the four remaining vertices there must have exactly four distinct restricted products.

For four distinct nonzero complex numbers, at most four restricted products force two opposite pairs. In fact the six pair products can collide only for disjoint pairs, so at least two of the three possible pairings give equalities. Multiplying these equalities and cancelling shows that two of the points have equal squares. Their negatives are then forced, and the other pair is opposite as well. Conversely two opposite pairs give four products. In a hexagon the omitted pair is therefore opposite. Every listed configuration admits a cut and satisfies (7.2).

## 10. The inverse theorem through $2n$

The descriptions of minimizers above use the extra structure imposed by a saving of three or more. There is a different way to treat all nonnegative savings at once. It gives a finite test even at $m=2n$. In this section $k$ is the **last** index, so a complete progression has $k+1$ layers. The parameter $B$ is again an upper bound on all admissible orders over $K$.

### 10.1. A test on at most seven layers at each end

Fix $h\ge1$ and $k\ge1$. Select any subset
$$
 M\subseteq\{0,\ldots,k\}\times H_h,\qquad |M|=n,\qquad D=(k+1)h-n.
$$
Call $(i,z)$ an address. The two coordinates specify a layer and a point in that layer. Use one of the following maps on the selected addresses.

| Conic | Point at $(i,z)$ | Conditions |
| --- | --- | --- |
| Ellipse | $ag^i z$ | $\lvert a\rvert=\lvert g\rvert=1$, $g$ of infinite order, and $\{g\}\cup H_h\subset K+i uK$ for a real $u\ne0$ with $u^2\in K$ |
| Parabola | $(x,x^2)$ with $x=\alpha+i\delta$ | $h=1$, $\alpha,\delta\in\mathbb R$, $\delta\ne0$ |
| Hyperbola | $(x,1/x)$ with $x=z\alpha\beta^i$ | $h\in\{1,2\}$, $\alpha,\beta\in\mathbb R$, $\alpha\beta\ne0$, $\beta^2\ne1$, $\beta+\beta^{-1}\in K$ |

Here and below the index $i$ in a real progression is an integer. The $i$ in the quadratic field denotes the imaginary unit. In every row $h\le B$, and in the last row $H_2=\{1,-1\}$.

For two distinct addresses the formal label is
$$
 (i,z)\circ(j,w)=(i+j,zw).
$$
Write $\mathcal R(U)$ for the set of these labels from a subset $U$ of the addresses. Given a proposed saving $s\ge0$, determine the depth $L$ from the table.

| Order | $s=0$ | $s=1$ | $s=2$ | $s\ge3$ |
| --- | ---: | ---: | ---: | ---: |
| $h=1$ | 7 | 5 | 3 | 1 |
| $h=2$ | 5 | 3 | 3 | 1 |
| $h\ge3$ | 3 | 3 | 3 | 1 |

Let $U$ consist of those $(i,z)\in M$ with $i<L$ or $i>k-L$. Count only the labels at the outside exponents,
$$
 E=\#\{(e,v)\in\mathcal R(U):e<L\text{ or }e>2k-L\}.
$$
The test is
$$
 k\ge L,\qquad D+s\le h+2,\qquad
 E+\big(2(k-L)+1\big)h+s=2n. \tag{10.1}
$$

**Theorem K.** There is an absolute $N$ such that, for every $n\ge N$ with $n\ge3B+19$, every real subfield $K$ as above, and every integer $s\ge0$, the following are equivalent.

* The $n$-point set $P$ is in general position, admits a $K$-frame and has $2n-s$ directions.
* After an invertible real affine change, $P$ is the set of points in one row of the first table for a selection $M$ passing (10.1).

The reverse implication holds for every size. Thus (10.1) tests all three conics by the same computation. Once $h,k,n$ and the two end selections are fixed, moving any omissions among the remaining layers leaves the answer unchanged. In particular at $s=2$ there are at most $h$ omissions and only the first and last three layers matter. No direction from the central part needs to be explicitly computed.

One may take $B=B_K$ over a specified number field or $B=B_d$ simultaneously over the real fields of degree at most $d$. With $K=\mathbb Q$ and $B=6$ this is a description of every affine class admitting a lattice realization with $m\le2n$. The test is finite on the discrete selections. Real step parameters subject to the stated field conditions are allowed.

### 10.2. A finite theorem on the circle

The principal input allows up to approximately $5n/2$ labels when no phase is large. Fix an additive phase map $\phi$ as in Section 7.2. For a circle set $X$ of size $n$ put
$$
 m=|R(X)|,\qquad \mathcal Q(X)=\{xy/(zt):x,y,z,t\in X\}.
$$
All repetitions are allowed in $\mathcal Q(X)$.

**Theorem L.** Suppose $X$ occupies at least two phases. Write $b$ for the number of points where $\phi$ attains its maximum on $X$. If
$$
 2m+3b+14\le5n, \tag{10.2}
$$
there are $a\in X$, an infinite-order unit $g$, and integers $h,k\ge1$ such that
$$
 X\subseteq\bigcup_{i=0}^k ag^iH_h,\quad
 X\cap ag^kH_h\ne\varnothing,\quad
 \{g\}\cup H_h\subseteq\mathcal Q(X),\qquad kh+n\le m+2. \tag{10.3}
$$
If $X$ has no antipodal pair, the direction count $m_0$ after adjoining the centre always satisfies
$$
 5n<2m_0+3b+14. \tag{10.4}
$$
In particular both assertions hold with $b$ replaced by any common upper bound for the fibre sizes. This version also allows a single fibre, since then $m\ge n$ for $n\ge3$ and the radial directions alone give $m_0\ge n$. For smaller sizes (10.2) fails automatically.

The quotient in the proof plays the role of reduction modulo the diameter for an integer set. The integer argument is in [Lev, *Restricted Set Addition in Groups I*, Corollary 2 and the following discussion](https://math.haifa.ac.il/seva/Papers/rsa1.pdf#page=6). For integers, [Theorem 1 of that paper](https://math.haifa.ac.il/seva/Papers/rsa1.pdf#page=2) gives a stronger numerical range than (10.2) for the order-one case. In our setting there can be several points at each extreme, the quotient may have more than one cyclic factor, and the actual step and the finite group must be recovered in the original field.

**Proof.** Divide by a point $a$ in the bottom phase. Use $X$ for the resulting normalized set. Its phases belong to $[0,T]$, where $T>0$. Take $c\in X$ with $\phi(c)=T$, so that $1,c\in X$. The normalization preserves all the counts and $\mathcal Q(X)$. Let
$$
 \pi:\mathbb C^\times\longrightarrow\mathbb C^\times/\langle c\rangle,\qquad
 U=\pi(X),\quad V=\pi(R(X)),\quad u=|U|,\quad v=|V|.
$$
Two points with the same image have quotient $c^j$. Their phase difference is $jT$, so $\pi$ is injective on the unit points having phases in $[0,T)$. Consequently
$$
 u\ge n-b,\qquad v\le m-n+2. \tag{10.5}
$$
For the second bound remove $X\setminus\{1,c\}$ from $R(X)$. All $n-2$ removed elements occur as products with $1$. Every removed $x$ still has the representative $cx$ unless this too was removed. In that event $cx\in X\setminus\{1,c\}$, so $c^2x\in R(X)$ and its phase is at least $2T$. This representative survives. This proves the simultaneous loss of $n-2$ elements even when several points occur at each end.

Now (10.2) gives $2v+10\le3u$. Every product of distinct elements of $U$ belongs to $V$. For $x,y\in U$ the sets $xU,yU$ are both contained in $V\cup\{x^2,y^2\}$. Thus for every $r=x/y$ in $H=U/U$,
$$
 |U\cap rU|=|xU\cap yU|\ge2u-v-2\ge(u+6)/2. \tag{10.6}
$$
It follows that $H$ is a subgroup. Indeed for $r,t\in H$ the two subsets $U\cap r^{-1}U$ and $U\cap tU$ of $U$ intersect. A point $r^{-1}x=ty$ in their intersection gives $rt=x/y\in H$. Inverses are automatic. Since $1\in U$, we have $U\subseteq H$.

Summing (10.6) over $H$ counts the $u^2$ ordered quotients, so
$$
 |H|(u+6)\le2u^2,\qquad |H|+4<2u.
$$
For the strict inequality use $u\ge4$. Every $p\in H$ therefore has more than four ordered representations $p=xy$ in $U$, by intersecting $U$ with $p/U$ inside $H$. At most four representations are diagonal. To see this, compare any two solutions of $x^2=p$ in the quotient. Their ratio has a lift $z$ with $z^2=c^j$. If $d^2=c$ then $z=\pm d^j$, giving at most four classes modulo $\langle c\rangle$. Thus $H\subseteq V$. The inclusion $V\subseteq H$ follows from $U\subseteq H$. In particular
$$
 H=V,\qquad |H|\le m-n+2. \tag{10.7}
$$

We next recover a step in the original circle. Every unit $x$ with $0\le\phi(x)<T$ and $\pi(x)\in H$ lies in $\mathcal Q(X)$. Indeed, by (10.7) some $y\in R(X)$ satisfies $y/x=c^j$. Comparing the phase intervals $[0,T)$ and $[0,2T]$ gives $j\in\{0,1,2\}$. Each of $1,c,c^2$ is an ordinary product of points of $X$. This proves the claim.

All phase-zero lifts of $H$ on the circle form a finite subgroup by the preceding claim. Write it as $H_h$. Among unit lifts of $H$ with strictly positive phase at most $T$ choose $g$ of smallest phase. Such lifts exist because $c$ is one, and all lie in the finite set $\mathcal Q(X)$ except possibly at phase $T$. At phase $T$ we may restrict the choice to $c$ itself, which also lies in $\mathcal Q(X)$. For a unit lift $x$ with $0\le\phi(x)\le T$, put $i=\lfloor\phi(x)/\phi(g)\rfloor$. Then $x/g^i$ lifts $H$ with phase in $[0,\phi(g))$. By minimality the phase vanishes, so $x\in g^iH_h$. Applying this to $c$ gives $T=k\phi(g)$ for $k\ge1$. All $kh$ points of the first $k$ complete layers project injectively into $H$ by the half-open strip argument. Equation (10.7) gives $kh+n\le m+2$. Restoring the factor $a$ proves (10.3).

For (10.4), suppose $2m_0+3b+14\le5n$. Since $m\le m_0$ the quotient argument applies. If $\pi(-1)\in H$, the images of the $n-b$ points of $X$ below phase $T$ and of their negatives are disjoint inside $H$. This uses the absence of antipodes and injectivity on the half-open strip. Therefore $2(n-b)\le|H|\le m_0-n+2$, which contradicts the assumed inequality since $b\le n$. If $\pi(-1)\notin H$, none of the radial labels $-x^2$ belongs to $R(X)$, by projecting and dividing by $\pi(x)^2$. All $n$ are distinct. Thus $m_0=m+n$, while $m\ge n+|H|-2\ge2n-b-2$ by (10.5) and (10.7). This too is impossible. $\square$

A useful intrinsic feature of (10.3) follows immediately. Let $\Gamma$ be the subgroup generated by $X/X$. The inclusion of all the step and root data in $\mathcal Q(X)$ and the containing stack give
$$
 \Gamma=\langle g\rangle H_h.
$$
In particular $H_h$ is exactly the torsion subgroup of $\Gamma$. The end-to-end span is $k$ in the infinite cyclic quotient, determined up to reversal. For $n\ge5$ and a $K$-frame, Section 2 puts all of $\mathcal Q(X)$ in one field $K+i uK$. This proves the field condition in Theorem K and gives $h\le B$. The number of missing points in the complete stack satisfies
$$
 D=(k+1)h-n\le m-2n+h+2. \tag{10.8}
$$

### 10.3. Short progressions on the open conics

**Proposition 10.1.** Let $P$ have $n$ points on one of the following conics and $m$ directions.

1. On $(x,x^2)$, if $2m+17\le5n$, the first coordinates lie in $\alpha+i\delta$, $0\le i\le k$, where $\delta\ne0$ and $k+n\le m+2$.
2. On $(x,1/x)$, if $2m+20\le5n$, they lie in $z\alpha\beta^i$, $0\le i\le k$, $z\in H_h$, where $h=1$ or $2$, $\alpha\beta\ne0$, $\beta^2\ne1$ and $kh+n\le m+2$. For this progression $P$ admits a $K$-frame if and only if $\beta+\beta^{-1}\in K$.
3. If $n$ hyperbolic points and the centre together are in general position and determine $m_0$ directions, then $5n<2m_0+20$.

In the first two conclusions both extreme indices are occupied.

**Proof.** Write $S$ for the first coordinates. Use the characters $f$ of Section 7.6. Besides the points and their pair labels, this time include an enlarged finite test set in the choice of $f$. For addition the extra test values are
$$
 \alpha+i\delta,\qquad
 \alpha\in S,\quad\delta\in(S+S)-(S+S),\quad 0\le i\le m+2.
$$
For multiplication use
$$
 \alpha\beta^i,\qquad
 \alpha\in S,\quad\beta\in S^2/S^2,\quad 0\le i\le m+2.
$$
These are finite lists known before choosing the character. In the additive case require that distinct test values have distinct phases under $f$. In the multiplicative case require the same for distinct absolute values. This is possible by avoiding countably many choices as before. Since $f(-x)=-f(x)$ for the multiplicative character, equality of the images then forces equality of the test values, including signs.

For $X=f(S)$ we have $|X|=n$ and $|R(X)|=m$. The phase fibres have size at most one for addition and two for multiplication. Thus (10.2) holds, with $3b+14$ replaced by $17$ or $20$ respectively. Write $h'$ for the layer size obtained in (10.3). Its step $g$ belongs to $\mathcal Q(X)$, so $g=f(\delta)$ for one of the listed differences, or $g=f(\beta)$ for one of the listed ratios. Since $g$ has infinite order, $\delta\ne0$ or $\beta^2\ne1$ respectively. Select the initial point $a=f(\alpha)$ given by (10.3). All necessary indices satisfy $i\le k\le m+2$.

In the additive case $f(x)\in ag^iH_{h'}$ implies equality of the phases of $f(x)$ and $f(\alpha+i\delta)$. Our choice of tests gives $x=\alpha+i\delta$. We have $k+n\le kh'+n\le m+2$. For multiplication the same argument gives $x=\pm\alpha\beta^i$. When $h'=1$ the images are actually equal, forcing the positive choice in this expression. Hence $h=\min(h',2)$ works and $kh+n\le m+2$. The incidences at both extreme indices lift in the same way.

For the trace, let $A$ be the larger of the two subsets of $\{0,\ldots,k\}$ supporting the progressions with initial values $\alpha$ and $-\alpha$. When $h=1$ take just the first subset. Write $\gamma$ for the selected initial value. Then $n\le h|A|$ and
$$
 2kh+16\le3n,\qquad 2k+8\le3|A|.
$$
The latter inequality uses $h\le2$. For each $j=0,1,2,3$, both $A$ and $(k+j)-A$ lie in $[0,k+j]$. Their intersection has size at least $2|A|-(k+j+1)>1$. At most one index could equal its partner. Consequently the four distinct labels $\gamma^2\beta^{k+j}$ occur as genuine hyperbolic products. Their cross ratio in the order of increasing $j$ gives $2+\beta+\beta^{-1}\in K$. The recurrence in Section 7.6 proves the converse even for an arbitrary subset of the signed progression.

Finally the hyperbolic centre contributes the extra labels $-x^2$. The character maps them to $-f(x)^2$ and the ordinary labels to $R(X)$. Absence of opposite points is preserved by the pair and point tests. Therefore $m_0$ is at least the size of the union on the circle, and (10.4) gives the claimed bound. $\square$

### 10.4. Why only the ends matter

We first check the labels in the three charts of Section 10.1. For an ellipse in circle coordinates, the direction code corresponding to $(e,v)$ is $-a^2g^ev$. The infinite order of $g$ makes this encoding injective. For the parabola the slope is $2\alpha+e\delta$. For the hyperbola the negative reciprocal slope is $v\alpha^2\beta^e$. Distinct exponents in the latter formula give distinct absolute values. Each chart is also injective on the point addresses, by the same tests. It follows that
$$
 m=|\mathcal R(M)|. \tag{10.9}
$$

The following purely finite fact accounts for the end test. Let $r\ge1$, $L=2r-1$, $k\ge L$ and $D<rh$. For every exponent $L\le e\le2k-L$ and every $v\in H_h$, the formal label $(e,v)$ occurs. Indeed, put $b=\max(0,e-k)$. For each $j=0,\ldots,r-1$ and each $z\in H_h$, consider the pair
$$
 (b+j,z),\qquad (e-b-j,v/z).
$$
The first index lies strictly below $e/2$ and the second strictly above it. Both are in $[0,k]$. These $rh$ pairs are disjoint, since on each side both the index and root identify their source. Fewer than $rh$ omissions leave at least one pair intact. This argument avoids all diagonal representations.

Every label of exponent $e<L$ uses two indices below $L$, and every label with $e>2k-L$ uses two indices above $k-L$. Thus the remaining labels are exactly those counted by $E$, and
$$
 |\mathcal R(M)|=E+\big(2(k-L)+1\big)h. \tag{10.10}
$$
For the depth table in Section 10.1, $r=(L+1)/2$ is the smallest positive integer satisfying $rh>h+2-s$. Therefore $D+s\le h+2$ implies $D<rh$.

### 10.5. Proof of Theorem K

Apply the general-position reduction of Section 3.1 with $m\le2n$. The outlying-polygon alternative would give $n\le B+3$, which is impossible. An ellipse with its centre has $n-1$ rim points. A $K$-frame on the whole set gives one on the rim, so all elliptic phase fibres there have size at most $B$. General position rules out opposite points. Formula (10.4) yields
$$
 5(n-1)<2m+3B+14\le4n+3B+14,
$$
contradicting $n\ge3B+19$. A hyperbola with its centre similarly gives $5(n-1)<4n+20$, again impossible since $B\ge6$.

On an ellipse use (10.2)–(10.3), since $2m+3B+14\le5n$. On the open conics apply Proposition 10.1. In each case the field conditions hold, and $kh+n\le m+2$ gives $D+s\le h+2$. The complete progression has $(k+1)h\ge n\ge3B+19$, so $k\ge3$. For $h=1,2$ this also gives $k\ge7$ since $B\ge6$. Thus $k\ge L$ in every row. Equations (10.9) and (10.10) prove (10.1).

Conversely every selected set is in general position because it lies on a nonsingular conic. For the circle use the field chart of Section 2 and divide by $a$. For the parabola take the affine change
$$
 (x,y)\longmapsto\left((x-\alpha)/\delta,\,
       (y-2\alpha x+\alpha^2)/\delta^2\right)
$$
to get integer points $(i,i^2)$. For the hyperbola apply the recurrence as in Proposition 10.1. Equations (10.9)–(10.10) and (10.1) give $m=2n-s$. This proves Theorem K. The versions for a fixed number field and a degree budget follow from their respective bounds on admissible orders. The lattice version follows by clearing denominators as in Section 2. $\square$

### 10.6. Examples at the last three counts

These examples illustrate why the pattern of the last few omissions can matter. They also show how the test ignores the actual positions of other omissions. Use $h=1$ and $k\ge20$ on a parabola, with both extreme indices retained.

* With only index $1$ missing, $n=k$. The restricted sums fill $[2,2k-1]$, giving $m=2n-2$.
* With a single missing index in $[3,k-3]$, again $n=k$. This time the restricted sums fill $[1,2k-1]$, so $m=2n-1$.
* With indices $1$ and $j$ missing, $7\le j\le k-7$, we have $n=k-1$. The restricted sums fill $[2,2k-1]$, so $m=2n$.

For the first two examples the disjoint-pair count with $r=2$ fills every exponent from $3$ through $2k-3$. Checking sums $1,2,2k-2,2k-1$ suffices. For the last example take $r=3$, then check the exponents within four of either end. The same three lists also give elliptic or hyperbolic examples by choosing an allowed infinite-order step in the relevant chart.

## 11. Inverse theorem over arbitrary real subfields

The preceding test assumed a bound on the cyclotomic orders available in the field. We now remove that assumption. There are two new issues. Several large fibres may leave too few classes in the quotient in Theorem L. At the other extreme, the ratios may all have finite order, with that order much larger than the sample. A second argument handles this case by opening a short arc in a character of the cyclic group. It is important here to bring both the step and the layer group back to the original circle.

### 11.1. The four families

Use $R(X)=\{xy:x,y\in X,\ x\ne y\}$, $L(X)=R(X)\cup\{-x^2:x\in X\}$ and $\mathcal Q(X)=XX/(XX)$ for sets on the unit circle. Recall from Section 2 that
$$
 D_u(K)=K+\mathrm i uK,\qquad u\in\mathbb R\setminus\{0\},\qquad u^2\in K
$$
is a field. In conditions involving $D_u(K)$ a single $u$ must work for all the indicated elements.

**Theorem M (uniform inverse theorem).** There are absolute constants $C,N$ with the following property. Let $K$ be any real subfield, $n\ge N$ and $s\ge0$ an integer. An $n$-point set in the real plane is in general position, admits a $K$-frame and has exactly $2n-s$ directions if and only if some invertible real affine image belongs to at least one of the four families below. The families can overlap.

**1. A subset of a regular polygon, with or without its centre.** Take $A\subseteq H_t$ for an admissible order $t\le C|A|$. Use one of the two tests
$$
\begin{array}{c|l}
 \text{set} & \text{conditions}\\ \hline
 A & |R(A)|+s=2|A|\\
 A\cup\{0\} & A\cap(-A)=\varnothing,\qquad |L(A)|+s=2(|A|+1).
\end{array}
$$
These are finite tests in $H_t$ for the first row and $H_{2t}$ for the second. The linear bound on $t$ makes the range of cyclic tests independent of the field. It does not bound the number of possible subsets by a polynomial.

**2. Three complete cosets.** Here $s=0$ and $n=3h$ with $h\ge3$. Take
$$
 X=aH_h\ \cup\ bH_h\ \cup\ cH_h,\qquad |a|=|b|=|c|=1.
$$
The six cosets with representatives $a^2,ab,ac,b^2,bc,c^2$ must be distinct. Require $\Re(x/y)\in K$ for all $x,y\in X$. This is equivalent to $\{b/a,c/a\}\cup H_h\subseteq D_u(K)$ for some $u$.

**3. A proper progression on a conic.** Use the three rows of Section 10.1, with the following changes. In the elliptic row the step may now have finite order. The condition on its order is exactly
$$
  g^i H_h\ne g^j H_h\qquad (0\le i<j\le 2k). \tag{11.1}
$$
Keep the stated quadratic field condition. For each of the three conics, if $k\ge L$ use (10.1). If $k<L$ use
$$
 D+s\le h+2,\qquad |\mathcal R(M)|+s=2n.
$$
This last case has at most seven layers. For $n\ge500$ it has at most three, since $h\le2$ would give at most fourteen points. In every case one can test the labels using only the first and last seven layers and the total number of points.

**4. A punctured regular polygon and one or two poles.** Choose $A\subseteq H_h$ with $h+2<2|A|$. Add a point $p\ne0$ with $|p|\ne1$. One may also add $-p$ if $h$ is even. Write $q=1$ or $2$ for the number of added points. Require
$$
 H_h\cup\{p\}\subseteq D_u(K).
$$
For $x\in H_h$ put
$$
 f_p(x)=\frac{x-p}{\overline{x-p}},\qquad
 \tau_p(x)=-f_p(x)/x,\qquad
 T=\{x\in H_h:\tau_p(x)\in H_h\}.
$$
The second point of intersection of the circle with the line through $x,p$ is $\tau_p(x)$, with a double contact interpreted as $x$. For each chosen pole $v$ require
$$
 x\in A,\ \tau_v(x)\in A\quad\Longrightarrow\quad \tau_v(x)=x.
$$
For two poles also require $f_{-p}(x)\ne p/\bar p$ for all $x\in A$. Put $S=A$ for one pole and $S=A\cup(-A)$ for two poles. Put $\varepsilon=1$ if $q=2$ and $p/\bar p\notin-H_h$, and $0$ otherwise. The exact numerical test is
$$
 \begin{aligned}
 (h-|A|)+(|S|-|A|)+\varepsilon+s &= |S\cap T|+2q,\\
 (h-|A|)+\varepsilon+s &\le
 \begin{cases}9&q=1,\\10&q=2.\end{cases}
 \end{aligned} \tag{11.2}
$$
The second line is a consequence of the first and the geometric conditions. The set $T$ has at most fourteen elements. Theorem N below gives the exact bound on missing vertices at each deficit, strengthening this preliminary test.

For unrestricted real sets one takes $K=\mathbb R$, and all field conditions disappear. This gives a field-free inverse theorem. Even in this case the conclusions in (11.1) and (11.2) hold without change.

### 11.2. A gap for rims with more than one phase

**Proposition 11.1.** Let $X$ consist of $n$ unit points with no antipodal pair and at least two phases. Write $m_0=|L(X)|$. Then
$$
 17n<8m_0+26. \tag{11.3}
$$
In particular if $n\ge42$ and $m_0\le2(n+1)$ the entire rim occupies a single phase.

**Proof.** For a nonempty one-phase set $A$ of $a$ points with no antipodes we claim
$$
 2|L(A)|\ge3a-2.
$$
Let $r$ be the smallest positive order for which all $x^r$ are equal on $A$. If $r$ is odd, the $a$ radial labels $-z^2$ lie in a coset disjoint from $AA$, and a fixed $x\in A$ gives $a-1$ distinct products. If $r=2t$, choose $x,y\in A$ with $x^t\ne y^t$. For each $z\in A$ at most one of $xz,yz$ is radial since all radial labels have the same $t$-th power. Discard $z=x,y$. The remaining $a-2$ points supply at least $(a-2)/2$ distinct nonradial labels by injectivity in each of the two lists.

Write $A,B$ for the bottom and top phase fibres of $X$, with sizes $a,b$, and $M$ for the intervening points. Set $c=|AB|$, $e=m_0-2n$. The five disjoint parts $L(A),AM,AB,MB,L(B)$ give
$$
 |L(A)|+|L(B)|+c\le 2(a+b)+e. \tag{11.4}
$$
We show $a+b\le4e+8$. The one-phase bound already gives $a+b\le 2e+2(a+b-c)+4$, proving the assertion if $c\ge a+b$. Otherwise let $H_h$ be the stabilizer of $AB$ and let $d_A,d_B$ count the missing points of $A,B$ in their respective $H_h$-saturations. By (3.1),
$$
 0<a+b-c\le h-d_A-d_B.
$$
An even $h$ would require $d_A,d_B\ge h/2$ by antipode-freeness. For odd $h$, $d_A,d_B<h$ and the radial estimate in Section 7.5 gives
$$
 |L(A)|\ge a-1+h-d_A,\qquad |L(B)|\ge b-1+h-d_B.
$$
Inserting these in (11.4) gives $e\ge h-2\ge a+b-c-2$. This proves $a+b\le4e+8$ in the remaining case as well.

Apply (10.4) to both $X$ and $X^{-1}$, which preserves $m_0$ and exchanges the two ends. Adding gives
$$
 10n<4m_0+3(a+b)+28\le 16m_0-24n+52,
$$
as required. $\square$

### 11.3. Large end fibres and the three-coset exception

**Proposition 11.2.** Suppose $X$ has $n\ge500$ unit points, at least two phases, and $m=|R(X)|\le2n$. Then either (10.3) holds with the stated infinite-order step or $X$ consists of the three full cosets of family 2, with $m=2n$. No field condition is needed.

**Proof.** Retain $A,B,M,a,b$ from Section 11.2 and set $u=a+b$. For $c\in B/A$ write
$$
 d(c)=|\{x\in A:cx\in B\}|.
$$
In the proof of Theorem L choose any bottom point $x_0$ for which $cx_0$ is a top point. After division by $x_0$ use the quotient by $\langle c\rangle$. Every collision among distinct points is a pair $x,cx$ at opposite ends, since the phase span is exactly $\phi(c)$. Removing just the $d(c)$ lower points involved in such pairs makes the projection injective. In (10.5) this gives $u_{\mathrm{proj}}\ge n-d(c)$. The rest of that argument proves (10.3) whenever
$$
 2m+3d(c)+14\le5n.
$$
We can therefore assume that $d(c)\ge8n/25$ for every $c\in B/A$. Indeed $d(c)>(n-14)/3$ and $n\ge500$.

Put $d=|B/A|$, let $H_h$ be its stabilizer, and write $q=d/h$. Denote by $p_A,p_B$ the numbers of occupied $H_h$-cosets at the two ends. Counting ordered quotients and using (3.1) gives
$$
 8nd\le25ab,\qquad 32d\le25u,\qquad u\le(p_A+p_B)h\le d+h.
$$
It follows that $7d\le25h$ and $q\le3$. In fact $h\ge8n/25$. Otherwise each end needs at least two cosets since $a,b\ge8n/25$. This forces $p_A=p_B=2$ and $q=3$. Every quotient $c$ then has more than $h$ representations. In each representation the denominator lies in one of the two bottom cosets, so both must occur for every $c$. Fixing either bottom coset leaves at most two choices of quotient coset, contradicting $q=3$.

Consequently $q\le2$ and $p_A+p_B\le3$, since $32d\le25n$ and $h\ge8n/25$. At least one end occupies a single coset. Every nonempty end coset contains at least $8n/25$ points. For the split end this follows by taking a quotient with the other end, which fixes the coset on the split side. If an end has two cosets, their images modulo $H_h$ cannot differ by an element of order two. Such a translation would preserve the full quotient set $B/A$ and enlarge its stabilizer.

Suppose first that $M$ is empty. If $p_A=p_B=1$, then $AB$ fills its coset since $a+b>h$. With $x\in A$, $y\in B$ take $g=y/x$ and $k=1$. Since $AB$ is full, $H_h\subseteq\mathcal Q(X)$, and the step also belongs to $\mathcal Q(X)$. The five-part count gives $m\ge(a-1)+h+(b-1)=n+h-2$.

If one end has two cosets, then $d\ge2h$ and $64h\le25n$. Every occupied coset has more than $(h+2)/2$ points. The products of distinct points within it fill the square coset, and the products between two of them fill the corresponding product coset. The two square cosets at the split end are distinct by the preceding stabilizer argument. In total the two ends contribute at least $4h$ labels internally. Further, $|AB|\ge n-h$ since the unsplit end contains at most $h$ points. Thus $2n\ge m\ge n+3h$ and $n\le3h$. Equality gives three full cosets and $m=6h$, so all six products are distinct modulo $H_h$.

Now suppose $M$ is nonempty. The five parts of the ordinary fan give
$$
 m+2\ge u+|AM|+|AB|+|MB|\ge 2u+\max(a,b). \tag{11.5}
$$
A split end would force $\max(a,b)\ge16n/25$ and $u\ge24n/25$, impossible. If $M$ met two cosets then $|AM|\ge2a$ and $|MB|\ge2b$. This too contradicts $m\le2n$ by $u\ge16n/25$. All three pieces now lie in single cosets. Equation (11.5) gives $5u\le4n+4$. Hence
$$
 8nh\le25ab\le25u^2/4\le4(n+1)^2,\qquad h\le0.51n.
$$
Both $a,b$ exceed $(h+2)/2$. Each of $a+|M|,b+|M|,a+b$ exceeds $h$, so all five fan cosets are full.

If $x^2H_h=yzH_h$ for $x\in M,y\in A,z\in B$, take $g=x/y$ and $k=2$. The step has positive phase, $AB$ again supplies $H_h\subseteq\mathcal Q(X)$ and $2h+n\le5h\le m$. Otherwise $R(M)$ is disjoint from the five parts, since the only possible coincidence is with $AB$. Here $|M|\ge(n-4)/5\ge3$, so $|R(M)|\ge|M|$ by the direction bound. It follows that
$$
 5h+|M|\le 2n\le4h+2|M|.
$$
Therefore $|M|\ge h$, all three cosets are full, and $m=6h$. $\square$

### 11.4. Opening a cyclic group of large order

We give a finite Fourier argument for the single-phase case. This is a version of the small-doubling rectification method of [Green and Ruzsa, *Sets with small sumset and rectification*](https://arxiv.org/pdf/math/0403338#page=8). In particular [Green and Ruzsa, *Freiman's theorem in an arbitrary abelian group*, Lemmas 2.2–2.5](https://arxiv.org/pdf/math/0505198#page=4) already give short cyclic projections at sufficiently low density. Here the character can have a kernel. We track that kernel because the original cyclic points must survive the subsequent lift.

**Lemma 11.3.** There is an absolute $C$ such that if $X$ is a nonempty set of $n$ unit points, $|R(X)|\le3n$, $X/X\subseteq H_t$ and $t>Cn$, then for some $0<j<t$,
$$
 \Re((x/y)^j)>0\qquad(x,y\in X). \tag{11.6}
$$

**Proof.** Put $S=X/X$. The unrestricted product has at most $4n$ elements. By the Plünnecke–Ruzsa inequalities in [Petridis, Theorem 1.2](https://arxiv.org/pdf/1101.3507#page=2),
$$
 |S|\le16n,\qquad |S^2 X|=|X^3/X^2|\le4^5n.
$$
Choose a maximal subset $T\subseteq S^2$ for which the sets $uX$, $u\in T$, are disjoint. Then $|T|\le1024$ and $S^2\subseteq TS$ by maximality. This is the Ruzsa covering argument. Iterating gives
$$
 |S^{r+1}|\le |T^r||S|\le(r+1)^{1024}|S|,\qquad r\ge0,
$$
by recording the multiplicities of each element of $T$ in an $r$-fold product. Choose once and for all $R\ge1$ such that
$$
 R^{1024}<(257/256)^{R-1}.
$$
Some $A=S^{r+1}$ with $0\le r<R$ must satisfy $256|AS|\le257|A|$, since otherwise repeated expansion contradicts the preceding upper bound. In particular $1\in A\subseteq H_t$ and $|A|\le16R^{1024}n$. Take $C=32R^{1024}$, so $t>2|A|$.

For $0\le j<t$ let
$$
 W_j=\left|\sum_{x\in A}x^j\right|^2,\qquad
 D_j=\sum_{z\in S}(1-\Re(z^j)).
$$
Expanding $W_j$ as $\sum_{x,y\in A}(x/y)^j$ and summing a geometric series gives
$$
 \sum_j W_j\Re(z^j)=t|\{x\in A:zx\in A\}|,\qquad
 \sum_j W_j=t|A|.
$$
The first identity holds for each $z\in H_t$. For $z\in S$, the union $A\cup zA$ lies in $AS$ because $1\in S$. Thus the intersection has size at least $255|A|/256$. Summing the resulting losses over $z$ gives
$$
 256\sum_j W_jD_j\le |S|t|A|\le16nt|A|.
$$
Since $W_0=|A|^2<t|A|/2$, some $0<j<t$ has $4D_j<n$. For each $x,y,z\in X$, the squared triangle inequality gives
$$
 1-\Re((x/y)^j)
 \le 2(1-\Re((x/z)^j))+2(1-\Re((y/z)^j)).
$$
Summation over $z$ gives $n(1-\Re((x/y)^j))\le4D_j<n$. Both lists of quotients in the sum are injective in $z$. This proves (11.6). $\square$

**Lemma 11.4.** Suppose $X$ has a single phase, $|R(X)|\le3n$ and the smallest positive $t$ with $X/X\subseteq H_t$ exceeds $Cn$. Then $X$ admits a lift $x\mapsto x'$ onto a unit set $X'$ of the same size with at least two phases. We can arrange
$$
 |R(X')|\le|R(X)|,\qquad |L(X')|\le|L(X)|.
$$
Antipode-freeness is preserved. If $X'$ satisfies (10.3), then $X$ satisfies (10.3) with the step required to satisfy (11.1) in place of the infinite-order condition. If $X'$ is a triple as in Proposition 11.2 and $|R(X)|\le2n$, then $X$ too is a triple.

**Proof.** Use the $j$ of Lemma 11.3 and fix $a_0\in X$. Write
$$
 \psi(x)=\arg((x/a_0)^j),\qquad |\psi(x)|<\pi/2,\qquad
 \exp(\mathrm i(\psi(x)-\psi(y)))=(x/y)^j.
$$
The coordinate $\psi$ is nonconstant by minimality of $t$. It satisfies the signed relation
$$
 xy=\pm zw\quad\Longrightarrow\quad
 \psi(x)+\psi(y)=\psi(z)+\psi(w). \tag{11.7}
$$
In fact $(x/z)^j$ and $(w/y)^j$ are equal up to sign. Both have positive real part by (11.6), so they are equal. Each angle difference lies strictly between $-\pi$ and $\pi$, giving (11.7).

Let $U=\psi(X)$, $V=U+U-U-U$, $m=|R(X)|$. Choose a homomorphism $f$ from the additive reals to the unit circle for which $\phi\circ f$ is injective on
$$
 \{0\}\cup U\cup V\cup\{u+i\delta:u\in U,\ \delta\in V,\ 0\le i\le m+2,\ i\in\mathbb Z\}.
$$
Such a choice is possible by taking $f(v)=\exp(\mathrm i\lambda v)$ and avoiding the countably many $\lambda$ for which a nonzero difference yields a root of unity. Set $x'=x f(\psi(x))$. Since $X$ occupies a single phase, equality of lifted phases forces equality of $\psi$ values. This proves injectivity, preservation of antipode-freeness and the existence of two lifted phases. Each original label $xy$ or $-x^2$ is multiplied by $f(\psi(x)+\psi(y))$ or $f(2\psi(x))$, respectively. By (11.7) all representations of a given label lead to the same lifted value. This proves both cardinality inequalities.

Each $w\in\mathcal Q(X')$ has a representation
$$
 w=g f(\delta),\qquad g\in\mathcal Q(X),\qquad
 \delta\in V,\qquad \exp(\mathrm i\delta)=g^j. \tag{11.8}
$$
Use the four original points in a quotient giving $w$. We have $\phi(g)=0$. If $w$ is a root of unity, separation of $\delta$ and $0$ implies $\delta=0$, hence $w=g$ and $w^j=1$.

Suppose (10.3) holds for $X'$ with step $w$ and anchor $a'$. We then have $k\le m+2$, and each $z\in H_h$ belongs to $\mathcal Q(X)$ and satisfies $z^j=1$. Apply (11.8) to $w$ itself. Its infinite order forces $\delta\ne0$, since $\phi(g)=0$. For $x'=a'w^i z$, equality of phases and the choice of the test set give
$$
 \psi(x)=\psi(a)+i\delta,\qquad x=ag^i z.
$$
Here $i$ is an index. As the final layer is occupied, $|k\delta|<\pi$. If $g^iH_h=g^\ell H_h$ for $0\le i,\ell\le2k$, then $g^{i-\ell}\in H_h$ and $\exp(\mathrm i(i-\ell)\delta)=1$. Its argument $(i-\ell)\delta$ has absolute value strictly less than $2\pi$, giving $i=\ell$. Thus (11.1) holds. All other assertions of (10.3) descend, including the numerical bound by monotonicity of the direction count.

Finally, in the triple case $(x')^h=(y')^h$ implies equal lifted phases and therefore $\psi(x)=\psi(y)$, giving $x^h=y^h$. So $X$ occupies at most three $H_h$-cosets. It contains $3h$ points, hence fills all three. Now $|R(X')|=6h=2n$ forces $|R(X)|=6h$ under the hypothesis in the lemma. Thus the six product cosets are distinct. $\square$

### 11.5. Arithmetic and completion of the circle cases

For $n\ge500$ and $m\le2n$, Proposition 11.2 and Lemma 11.4 leave three possibilities for an ordinary circle set. There is a containing cyclic coset of order at most $Cn$, a full triple, or a progression with (11.1) and all the inclusions and bounds in (10.3). For a rim of $r$ points with no antipodes the stronger implication
$$
 8|L(X)|+26\le17r\quad\Longrightarrow\quad X\subseteq aH_t\text{ for some }t\le Cr \tag{11.9}
$$
follows by Proposition 11.1 and the same lift. Indeed, the inequality first forces a single phase. It implies $|R(X)|\le3r$. A larger minimal order would give a second phase after lifting while retaining the inequality, contradicting (11.3). In particular (11.9) applies to a centred configuration at $m\le2n$ once $n-1\ge42$.

For the cyclic case choose $t$ minimal. We claim $t$ is admissible whenever at least five rim points have a $K$-frame. By Section 2, $D_u(K)$ contains $X/X$. The finite group $H_t\cap D_u(K)$ therefore contains every quotient. Its order $t'$ is a positive exponent for $X/X$, so $t'\ge t$ and the entire $H_t$ is in $D_u(K)$. Since $t\ge |X|\ge5$, taking a primitive trace gives admissibility. Rotation by the reciprocal of a rim point puts the set in $H_t$ and leaves the centre fixed. Conversely every admissible $H_t$, with the origin also allowed, has a $K$-frame. General position with the centre is exactly antipode-freeness of the rim. This proves the first test.

In family 2 the field test follows from Section 2, since all the roots and the two representative ratios are quotients of points. Each product coset is full because $h\ge3$ allows the diagonal to be avoided. In family 3 all step and root data in $\mathcal Q(X)$ belong to $D_u(K)$ by Section 2. Condition (11.1) makes the entire table of points and the entire table of formal direction labels injective within their respective index ranges. Consequently the proof of Section 10.4 applies verbatim whenever $k\ge L$. If $k<L$ the stated test counts all possible labels directly. In both cases the bound $D+s\le h+2$ follows from $kh+n\le m+2$. Conversely the field condition and properness give general position, the number of points and the required direction count exactly as in Section 10.5.

### 11.6. A contact table of bounded size

We give the details yielding (11.2). The geometric input used for the numerical constants is the companion paper's weighted bound for the number of old contacts. For orientation, [Fu, *Projective equivalence for the roots of unity*, Theorem 3](https://arxiv.org/pdf/1905.01510#page=1) gives the fourteen-point bound for a nontrivial projective matching of roots of unity. In the present involution there is an additional weighted estimate. For a set $V$ of contact endpoints define
$$
 w_p(V)=|V|+|\{x\in V:\tau_p(x)=x\}|.
$$
The two companion bounds are
$$
 w_p(T)\le14,\qquad
 w_p(T_*)\le12,\qquad T_*=\{x\in T:\tau_p(x)\ne-x\}. \tag{11.10}
$$
They are theorems in the project, with the second counting only lines other than the diameter. Their hypotheses are $h>0$, $p\ne0$ and $|p|\ne1$.

For the moment suppose $A\subseteq H_h$, $h+2<2|A|$. The old codes are all of $-H_h$. Indeed for any $z\in H_h$ there are more than two representations $z=xy$ in $A\times A$ by intersection with $z/A$ in $H_h$, and at most two diagonal representations. For a pole $p$ we have
$$
 \tau_p(x)=\frac{p-x}{1-x\bar p},\qquad
 p+x\tau_p(x)\bar p=x+\tau_p(x).
$$
The map $\tau_p$ is an involution on the unit circle, and $f_p(x)=-x\tau_p(x)$. Hence $f_p(x)$ is an old code if and only if $x\in T$. The same identity, or the secant equation, shows that distinct $x,y$ on the circle give equal values of $f_p$ precisely when $\tau_p(x)=y$. This proves the stated general-position test in family 4. The additional two-pole restriction tests the possible line containing both poles and a rim point.

The fan at $-p$ on $A$ is the fan at $p$ on $-A$. In the two-pole case evenness of $h$ gives $S\subseteq H_h$. All the new fan codes thus come from $S\setminus T$, and $f_p$ is injective there even if the enlarged set $S$ has both endpoints of a secant. The direction of the line joining the two poles occurs in neither actual fan by general position. Consequently
$$
 m=h+|S|-|S\cap T|+\varepsilon.
$$
Substitute $n=|A|+q$ to get the first line of (11.2).

For $V=T$ or $T_*$ the involution preserves $V$. Every nonfixed $x\in A\cap V$ has its partner in $V\setminus A$, and these partners are distinct. Therefore
$$
 2|A\cap V|\le w_p(V).
$$
For a single pole this gives $|A\cap T|\le7$. For two poles any $x\in A\cap T$ on a diameter through $p$ would be collinear with $p,-p$, so $A\cap T=A\cap T_*$ and $|A\cap T|\le6$. In either case $|S\cap T|\le |A\cap T|+|S|-|A|$. Cancellation in the first line of (11.2) gives the second line.

For completeness, the occurrence of the centre along with a pole, or of two opposite poles with odd $h$, is excluded by the finite geometry of Section 3.1. We detail the estimates. Assume $A$ is the circular part with $r=|A|\ge55$ and $2h<3r$. Every pole has $r$ distinct fan codes by general position. At most eighteen of these are in $H_h$ or $-H_h$ together. Indeed each such contact has $x,\tau_p(x)\in H_{2h}$, so already the first inequality of (11.10) at order $2h$ suffices. With the centre, the rim has no antipodes, forcing $h$ odd by density. The old $-H_h$ and the $r$ radial codes in $H_h$ are disjoint. Adding a pole gives at least $h+2r-18$ directions. For two poles with odd $h$, $A$ and $-A$ are disjoint. If $x\in A$ and $y\in -A$ have $f_p(x)=f_p(y)$ then the common code $-xy$ lies in $H_h$. Thus the two fans after removal of all codes in $\pm H_h$ are disjoint. More directly their union is the image of $A\cup(-A)$, and each collision or old code at an input requires that input to belong to the contact set at order $2h$. On deleting at most fourteen inputs the remaining $2r-14$ codes are new and distinct. In either case $10m>21r$, impossible when $m\le2n$ and $n\ge64$, since $r\ge n-3$. This is the exclusion used here.

The field test also records the pole itself. Necessity of the rim condition follows from Section 2 and $A/A=H_h$, the latter by $2|A|>h$. To transfer the field condition to $p$, take any three distinct points $x,y,z\in A$. In an affine $K^2$-frame Cramer's rule writes
$$
 p-x=\alpha(y-x)+\beta(z-x),\qquad \alpha,\beta\in K.
$$
These coefficients are unchanged under affine maps. In the present chart the three points are in $D_u(K)$, which is closed under addition and multiplication by $K$. Hence $p\in D_u(K)$ too. Conversely scaling the imaginary coordinate by $u^{-1}$ gives the required frame for the whole configuration. Thus the field and contact conditions in family 4 are exact in both directions.

### 11.7. Conclusion of Theorem M

Choose $N$ large enough for Section 3.1 and at least $500$. The ordinary circle, the circle with centre and the punctured polygon with off-circle poles have been accounted for in Sections 11.5 and 11.6. Proposition 10.1 gives the two open conics in family 3 and excludes the hyperbola with its centre. For any of the four families the tests just proved give the field, general position and the claimed count. The reverse affine change preserves all three properties. This proves Theorem M. $\square$

Two features of the statement are useful. For the centred family the linear ambient order bound follows from (11.9) even above the $2n$ threshold. For the ordinary circle the single-phase case can genuinely require the properness allowance in (11.1). For example choose $n$ successive powers of a primitive $t$-th root with $t>\max(Cn,2n)$. Their least containing coset has order $t$ and their restricted products give $2n-3$ labels. They form a proper progression with $h=1$ and a finite-order step.

### 11.8. Sharp limits for the fourth family

**Theorem N.** In family 4 of Theorem M write $d=h-|A|$. For each deficit $s$ from zero to four, the following are the best possible upper bounds on $d$. Each entry is attained for arbitrarily large $h$ over the reals.

| Number of poles | $s=0$ | $s=1$ | $s=2$ | $s=3$ | $s=4$ |
| --- | ---: | ---: | ---: | ---: | ---: |
| One | 9 | 8 | 7 | 4 | 3 |
| Two | 8 | 6 | 6 | 4 | 4 |

For $s\ge5$ only $s=6$ with two opposite poles and a full polygon is possible. The poles are opposite intersections of tangents at vertices. The field test in Theorem M remains unchanged.

**Proof.** The contact equations of Section 11.6 place this family exactly under the hypotheses of Theorem 6 of the accompanying appendix [*Four representations by sums of cotangents at rational angles*](TangentPencils-en.md). The appendix proves the following two refinements of (11.10) directly from the cyclotomic equations. A tangent forces $w_p(T)\le10$. If $T_*$ contains opposite points or two tangencies, then $w_p(T_*)\le8$. The first uses the second residue of $(\sigma X+X^2)/2$ at a prime over two, in the coordinate $X=1/(1-x)$ with a chosen tangency at $1$. The second uses a descent through cosets of index two, followed by a single reduction.

For one pole, $s\ge3$ requires a tangent since every retained endpoint of a nontangent contact has a missing partner. Thus (11.2) sharpens to $d+s\le7$ there. For two poles and no exceptional contacts, $T_*$ and $-T_*$ are disjoint. Each nontangent chord then uses a missing endpoint at each pole, and a lone tangent costs the additional direction $\varepsilon=1$. This gives $d+2s\le8$. Exceptional contacts give $d+s\le8$ directly by the second refinement. Equality in the latter bound requires a symmetric rim, by the insertion argument in Section 5.2 of the appendix, so $s$ must be even. Sections 5.3 and 5.4 of the appendix give the gap at five and all ten constructions. $\square$

## 12. Formal statements, scope and sources

### 12.1. Reading the proof record

The associated Lean developments use Lean 4.37.1 and Mathlib. Module names below are file stems. Follow the source links for the grouped module names, or use `import Lift30` at the repository root. The principal namespace is `Directions.BandGap.Lift.Drop`, abbreviated here to `Drop`. Write `Three` for `Drop.Gram.Three` and [`Window`](../../../Directions/Occupancy/Window.lean) for `Drop.Gram.Window`. Global lemmas taking `h : Drop.Five` can be applied directly to the proved theorem `Drop.five` in [`Spectrum`](../../../Lift30/Thresholds/Spectrum.lean). This is the geometric input of Section 3.1. For example, `Drop.Tips.all_fields Drop.five` gives Theorem E and `Three.all_three Drop.five` gives the global form of Theorem I after importing the relevant modules. The proposition [`Drop.Five`](../../../Lift30/Thresholds/DropFive.lean#L25) itself applies at $m\le2n$.

| Statement | Lean modules and declarations |
| --- | --- |
| General-position input | [`Linear`](../../../Lift30/Linear.lean), `principal_conic` and `linear_chief` in `Directions.BandGap.Lift`. [`Spectrum`](../../../Lift30/Thresholds/Spectrum.lean), `Drop.five`. The finite interface is `Directions.Alternatives`. |
| Theorem A | [`DropFive`](../../../Lift30/Thresholds/DropFive.lean), [`DropFourEllipse`](../../../Lift30/Thresholds/DropFourEllipse.lean), [`DropFourCentre`](../../../Lift30/Thresholds/DropFourCentre.lean), [`DropFourPole`](../../../Lift30/Thresholds/DropFourPole.lean), [`DropInteger`](../../../Lift30/Thresholds/DropInteger.lean), [`DropAll`](../../../Lift30/Thresholds/DropAll.lean), [`DropAllMinimum`](../../../Lift30/Thresholds/DropAllMinimum.lean). In [`Spectrum`](../../../Lift30/Thresholds/Spectrum.lean) use `all_counts`, `all_degrees` and `all_minima`. |
| Coordinates, Lemma 2.1 | [`ThirdCoordinates`](../../../Lift30/Thresholds/ThirdCoordinates.lean), `Three.coordinates` and `Three.integer_frame`. [`GramChord`](../../../Lift30/Fields/GramChord.lean), [`GramFive`](../../../Lift30/Fields/GramFive.lean) and [`GramAxes`](../../../Lift30/Fields/GramAxes.lean) culminate in `Gram.field_iff`. |
| Finite inputs for Section 3 | [`Arithmetic28Cross`](../../../Directions/Arithmetic/Arithmetic28Cross.lean) and [`Arithmetic28Wheel`](../../../Directions/Arithmetic/Arithmetic28Wheel.lean) for the two cross ratios. `Turn.Critical.EdgeCase.shell` and `Turn.Critical.cut_exists` for Lemma 3.1 and the critical construction. [`GapFive`](../../../Directions/Occupancy/GapFive.lean), [`TwinTest`](../../../Directions/NearMinimum/TwinTest.lean), [`PentagonModel`](../../../Directions/NearMinimum/PentagonModel.lean), [`OddReduction`](../../../Directions/NearMinimum/OddReduction.lean) and [`SecantModel`](../../../Directions/NearMinimum/SecantModel.lean) for the boundary cases. |
| Theorem B | [`FixedGains`](../../../Lift30/Thresholds/FixedGains.lean), [`FixedCap`](../../../Lift30/Thresholds/FixedCap.lean), [`FixedBudget`](../../../Lift30/Thresholds/FixedBudget.lean), [`FixedTail`](../../../Lift30/Thresholds/FixedTail.lean). Use `Five.fixed_counts`, `Five.bounded_counts`, `Five.late_counts`, `Five.late_degrees`, `Five.fixed_sharp` and `Five.bounded_sharp`. |
| Theorem C | [`FixedRound`](../../../Lift30/Thresholds/FixedRound.lean), [`FixedTotient`](../../../Lift30/Thresholds/FixedTotient.lean), [`FixedUniform`](../../../Lift30/Thresholds/FixedUniform.lean) and [`FixedDual`](../../../Lift30/Thresholds/FixedDual.lean). Use `Five.uniform_minimum`, `Five.uniform_degree` and `Five.dual`. |
| Theorem D and Proposition 4.1 | [`FixedTraceField`](../../../Lift30/Thresholds/FixedTraceField.lean), [`FixedLast`](../../../Lift30/Thresholds/FixedLast.lean), [`FixedBoundary`](../../../Lift30/Thresholds/FixedBoundary.lean), [`FixedSymmetry`](../../../Lift30/Thresholds/FixedSymmetry.lean) and [`FixedRepair`](../../../Lift30/Thresholds/FixedRepair.lean) for `trace_orders`, `Five.last_minimum`, `Five.last_winner`, `Five.last_delete` and `Five.last_repair`. [`FixedPrime`](../../../Lift30/Thresholds/FixedPrime.lean) and [`FixedPrior`](../../../Lift30/Thresholds/FixedPrior.lean) for `Five.bounded_last`. |
| Theorem E | [`Corona28Class`](../../../Lift30/Background/Orders/Corona28Class.lean) for `Directions.Corona.product_classification`. [`TipCriterion`](../../../Lift30/Thresholds/TipCriterion.lean), [`TipGlobal`](../../../Lift30/Thresholds/TipGlobal.lean), [`TipBound`](../../../Lift30/Thresholds/TipBound.lean) and [`TipEdge`](../../../Lift30/Thresholds/TipEdge.lean) for `Tips.elliptic_iff`, `Tips.all_fields`, `Tips.bounded_catalogue`, `Tips.third`, `Tips.quarter`, `Tips.boundary` and `Tips.sharp`. |
| Theorem F and Corollary 6.1 | [`NearLarge`](../../../Lift30/Fields/NearLarge.lean), [`NearUnique`](../../../Lift30/Fields/NearUnique.lean), [`NearField`](../../../Lift30/Fields/NearField.lean), [`NearCompare`](../../../Lift30/Fields/NearCompare.lean) and [`NearOne`](../../../Lift30/Fields/NearOne.lean) for `Five.fragments`, `Five.canonical`, `Five.least_field`, `Five.matching` and `Five.puncture`. [`NearOrbit`](../../../Lift30/Fields/NearOrbit.lean) for `stack_class_count`. [`FixedClasses`](../../../Lift30/Thresholds/FixedClasses.lean) for `Five.fixed_classes` and `Five.bounded_classes`. |
| Theorem G | [`OuterGlobal`](../../../Lift30/Pencils/OuterGlobal.lean), [`OuterMinimum`](../../../Lift30/Pencils/OuterMinimum.lean), [`OuterVerified`](../../../Lift30/OuterVerified.lean). Use `Three.all_verified`, `Three.fixed_verified` and `Three.budget_verified`. |
| Theorem H | [`ThirdRows`](../../../Lift30/Thresholds/ThirdRows.lean), [`ThirdBalance`](../../../Lift30/Thresholds/ThirdBalance.lean), [`ThirdWalk`](../../../Lift30/Thresholds/ThirdWalk.lean) and [`ThirdFill`](../../../Lift30/Thresholds/ThirdFill.lean) for the exact fan. [`OuterKneser`](../../../Lift30/Pencils/OuterKneser.lean), [`OuterTips`](../../../Lift30/Pencils/OuterTips.lean), [`OuterOrbit`](../../../Lift30/Pencils/OuterOrbit.lean), [`OuterHoles`](../../../Lift30/Pencils/OuterHoles.lean) and [`OuterSlack`](../../../Lift30/Pencils/OuterSlack.lean) for positive slack. [`OuterPhases`](../../../Lift30/Pencils/OuterPhases.lean), [`OuterDoubled`](../../../Lift30/Pencils/OuterDoubled.lean) and [`OuterPairSlack`](../../../Lift30/Pencils/OuterPairSlack.lean) for the paired case. [`OuterRadii`](../../../Lift30/Pencils/OuterRadii.lean) and [`OuterStack`](../../../Lift30/Pencils/OuterStack.lean) for `Three.no_centre` and `Three.fringe`. |
| Open conics | [`OuterThin`](../../../Lift30/Pencils/OuterThin.lean) and [`OuterReal`](../../../Lift30/Pencils/OuterReal.lean) for `Three.parabola_all` and `Three.hyperbola_all`. [`GramHyperField`](../../../Lift30/Fields/GramHyperField.lean) for `Gram.Hyper.criterion` at four savings. |
| Theorem I | [`FringeBalance`](../../../Lift30/Thresholds/FringeBalance.lean), [`FringeSquare`](../../../Lift30/Thresholds/FringeSquare.lean), [`FringeCyclic`](../../../Lift30/Thresholds/FringeCyclic.lean), [`FringeAdjacent`](../../../Lift30/Thresholds/FringeAdjacent.lean), [`FringeSmall`](../../../Lift30/Thresholds/FringeSmall.lean), [`FringeDeep`](../../../Lift30/Thresholds/FringeDeep.lean) and [`FringeGlobal`](../../../Lift30/Thresholds/FringeGlobal.lean) for `Three.stack_three`, `Three.all_three` and `Three.small_three_fields`. |
| Theorem J | [`Spectrum`](../../../Lift30/Thresholds/Spectrum.lean) for `rational_spectrum`. [`GramEllipse`](../../../Lift30/Fields/GramEllipse.lean), [`GramGlobal`](../../../Lift30/Fields/GramGlobal.lean), [`GramExplicit`](../../../Lift30/Fields/GramExplicit.lean), [`ThirdSteps`](../../../Lift30/Thresholds/ThirdSteps.lean) and [`ThirdLeast`](../../../Lift30/Thresholds/ThirdLeast.lean) for the explicit tables. [`OuterVerified`](../../../Lift30/OuterVerified.lean) for `Three.rational_verified` and `Three.lattice_verified`. |
| Theorem K | [`ArithmeticWindowMask`](../../../Lift30/Fields/ArithmeticWindowMask.lean), [`ArithmeticWindowMatch`](../../../Lift30/Fields/ArithmeticWindowMatch.lean) and [`ArithmeticWindowEdges`](../../../Lift30/Fields/ArithmeticWindowEdges.lean) for the disjoint pairs and `Window.boundary_iff`. [`ArithmeticWindowChart`](../../../Lift30/Fields/ArithmeticWindowChart.lean), [`ArithmeticWindowOpen`](../../../Lift30/Fields/ArithmeticWindowOpen.lean), [`ArithmeticWindowPlan`](../../../Lift30/Fields/ArithmeticWindowPlan.lean) and [`ArithmeticWindowExact`](../../../Lift30/Fields/ArithmeticWindowExact.lean) for the three geometric charts, `Window.Classified.result` and `Window.exact_all`. [`ArithmeticWindowVerified`](../../../Lift30/ArithmeticWindowVerified.lean) gives `Window.exact_verified`, `Window.fixed_verified`, `Window.budget_verified` and `Window.lattice_verified`. |
| Theorem L | [`WindowDense`](../../../Lift30/Thresholds/WindowDense.lean), [`WindowProject`](../../../Lift30/Thresholds/WindowProject.lean), [`WindowRange`](../../../Lift30/Thresholds/WindowRange.lean) and [`WindowRadial`](../../../Lift30/Thresholds/WindowRadial.lean) for the quotient argument. [`WindowPool`](../../../Lift30/Thresholds/WindowPool.lean), [`WindowStride`](../../../Lift30/Thresholds/WindowStride.lean), [`WindowCapacity`](../../../Lift30/Thresholds/WindowCapacity.lean), [`WindowNormalize`](../../../Lift30/Thresholds/WindowNormalize.lean) and [`WindowField`](../../../Lift30/Thresholds/WindowField.lean) for `Window.Span.pack`, `Window.Span.centre`, `Window.elliptic` and `Window.centred`. |
| Proposition 10.1 | [`ArithmeticWindowReal`](../../../Lift30/Fields/ArithmeticWindowReal.lean), [`ArithmeticWindowLine`](../../../Lift30/Fields/ArithmeticWindowLine.lean), [`ArithmeticWindowPair`](../../../Lift30/Fields/ArithmeticWindowPair.lean), [`ArithmeticWindowCentre`](../../../Lift30/Fields/ArithmeticWindowCentre.lean), [`ArithmeticWindowSums`](../../../Lift30/Fields/ArithmeticWindowSums.lean) and [`ArithmeticWindowTrace`](../../../Lift30/Fields/ArithmeticWindowTrace.lean) for `Window.parabola`, `Window.hyperbola`, `Window.hyper_centre` and `Window.PairRun.trace`. [`ArithmeticWindowGlobal`](../../../Lift30/Fields/ArithmeticWindowGlobal.lean) gives the intermediate geometric inverse theorem `Window.all`. |
| Theorem M | [`ArithmeticUniversal`](../../../Lift30/Fields/ArithmeticUniversal.lean), `Window.universal`. [`ArithmeticUniversalVerified`](../../../Lift30/ArithmeticUniversalVerified.lean) gives the unconditional `Window.universal_verified` and `Window.unrestricted_verified`. The four branches are specified in `Window.Normal`. |
| Proposition 11.1 | [`ArithmeticRadialOrbit`](../../../Lift30/Fields/ArithmeticRadialOrbit.lean), [`ArithmeticRadialEnds`](../../../Lift30/Fields/ArithmeticRadialEnds.lean) and [`ArithmeticRadialGap`](../../../Lift30/Fields/ArithmeticRadialGap.lean), ending in `Window.radial_gap` and `Window.radial_single`. |
| Proposition 11.2 | [`ArithmeticCollision`](../../../Lift30/Fields/ArithmeticCollision.lean), [`ArithmeticRich`](../../../Lift30/Fields/ArithmeticRich.lean), [`ArithmeticPeriod`](../../../Lift30/Fields/ArithmeticPeriod.lean), [`ArithmeticHeavy`](../../../Lift30/Fields/ArithmeticHeavy.lean) and [`ArithmeticFields`](../../../Lift30/Fields/ArithmeticFields.lean) for `Window.collision_pack`, `Window.Rich.big_period` and `Window.rows_alternative`. [`ArithmeticMiddle`](../../../Lift30/Fields/ArithmeticMiddle.lean), [`ArithmeticTriple`](../../../Lift30/Fields/ArithmeticTriple.lean), [`ArithmeticPairEnds`](../../../Lift30/Fields/ArithmeticPairEnds.lean), [`ArithmeticThird`](../../../Lift30/Fields/ArithmeticThird.lean), [`ArithmeticRichPack`](../../../Lift30/Fields/ArithmeticRichPack.lean) and [`ArithmeticMulti`](../../../Lift30/Fields/ArithmeticMulti.lean) for the full triple, `Window.multi` and `Window.multi_positive`. |
| Lemma 11.3 | [`ArithmeticCover`](../../../Lift30/Fields/ArithmeticCover.lean), [`ArithmeticGrowth`](../../../Lift30/Fields/ArithmeticGrowth.lean), [`ArithmeticFourier`](../../../Lift30/Fields/ArithmeticFourier.lean) and [`ArithmeticFrequency`](../../../Lift30/Fields/ArithmeticFrequency.lean) for polynomial growth, slow expansion, autocorrelation and `Window.Compression.compress`. |
| Lemma 11.4 and Section 11.5 | [`ArithmeticArc`](../../../Lift30/Fields/ArithmeticArc.lean), [`ArithmeticTwist`](../../../Lift30/Fields/ArithmeticTwist.lean), [`ArithmeticTwistCount`](../../../Lift30/Fields/ArithmeticTwistCount.lean), [`ArithmeticFiniteRim`](../../../Lift30/Fields/ArithmeticFiniteRim.lean), [`ArithmeticTwistPool`](../../../Lift30/Fields/ArithmeticTwistPool.lean), [`ArithmeticPacket`](../../../Lift30/Fields/ArithmeticPacket.lean), [`ArithmeticCircular`](../../../Lift30/Fields/ArithmeticCircular.lean) for `Window.Compression.finite_rims` and `Window.Compression.circular`. [`ArithmeticOrbitField`](../../../Lift30/Fields/ArithmeticOrbitField.lean), [`ArithmeticPolygon`](../../../Lift30/Fields/ArithmeticPolygon.lean) and [`ArithmeticProperChart`](../../../Lift30/Fields/ArithmeticProperChart.lean) for the field, point and label tests. |
| Section 11.6 | [`FuWeighted`](../../../Lift30/Torsion/FuWeighted.lean) supplies `Directions.BandGap.Lift.Fu.weighted_all` and `weighted_bound`. [`ArithmeticContact`](../../../Lift30/Fields/ArithmeticContact.lean), [`ArithmeticPoleShape`](../../../Lift30/Fields/ArithmeticPoleShape.lean), [`ArithmeticPoleCount`](../../../Lift30/Fields/ArithmeticPoleCount.lean), [`ArithmeticPoleReduction`](../../../Lift30/Fields/ArithmeticPoleReduction.lean), [`ArithmeticAxes`](../../../Lift30/Fields/ArithmeticAxes.lean) and [`ArithmeticPoleField`](../../../Lift30/Fields/ArithmeticPoleField.lean) give `Window.External.Shape.count`, `Shape.holes`, `Shape.balance`, `Shape.field` and `Window.External.reduce`. |
| Theorem N | [`ArithmeticSoloCaps`](../../../Lift30/Fields/ArithmeticSoloCaps.lean), [`ArithmeticTwinCaps`](../../../Lift30/Fields/ArithmeticTwinCaps.lean) and [`ArithmeticSharp`](../../../Lift30/ArithmeticSharp.lean) for `Window.External.Shape.caps`, `Window.External.sharp` and `Window.sharp_verified`. The accompanying appendix lists the finite contact and construction proofs. |

**Written exposition.** The tables above summarize formal declarations and their direct combinations. The prose, references, choice of a single enlarged $N$, changes of notation and cross-references have been prepared in writing. Several calculations use shorter routes in this text. In particular Section 2 chooses an infinite-order unit where a finite avoidance argument often suffices in Lean. Section 3.6 gives a direct induction for integer sums. Section 6 deduces the uniform stack shape from Theorem E, whereas the `Near` modules establish completion and the progression directly. Section 7.6 also explains how the finite circle theorem yields central symmetry at four hyperbolic savings. The `GramHyper` modules use the existing two-branch equality theorem. The intrinsic group interpretation following Theorem L and the illustrative examples in Section 10.6 are written deductions from the finite theorems. Sections 11.2–11.5 spell out the lift and the descent, and Section 11.6 uses the stronger contact bounds to streamline the exclusion of odd paired poles. Lean uses the geometric inequalities `Filling.centre_many` and `Filling.odd_many` for that exclusion. The example after Theorem M is a written illustration. These explanations are mathematical proofs in the manuscript, with the Lean correspondence at the level of the indicated results. Verification of Lean declarations does not certify the transcription, the literature comparison or historical priority.

### 12.2. Remaining questions

Theorem M bounds the ambient order in the cyclic tests by a large absolute multiple of the number of points. What is the smallest such multiple if all proper progressions and full triples are allowed? Can one describe the subsets of composite cyclic groups with restricted sumset of size $2|A|-3$ directly, without enumerating masks? Theorem N determines the largest number of missing vertices left by each saving. Classifying every contact set that gives these maxima would further refine the fourth family. Another question is the optimal trade-off between the size of the extreme phase fibre and the numerical hypothesis in Theorem L.

### 12.3. Attribution, review and licences

**Few Directions Project.** [@cahos7381](https://github.com/cahos7381) initiated the project with the one-interior-point problem, proposed the sharp threshold there, requested literature research and Lean proofs, and directed the subsequent work on field degrees and general position. OpenAI Codex developed the arguments, carried out the formalization and local checks and prepared the manuscript, with parallel Codex agents contributing to separate parts of the project.

The two earlier project sources are [*The Sharp Rigidity Theorem for Planar Point Sets with Few Directions*, v0.2.0](https://github.com/cahos7381/few-directions/tree/b45eddefb6f08013c71b20d077cc06fc53794f9e) and [*A Staircase Law for the Least Field Degree of Planar Point Sets with Few Directions*, v0.3.0](https://github.com/cahos7381/few-directions/tree/1827eb848effe62845a12e52180a7d4f057c8fdc/paper/field-degree). This research draft integrates and extends those results with the general-position spectrum, uniform minima, last exceptions and inverse theorems. Independent review of the mathematics, earlier work and the translation between statements and Lean is welcome.

Credit [Few Directions Project](https://github.com/cahos7381/few-directions). The manuscript and project documentation use [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/). The project's original Lean sources and scripts use the [Apache License, Version 2.0](https://www.apache.org/licenses/LICENSE-2.0). Preserve applicable notices and identify changes on reuse. Mathlib and third-party code retain their own licences and acknowledgements. See the project [third-party notices](https://github.com/cahos7381/few-directions/blob/1827eb848effe62845a12e52180a7d4f057c8fdc/THIRD_PARTY.md).
