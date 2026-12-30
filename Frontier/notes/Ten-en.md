# Eight and ten matches without simultaneous antipodes

[Research questions](../README.md) · [Fixed-order theorem](Unpaired-en.md) · [Lean classification](../Torsion/FuTenClass.lean)

We use the [fixed-order conventions](Unpaired-en.md). Write $\mu_h$ for the group of complex roots of unity of order dividing $h$. A nonmonomial Möbius transformation $F$ has torsion graph $\Gamma_h(F)$ on $\mu_h\times\mu_h$, and $\Gamma_\infty(F)$ is the union over all orders. Write $D_h(F)$ for the input set. Two graphs are equivalent at order $h$ if $G(uX)=vF(X)^{\pm1}$ for some $u,v\in\mu_h$. Put
$$
 P_p(X)=\frac{p-X}{1-\bar p X}.
$$
Here *unpaired* means that the **whole** graph $\Gamma_\infty(F)$ contains no simultaneous antipodes $(x,y),(-x,-y)$. For example, the exceptional graph in the [fixed-order theorem](Unpaired-en.md) has twelve pairs at order thirty and acquires simultaneous antipodes at order sixty.

## 1. Results and boundaries

Every unpaired graph has at most ten pairs. Indeed, if there were eleven, take a common order $h$ of their coordinates. The fixed-order theorem gives fourteen pairs at $2h$. Applying that theorem at $2h$ would give exactly twelve pairs there, a contradiction.

Let $m$ be odd, $h=2m$, and partition $\Gamma_h(F)$ by $(x^m,y^m)$. Each of the four sign cells has size at most four. Suppose $F$ is unpaired, the graph at $h$ has at least nine pairs and **at least one cell has four pairs**. Then there are exactly ten pairs at $h$ and globally. Up to equivalence at $h$, the possibilities are

* $30\mid h$ and $F=P_{1+z-z^4}$ for a primitive thirtieth root $z$.
* $42\mid h$ and $F=P_{\omega-\omega^2(t-t^{-1})}$ for a primitive twenty-first root $t$ with $\omega=t^7$.

Both model families give unpaired graphs with ten pairs, including after every allowed change of coordinates. The order-thirty graph has the five unordered pairs of exponents
$$
 \{0,5\},\quad\{1,3\},\quad\{14,28\},\quad\{19,27\},\quad\{22,26\}
$$
with respect to $z$. Both orientations of every pair occur. For the displayed representatives the sign counts in row-major order are $(4,1,1,4)$ at order thirty and $(4,2,2,2)$ at order forty-two, with the positive sign listed first.

There are infinitely many unpaired graphs of size eight, even if one identifies input sets by **arbitrary semilinear projectivities**. In fact, given a finite subset $X$ of $\mathbb C$, one can find such an eight-point domain with no semilinear projective copy contained in $X$.

**Open case.** The classification at nine or ten matches remains unresolved here when no sign cell contains four pairs. Section 3 uses the four entries to recover a chord involution.

## 2. The six-entry column and the infinite family

The [four-plus-two reduction](../Torsion/FuTwelveReduction.lean) in the fixed-order proof only uses the six entries of the column and the unpaired condition at the working order. It gives $F=P_p$ in suitable coordinates with
$$
 p=\omega-\omega^2(t-t^{-1}),\quad
 \omega^3=1,\quad \omega\ne1,\quad t^3\ne1,\quad t,\omega\in\mu_m .
$$
Write $t=\omega z$. The four unordered pairs are
$$
 (1,\omega),\quad(\omega t^2,\omega^2/t),\quad
 (-\omega^2 t,\omega/t^2),\quad(-\omega/t,\omega t).
$$
For $z^9\ne1$ these give eight distinct inputs. In the column reduction the positive cell already has size four.

The bound of six on each column, together with symmetry of $P_p$, forces a negative-negative pair $(x,y)$ if there are more than eight matches. Take $\sigma$ squaring $\mu_m$ and set $v=xy$. The equations $x+y=p+\bar p v$ and $\sigma(x+y)=-(x^2+y^2)$ give
$$
 a+bv+cv^2=0,\qquad
 (a,b,c)=z^2\left(\frac{\sigma p+p^2}{2},p\bar p-1,
                  \frac{\sigma\bar p+\bar p^2}{2}\right).
$$
Writing $d=2ac-b^2$ and $(A,B,C)=\sigma(a,b,c)$, elimination against the doubled equation gives
$$
 (c^2A-a^2 C)^2-(c^2 B-dC)(dA-a^2B)=0.
$$
The left side factors as $-4\omega z^4\Phi_5(z)^2\Phi_7(z)Q(\omega,z)$. The norm in the cubic phase of $Q$ is $z^{10}T(z+z^{-1})$ with
$$
 T(u)=u^{10}+2u^9-6u^8-13u^7+11u^6+32u^5+2u^4-29u^3-20u^2-4u+1.
$$
The polynomials $T(u),T(u^2-2)$ are coprime. An integer Bézout certificate gives the nonzero constant $323575946706$. Thus $z^5=1$ or $z^7=1$. The former gives the fourteen-pair model in the fixed-order theorem and a torsion diameter. The latter gives $t$ primitive of order twenty-one. A fifth unordered pair is $(-\omega/z^2,-\omega z^4)$.

For the converse, $z^5,z^9\ne1$ exclude any torsion diameter. Indeed, if $p/\bar p$ is torsion, it is in $\mu_{2m}$ by cyclotomicity, so $(\sigma p)\bar p^2=\pm(\sigma\bar p)p^2$. The two factorizations in [`FuTenAxis`](../Torsion/FuTenAxis.lean) exclude both signs. If also $z^7\ne1$, the count is exactly eight globally. A larger graph would descend to twice an odd multiple of $m$ using its fixed pair $(1,\omega)$, and the same negative-negative argument applies there.

For infinitely many inequivalent domains let $t$ have primitive order $m=6j+33$. Then $z^5,z^7,z^9\ne1$. Record the images of $1,\omega,\omega t,-\omega^2t$ in a proposed finite target, together with the image of $\omega$ under the field automorphism. Two orders give the same record. Put $w$ for the common image of $\omega$ and $u,v$ for the two images of $t$ under the respective automorphisms. Comparing the cross ratios gives
$$
 (u-v)(1+w^2uv)=0.
$$
The second factor cannot vanish in an odd-order group, and $u=v$ forces the orders to agree.

## 3. A full cell gives a chord involution

Rotate source and target independently so that the four pairs in the chosen cell belong to $\mu_m^2$ and the products of both lists are one. This uses the bijectivity of fourth powers on $\mu_m$. For inputs $a,b,c,d$, define $A=ab+cd$, $B=ac+bd$, $C=ad+bc$. They are pairwise distinct by factorization of their differences. The analogous output triple $(D,E,H)$ is an affine image under $X\mapsto uX+v$ of $(A,B,C)$ by cross-ratio invariance.

The automorphism $\sigma$ sends each of the six quantities $Z$ to $Z^2-2$. Therefore the quadratic identity
$$
 (uX+v)^2-2=(\sigma u)(X^2-2)+\sigma v
$$
holds for three distinct arguments. Its coefficients imply $v=0$, $\sigma u=1$ and hence $u=1$. Equal traces make each corresponding product equal or reciprocal. The eight choices give a Klein four permutation of the inputs, possibly followed by inversion of all outputs. One way to check this is to recover the first output by multiplying the three products containing it and taking the unique odd-order square root. The identity case contradicts nonmonomiality. A two-cycle forces the graph matrix to have trace zero, and preservation of the unit circle then gives $P_p$.

Normalize the chosen cell as the positive-positive cell. If one off-diagonal count is two, Section 2 applies. Otherwise the negative-negative cell has at least three entries. Its weighted count is exactly four, counting a fixed point twice. This uses the involution, parity, and the double root of the intersection quartic at a fixed point.

## 4. The two diagonal moments

Write $q=\bar p,\ A=\sigma p,\ B=\sigma q$. For $s=\pm1$ the weighted diagonal intersections are roots of
$$
 (A-sX^2)(1-qX)^2-s(p-X)^2(1-sB X^2).
$$
The first three coefficients in descending order are $L=B-sq^2$, $-2T=-2(pB-sq)$ and $M=q^2A+p^2B-2s$. The constant term is $A-sp^2$. The weighted products are one and $k\in\mu_m$, respectively, giving
$$
 A-p^2=B-q^2,\qquad A+p^2=k(B+q^2).
$$
A torsion direction $p/q$ would supply simultaneous antipodes, so $k\ne1$ and $p^4\ne kq^4$. Also $k\ne-1$. Since the four roots are sent to $s$ times their squares, the first two moments yield
$$
 \sigma(T)L^2=s\sigma(L)(2T^2-ML).
$$
Set $R=pq$ and
$$
 Y=(k^2+6k+1)R-2kR^2-2k,\qquad Z=p^4+kq^4+(k+1)(1-4R).
$$
Substitute $A=((k+1)p^2-2kq^2)/(k-1)$ and $B=(2p^2-(k+1)q^2)/(k-1)$ and their transforms. Multiplication of the moment differences by $(k-1)^2(k+1)$ gives $4LB$ times $kU+V$ and $U+V$, where
$$
 U=p^2 Z+q^2Y,\qquad V=p^2Y+kq^2 Z.
$$
Both vanish, so $Y=Z=0$. The same substitution gives $\sigma(2-R)=(2-R)^2$. Two chords determine $p,q$ in $\mathbb Q(\mu_m)$. A nonzero $2-R$ would be a root of unity by iterating $\sigma$, and being real it would have to be one. This contradicts $|p|\ne1$. We have proved
$$
 R=2,\qquad k^2+k+1=0,\qquad (p^4)^2-7(k+1)p^4+16k=0.
$$

Choose $z$ primitive of order thirty with $k=-z^5$. For $p_0(z)=1+z-z^4$ the two fourth powers $p_0(z)^4,p_0(z^7)^4$ are exactly the two roots of this quadratic, by reduction modulo $\Phi_{30}$. The quotient of the corresponding poles has fourth power one and lies in the odd cyclotomic field $\mathbb Q(\mu_{15m})$, so it is a sign. Changing the sign rotates both coordinates. The displayed exponent list in Section 1 verifies ten pairs directly. If $30\nmid h$, the two primitive inputs of exponents $1,19$ would both be missing.

For these models the ratio $p/q$ is never torsion. Otherwise $u=p^4 k/4$ and $v=q^4k^2/4$ belong to $\mu_m$ with $uv=1$ and $4(u+v)=-7$. Applying $\sigma$ gives $4(u^2+v^2)=-7$, a contradiction. This establishes global unpairedness independently of the occurrence of a particular sign pattern.

## 5. Lean entry points

Import `Frontier.Torsion.FuTenClass` and `Frontier.Torsion.FuTenInfinite` from the main project. The following names are relative to `Directions.BandGap.Lift.Fu.Panel.Ten`. The global condition [`AxisFree`](../Torsion/FuTenAxis.lean) requires the absence of simultaneous antipodes at every positive order.

| Result | Lean declarations |
| --- | --- |
| Global bound | [`AxisFree.bound`](../Torsion/FuTenGlobal.lean) |
| Classification with a four-entry cell and the converse | [`four_class`, `Models.exact`](../Torsion/FuTenClass.lean) |
| Chord normalization | [`ready_of_four`](../Torsion/FuTenFour.lean) |
| Elimination using the two diagonal moments | [`factor_conclusion`](../Torsion/FuTenFactors.lean) · [`Ready.radius`](../Torsion/FuTenRadius.lean) |
| All ten matches at order thirty | [`all_thirty`, `thirty`](../Torsion/FuTenPairs.lean) |
| Order forty-two and the six-entry column | [`twenty_one`, `six_class`](../Torsion/FuTenTwentyOne.lean) |
| Infinite inequivalence at size eight | [`Fits`, `infinite_eight`](../Torsion/FuTenInfinite.lean) |

The finite-order relation in Section 1 allows rotations and output inversion. The last theorem uses a larger equivalence group on input sets, permitting a field automorphism followed by a projectivity. See the [verification guide](../../VERIFICATION.md) for the scope of the checks.
