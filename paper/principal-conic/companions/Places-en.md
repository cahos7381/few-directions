# Strict expansion of roots of unity by a projective map

*Few Directions Project · Research draft*

[Proof guide](../Guide.md) · [Companion results](../README.md#companion-results) · [Verification](../../../VERIFICATION.md)

Let $v$ be a Krull valuation of $\mathbb C$, written multiplicatively. A complex projective map takes a finite list of roots of unity to another such list. Suppose it multiplies every pairwise distance by the same factor greater than one. We determine the maximum number of points for every residue characteristic and the orders of roots of unity at which this maximum is attained. The largest possible sample has five points. Every such sample has a distinguished pair whose simultaneous antipode lies on the same projective graph. In residue characteristic two the maximum is four, and three explicit families give all maximizers. The arguments work for value groups of arbitrary rank.

## 1. Precise problem and conclusions

Write $v:\mathbb C\to\Gamma\cup\{0\}$ for a valuation with $\Gamma$ a totally ordered multiplicative abelian group. Thus $v(xy)=v(x)v(y)$, $v(x+y)\le\max(v(x),v(y))$, and $v(x)=0$ exactly when $x=0$. Let $\kappa$ be its residue field and $p=\operatorname{char}\kappa$, possibly zero. We require the value group used for the expansion factors to contain an element strictly between zero and one. This harmless qualification matters for a singleton if the group is trivial.

For $h\ge1$ put $\mu_h=\{x:x^h=1\}$. Consider a finite set $T$ of labels, two injective lists $X_i,Y_i\in\mu_h$ indexed by $T$, and one proper fractional linear map $F$ satisfying $F(X_i)=Y_i$. Proper means the defining matrix is invertible. We call this a **strict expansion** if for each $i$ there is a $c_i$ with $0<c_i<1$ such that
$$
 v(X_i-X_j)=c_i\,v(Y_i-Y_j)\qquad (j\in T). \tag{1}
$$
Whenever $i\ne j$, symmetry gives $c_i=c_j$ by cancellation. Thus a common $c$ works, and the expansion factor is $c^{-1}$. We retain (1) because it occurs directly in applications. The theorem concerns exact ratios. An arbitrary strict inequality of distances without a common ratio would be a different question.

We exclude the maps $z\mapsto\lambda z$ and $z\mapsto\lambda/z$. If either takes a root of unity to a root of unity then $v(\lambda)=1$, and all pairwise distances on roots of unity are preserved. Thus excluding them does not affect any strictly expanding sample with at least two points.

**Theorem 1 (maximum and ambient orders).** For a fixed valuation with the given residue characteristic, let $M$ be the maximum of $|T|$ over all $h$ and all such projectivities. A sample of size $M$ occurs in $\mu_h$ exactly for the orders in the rightmost column.

| Residue characteristic | $M$ | Orders attaining $M$ |
|---|---:|---|
| 0 | 1 | All $h\ge1$ |
| 2 | 4 | $12\mid h$ |
| 3 | 3 | $3\mid h$ and $h\ge9$ |
| $p\ge5$ | 5 | $6p\mid h$ |

These are statements for each valuation, including valuations which on $\mathbb Q$ are trivial. In residue characteristic zero any one point works if a strict factor exists in the chosen group. With a trivial value group even the existential condition on a factor in (1) fails for nonempty samples. The order $h$ is a common ambient order. The points need not be primitive.

**Theorem 2 (five points).** Up to relabelling and dividing the input and output lists by the two coordinates of one pair, all five-point strict expansions have the following form. Let $\omega$ be a primitive third root of unity. Choose $d>0$ coprime to six and $u\in\mu_d$ with $u\ne1$ and $v(u-1)<1$. Put $b=u$ or $u^{-1}$. The pairs are
$$
\begin{array}{c|ccccc}
 X&1&u^{-3}&u^3&u&u^{-1}\\
 Y&1&\omega b&\omega^2/b&-\omega/b&-\omega^2 b .
\end{array} \tag{2}
$$
Conversely each choice gives a strict expansion in $\mu_{6d}$ with $c=v(u-1)$. The normalized projectivity also takes $-1$ to $-1$.

**Corollary 3 (no simultaneous antipode).** If $F(-X_i)\ne -Y_i$ for every $i$ in a strictly expanding sample, there are at most four pairs. It suffices that the antipodes be absent from the projective graph at the specified inputs. In (2) the additional pair $(-1,-1)$ is outside the sample.

A characterization of all four-point equality cases at the dyadic place follows. Use $\tau(x)=x+x^{-1}$ on nonzero complex numbers.

**Theorem 4 (residue characteristic two).** Suppose $v(2)<1$. After the same normalization as in Theorem 2, all four-point strict expansions have the form
$$
\begin{array}{c|cccc}
 X&1&dr&ar&ad\\
 Y&1&st&\omega t&\omega s .
\end{array} \tag{3}
$$
Here $\omega$ is a primitive third root of unity, $k\ge0$, $N=2^k$, and
$$
 a^{2N}=s^{2N}=-1,\qquad r^{2N}=t^{2N}=1,\qquad d^N=-r^N. \tag{4}
$$
In particular $d^{2N}=1$. Put $A=\tau(a)$, $D=\tau(d)$, $R=\tau(r)$, $S=\tau(s)$, $U=\tau(t)$, $A_2=\tau(a^2)=A^2-2$. Require one of the following three rows. The sign $\epsilon$ is $1$ or $-1$ and is shared across a row.

| Family | Conditions |
|---|---|
| I | $S=\epsilon A$, $R=2\epsilon$, $U=-2$, $D=\epsilon A_2$ |
| II | $S=\epsilon A$, $D=-2\epsilon$, $R=-\epsilon A_2$, $U=A_2$ |
| III | $U=R=0$, $D=-AS$ |

Conversely every row satisfying (4) yields four distinct pairs, on a proper nonmonomial projective graph, with the strict expansion (1) at every dyadic valuation. They lie in $\mu_{12N}$. The parameters describe the possibilities up to the indicated choices of normalizing pair and labelling. No uniqueness of that description is asserted.

For example $k=0$, $a=i$, $d=-1$, $r=1$, $s=-i$, $t=-1$ give
$$
 (1,-1,i,-i)\longmapsto(1,i,-\omega,-i\omega).
$$
The inputs have two opposite pairs. Their within-pair distances are $v(2)$, and their cross-pair distances are $v(i-1)$, whose square is $v(2)$. The output distances in the two groups are $v(i-1)$ and 1 respectively.

The proofs below include the valuation, projective and order arguments. Section 10 gives the formal declarations.

## 2. Local spacing of torsion points

Every root of unity is a valuation unit. Thus the output distances are at most one and every input distance is strictly less than one. All the inputs reduce to a common nonzero element of $\kappa$.

If a nontrivial $h$th root $z$ satisfies $v(z-1)<1$, reduction of $1+z+\dots+z^{h-1}=0$ gives $h=0$ in $\kappa$. Consequently a sample of at least two points forces $p>0$ and $p\mid h$, on taking the ratio of two inputs. This proves the upper bound for $p=0$. A singleton $(1,1)$ on $F(z)=2z-1$ gives equality.

### 2.1. Odd residue characteristic

For any $\alpha\le1$, the subset
$$
 H_\alpha=\{z\in\mu_h:v(z-1)\le\alpha\}
$$
is a multiplicative subgroup and hence equals $\mu_m$ for some $m\mid h$. The subgroup assertion follows from $xy-1=(x-1)y+(y-1)$ and $v(y)=1$.

Assume $v(2)=1$. If $\alpha<\beta\le1$ are distances between points of $\mu_h$, then
$$
 \alpha<\beta^2. \tag{5}
$$
For $\beta=1$ this is immediate. For $\beta<1$ we have $H_\alpha=\mu_m\subsetneq\mu_n=H_\beta$. Write $n=km$. The root $-1$ is absent from $H_\beta$, so $k\ge3$. Write $\alpha=v(z-1)$ with $z\in\mu_m$, and choose $t\in\mu_n$ with $t^k=z$. Every $\zeta\in\mu_k$ lies in $H_\beta$. Therefore
$$
 \alpha=v(t^k-1)=\prod_{\zeta\in\mu_k}v(t-\zeta)\le\beta^k<\beta^2.
$$

**Lemma 5 (uniform distances).** Under (1) with $v(2)=1$, all distances between distinct inputs are equal. All distances between distinct outputs are also equal.

*Proof.* Suppose two positive output distances satisfy $e_1<e_2$. The input distances are $ce_1,ce_2$. Apply (5) to $ce_1<e_1$ and to $ce_1<ce_2$. We obtain $ce_1<e_1^2$ and $ce_1<c^2 e_2^2\le c^2$. The first requires $c<e_1$ and the second $e_1<c$. $\square$

If $p$ is odd the common input distance $\alpha<1$ allows at most $p$ points. For a nontrivial sample write $H_\alpha=\mu_n$. The reduction of the geometric sum for any nonidentity element, using exponent $n$, gives $p\mid n$. Write $n=pm$. Every $z\in\mu_m$ has $v(z-1)\le\alpha^p<\alpha$ by the product argument above. Divide the inputs by one selected input and raise to the $m$th power. The result lies in $\mu_p$ and is injective, since a collision would put the ratio of two inputs in $\mu_m$. This proves the bound three for $p=3$. These arguments through Lemma 5 and the bound by $p$ require only the metric conditions on two lists, with no projectivity.

### 2.2. Residue characteristic two

If $v(2)<1$ and $x,y$ are distinct roots with $\alpha=v(x-y)<1$, there is a unique $j\ge0$ such that
$$
 (x/y)^{2^j}=-1,\qquad \alpha^{2^j}=v(2). \tag{6}
$$
Indeed $x/y$ has order a power of two, since its reduction is one and any nontrivial odd-order component is impossible by the geometric sum argument. At the last stage of repeated squaring the quotient is $-1$. For $z=x/y$ before that stage, $v(z^2-1)=v(z-1)v(z+1)$ and $v(z+1)<1$. By backwards induction $v(z^2-1)\ge v(2)$, so $v(z-1)>v(2)$ and $v(z+1)=v(z-1)$. The distance squares at every step up to the last stage, proving (6).

Two consequences are that distinct positive distances $\alpha<\beta\le1$ obey $\alpha\le\beta^2$, and that there is no equilateral triple at a distance less than one. Indeed the common power in (6) would make every pair in the triple opposite.

If two positive output distances satisfy $e_1<e_2$, the weak form of the proof of Lemma 5 gives $ce_1\le e_1^2$ and $ce_1\le c^2 e_2^2\le c^2$. Thus $e_1=c$ and $e_2=1$. There cannot be three distinct positive output distances. Partition the outputs by whether they have the same residue. Three points in one residue class would give an equilateral input triple. So would one representative from each of three classes. Each class and the number of classes are therefore at most two. This proves the upper bound four without projectivity.

At equality the output classes have sizes two and two. Within a class the output and input distances are $c,c^2$ respectively. Between classes they are $1,c$. By (6) there is a $k\ge0$ such that $(c^2)^{2^k}=v(2)$. This is the integer $k$ in (4).


## 3. Reduction at odd residue characteristic

We may now take $v(2)=1$. We seek the bound five and all cases of equality. Restrict to a sample of at least five points. In view of Section 2 its residue characteristic is at least five.

### 3.1. Two projectivities and the half-order signs

There are two observations about Galois powering. For $(e,h)=1$, the map $x\mapsto x^e$ on $\mu_h$ extends to an automorphism of $\mathbb C$. Applying it to the coefficients of $F$ gives a projectivity taking $X_i^e$ to $Y_i^e$. We make no assumption that this automorphism preserves $v$.

First, a nonmonomial projectivity cannot take five distinct elements of a group of odd order to five elements of the same group. The squaring automorphism gives a transformed map $G$ taking $X_i^2$ to $Y_i^2$. Clearing denominators in $F(z)^2=G(z^2)$ gives a polynomial of degree at most four with five distinct zeros. The identity would imply $F(-z)=F(z)$ or $F(-z)=-F(z)$ identically. The first is impossible for an invertible map, and the second forces a monomial or a reciprocal monomial.

Second, in our expanding situation even **four** pairs are impossible if both $X_i\mapsto Y_i$ and $X_i^2\mapsto Y_i^2$ are projective on those pairs. For four distinct labels, cross-multiply the two cross-ratio identities. Cancel the nonzero first differences in the second identity using the first one and subtract the common term. This gives
$$
\begin{split}
 &(X_1-X_2)(X_3-X_4)(Y_1+Y_4)(Y_2+Y_3)\\
 &\qquad=(Y_1-Y_2)(Y_3-Y_4)(X_1+X_4)(X_2+X_3).
\end{split} \tag{7}
$$
All input sums in (7) have valuation one, since the inputs have the same nonzero residue and the residue characteristic is odd. The output sums have valuation at most one. Equation (1) thus makes the valuation of the left side strictly smaller than that of the right. This argument avoids division by sums of roots.

Write $h=2m$. All $X_i^m$ have the same sign $s\in\{1,-1\}$, since their residues agree. Put $t_i=Y_i^m\in\{1,-1\}$.

* If $m$ is even, use the exponent $m+1$ coprime to $2m$. The transformed correspondence is $sX_i\mapsto t_iY_i$. Three or more outputs have a common sign $t$. On those three pairs the transformed map, after absorbing $s,t$, agrees with the original one. Three pairs determine a projectivity. It follows that $t_i=t$ for every $i$. Divide each list by one of its entries to place both in $\mu_m$. Distances and nonmonomiality are preserved. Repeat as needed.
* Once $m$ is odd, use the exponent $m+2$, again coprime to $2m$. The transformed correspondence is $sX_i^2\mapsto t_iY_i^2$. By (7) at most three labels can have either sign.

Thus there are at most six pairs. If there are five or six, multiply the output list by $-1$ if necessary to arrange three positive signs and two or three negative signs. The output residues are all distinct. Indeed opposite signs force distinct residues, and one such pair suffices by Lemma 5.

### 3.2. A cubic over the residue field

We explain how the output residues are forced into one coset of the sixth roots of unity. Write the cross ratio in the convention
$$
 [a,b;c,d]=\frac{(a-c)(b-d)}{(a-d)(b-c)}.
$$
Apply it to the original and Galois-transformed lists of Section 3.1. For any four labels,
$$
 \frac{[sX_1^2,sX_2^2;sX_3^2,sX_4^2]}{[X_1,X_2;X_3,X_4]}
 =\frac{(X_1+X_3)(X_2+X_4)}{(X_1+X_4)(X_2+X_3)}.
$$
The right side has residue one. We have cancelled the small input differences before reducing. The corresponding quotient for the output list equals this same number by projectivity. Write $\lambda_i$ for the residue of $Y_i$. The $\lambda_i$ are distinct, and their powers by the exponent $m+2$ are distinct since each has order dividing $2m$. We conclude that the correspondence
$$
 \lambda_i\longmapsto t_i\lambda_i^2 \tag{8}
$$
preserves every cross ratio in the residue field. We can apply the same argument to the powered lists once more. Their inputs still have a common nonzero residue, their outputs have distinct residues, and the signs $t_i$ are unchanged because $m+2$ is odd. Only these facts and projectivity are needed on the second pass.

Let $a,b,c$ be the positive-sign residues and $d,e$ the first two negative-sign residues. Write
$$
 S=a+b+c,\qquad U=ab+ac+bc,\qquad V=abc.
$$
The identity $[a,b;c,d]=[a^2,b^2;c^2,-d^2]$, after clearing denominators and cancelling the nonzero factors from $a,b,c$, gives
$$
 d^3-Sd^2-Ud+V=0. \tag{9}
$$
The same holds for $e$. Put $f=S-d-e$. If there is a sixth point this is its residue. In either case $d,e,f$ are the three roots of the cubic, with multiplicity. Thus
$$
 d+e+f=S,\qquad de+df+ef=-U,\qquad def=-V. \tag{10}
$$

Apply (9) and (10) after (8). The new third negative root, even if it was supplied algebraically, is $-f^2$, by the product identity and $de\ne0$. The equality of the sums becomes
$$
 S^2-2U=-(S^2+2U),
$$
so $S=0$. The pair sums on the two sides now both equal $U^2$ but have opposite signs. Hence $U=0$. The positive residues all have cube $V$ and the negative residues all have cube $-V$. All five or six output residues therefore have the same sixth power.

## 4. Lifting the residues and excluding six points

Let the kernel of reduction on $\mu_{2m}$ be $\mu_d$. This is a group of order a power of $p$, possibly one, by the geometric sum argument, so $(d,6)=1$. Divide the input list by any input and the output list by any output. Each input then belongs to $\mu_d$ and each output has sixth power in $\mu_d$. Consequently the outputs have unique representations $\alpha u$ with $\alpha\in\mu_6$ and $u\in\mu_d$. The labels $\alpha$ must be distinct because the output residues are distinct. The description as a product follows from coprimality, whether or not the two factors were originally specified.

If one label is missing, rotate the output list by a sixth root so that the missing label is $-1$. Fix a primitive cube root $\omega$ and write the outputs as
$$
 \begin{array}{ccc}
 a&\omega b&\omega^2c\\
 -r&-\omega s&-\omega^2t
 \end{array} \qquad(a,b,c,r,s,t\in\mu_d). \tag{11}
$$
In the five-point case the entry $-r$ is initially absent. We show how its coefficient is determined algebraically. This step concerns the values in $\mathbb C$.

### 4.1. The three pairs in (11)

Take a cyclotomic automorphism $\sigma$ fixing $\mu_d$ and sending $\omega$ to $\omega^2$. The projectivity $G=\sigma(F)\circ F^{-1}$ takes $qU$ to $q^2U$ at the displayed points, for $q=1,\omega,\omega^2$, where $U$ includes the sign and belongs to $\mu_d$ or $-\mu_d$. Indeed the corresponding inputs are fixed by $\sigma$. Write the graph of $G$ as
$$
 (Ax+B)y=Cx+D.
$$
For each $q$, the possible $U$ satisfy
$$
 A U^2+(Bq^2-Cq)U-D=0. \tag{12}
$$
The columns $q=\omega,\omega^2$ each contain two distinct values. If $A=0$, both linear polynomials would vanish identically, forcing $D=0$ and $B=C=0$, impossible. Thus $A\ne0$. The products of roots of the two quadratics give $bs=ct=D/A$. If $-r$ was missing, put $r=bs/a$. It belongs to $\mu_d$, and $-r$ is the other root in the first column. Summing the three equations for the sums of roots gives
$$
 ar=bs=ct,\qquad a+b+c=r+s+t. \tag{13}
$$

Any two triples of elements of $\mu_d$ with equal sum have equal product. To see this, squaring is a cyclotomic automorphism, so the sums of squares also agree. Hence the second elementary symmetric functions agree. The common sum is nonzero because three unit vectors summing to zero would have ratios of order three, impossible for $3\nmid d$. The second elementary symmetric function is the product times the conjugate of the sum. This proves equality of the products, and hence equality of the two multisets of roots.

Apply this to (13). The involution $z\mapsto ar/z$ permutes the multiset $\{a,b,c\}$. It has a fixed element because the multiset has odd size, and a unique possible fixed value in $\mu_d$ because the squaring map there is injective. Up to which column is fixed, the other two values are interchanged. The case of three equal values is allowed in this description.

### 4.2. A harmonic obstruction

If a fixed column were fully present, the outputs would include $y,-y$ and two other distinct values $z,w$ with $zw=y^2$. For example if the second column is fixed then $b=s$ and $ac=b^2$, so $a\cdot\omega^2c=(\omega b)^2$. These four points are harmonic. Their four distinct preimages in $\mu_d$ would satisfy
$$
 (A-X)(B-Y)=-(A-Y)(B-X). \tag{14}
$$
Apply the squaring automorphism to (14). Dividing the two identities after factoring the differences of squares yields
$$
 (A+X)(B+Y)=(A+Y)(B+X).
$$
This forces $(A-B)(X-Y)=0$, a contradiction.

In particular six pairs are impossible. With five pairs the fixed column must be the one with the missing negative entry. We have proved
$$
 r=a,\qquad s=c,\qquad t=b,\qquad a^2=bc. \tag{15}
$$


## 5. From five pairs to the explicit map

The involution $y\mapsto a^2/y$ fixes $a$ and exchanges the two positive and the two negative noncentral outputs in (11), by (15). Pull it back through $F$. The resulting projectivity permutes five distinct elements of $\mu_d$. Because $d$ is odd, the first observation in Section 3.1 forces it to be a monomial or a reciprocal monomial. It fixes the preimage $x$ of $a$ and interchanges other pairs. It must therefore be $z\mapsto x^2/z$. Its second fixed point is $-x$, and the other fixed point on the output side is $-a$. Thus $F(-x)=-a$.

Normalize by dividing the two lists by $x,a$. The graph now contains $(1,1)$ and $(-1,-1)$, of which only the first is a sample point. Put $B=b/a$. Denote by $V,U$ the inputs going to $\omega B,-\omega/B$ respectively. All three of $B,V,U$ lie in $\mu_d$ and $U\ne1$. The involution just proved determines the two remaining pairs by reciprocation. The cross ratio with the two fixed points reduces, using $\omega^2+\omega+1=0$, to
$$
 VUB^2+VU+BU=B^2+1+BV. \tag{16}
$$
Apply the equal-triple-products observation of Section 4.1 again. The products in (16) give $V^2 U^3 B^3=V B^3$, or $V=U^{-3}$. Substitution and clearing denominators give
$$
 (U^2-1)(B-U)(BU-1)=0.
$$
Since $U\ne1$ and $d$ is odd, $B=U$ or $U^{-1}$. All input ratios are in the kernel of reduction, so $v(U-1)<1$. This is precisely (2) with $u=U$, $b=B$. It proves necessity in Theorem 2 and Corollary 3.

### 5.1. Converse and distance calculation

Take any parameters in Theorem 2. Since $u\in\mu_d\setminus\{1\}$ and $v(u-1)<1$, the residue characteristic divides $d$ and is at least five. Write
$$
 L=\omega+bu,\qquad M=\omega u+b,\qquad
 F(X)=\frac{MX-L}{M-LX}.
$$
The relation $(b-u)(bu-1)=0$ gives the second pair of (2) by substitution. The fourth pair follows directly. Their reciprocals give the third and fifth. The map fixes $1,-1$. To check that these equations define a proper projectivity, reduce the parameters. The elements $u,b$ have residue one, and $\omega$ reduces to a primitive third root because the residue characteristic is different from three. Thus $v(L)=v(M)=1$. Also
$$
 M-L=(\omega-b)(u-1),\qquad M+L=(\omega+b)(u+1).
$$
Consequently $v(M^2-L^2)=v(u-1)=c>0$. Both $M,L$ are nonzero, so the map is nonmonomial. Its five inputs are distinct, since the order of $u$ exceeds one and is coprime to six.

For the listed pairs, $v(1+X)=v(1+Y)=1$. Indeed the input residues are one and the output residues are the five sixth roots other than $-1$. The identity
$$
 (M-LX)(1+Y)=(M-L)(1+X)
$$
shows that $v(M-LX)=c$ throughout the sample. Taking differences in the projective graph gives
$$
 (M^2-L^2)(X_i-X_j)
 =(M-LX_i)(M-LX_j)(Y_i-Y_j),
$$
so (1) follows. The coordinates have orders dividing $6d$. This proves Theorem 2.

### 5.2. Which orders allow five?

If all original coordinates lie in $\mu_h$, the coordinates of (2) do too, since the normalization divides by the coordinates of an actual pair. The product of the outputs $\omega b$ and $-\omega/b$ is $-\omega^2$, a primitive sixth root. Thus $6\mid h$. Section 2 gives $p\mid h$, proving $6p\mid h$ when $p\ge5$.

Conversely if $6p\mid h$ choose $u$ primitive of order $p$ and $b=u$ in (2). The reduction of $u$ is one because in characteristic $p$ the equation $Z^p=1$ has only the root one. The construction with $d=p$ works in $\mu_h$. In particular there are five-point samples at order thirty.

## 6. Residue characteristic three

The upper bound three follows from Section 2.1. We already know $3\mid h$ for any nontrivial sample. If $h<9$, then $h=3$ or 6, and we may work in $\mu_6$. The three input cubes are all the same sign because the input residues agree. Two of the three output cubes have the same sign as each other. For distinct unit roots $x,y$ with $x^3=y^3$, the quotient $z=x/y$ is a primitive cube root and
$$
 (z-1)^2=-3z,\qquad v(x-y)^2=v(3).
$$
This applies to the selected output pair and its corresponding input pair, contradicting strict expansion.

For sufficiency let $3\mid h$, $h\ge9$. We use the lists
$$
 (1,w,w^2)\longmapsto(1,z,z^2),\qquad w\ \text{primitive of order three}.
$$
The three distinct points on each side determine a projectivity. The input distances are all $v(w-1)$. Choose $z$ so all output distances are $v(z-1)>v(w-1)$, making (1) automatic. A monomial or reciprocal monomial could not do this.

* When $9\mid h$, take $z$ primitive of order nine and $w=z^3$. The residue of $z$ is one, so $v(z+1)=1$ and $v(z^2+z+1)<1$. The choice works by factoring $z^2-1$ and $z^3-1$.
* Otherwise write $h=3m$ with $m\ge4$ and $3\nmid m$. Take $z$ primitive of order $m$. Neither $z$ nor $z^2$ has residue one by the geometric sum argument. The output distances are all one and the input distances are strictly smaller.

This proves the third row of Theorem 1. More generally any two equilateral triples of distinct roots with strictly larger common distance on the output side give an expansion by projective interpolation. Lemma 5 gives the converse in odd residue characteristic.


## 7. Dyadic normalization

Assume $v(2)<1$ and that there are four pairs. Use the two output residue classes of Section 2.2. Normalize at a pair in the first class and list the pairs in order by classes.
$$
 (1,x,y,z)\longmapsto(1,u,b,f).
$$
With $N=2^k$ as in Section 2.2, formula (6) gives
$$
 x^N=(z/y)^N=-1,\qquad y^{2N}=-1,\qquad
 u^{2N}=(f/b)^{2N}=-1,\qquad v(b-1)=1. \tag{17}
$$
Take $d^2=xz/y$, $r=x/d$, $a=z/d$. Then $x=dr$, $y=ar$, $z=ad$, with $r^{2N}=d^{2N}=1$, $d^N=-r^N$ and $a^{2N}=-1$. Similarly take $s^2=uf/b$, $t=u/s$, $w=f/s$. Thus $u=st$, $b=wt$, $f=ws$, with $s^{2N}=-t^{2N}$ and $s^{4N}=t^{4N}=1$. The element $w$ is a root of unity. Interchanging the last two pairs exchanges $d,r$ and $s,t$, so we can require $t^{2N}=1$. This gives (4). Since $t$ has order a power of two it reduces to one. Accordingly $v(w-1)=1$.

### 7.1. The factor of order three

The cross-ratio identity on the four pairs is
$$
 (1-x)(y-z)(1-b)(u-f)=(1-u)(b-f)(1-y)(x-z).
$$
Use
$$
 (1-dr)(ar-ad)=adr(D-R),\qquad
 (1-ar)(dr-ad)=adr(A-R),
$$
and the corresponding identities for the outputs. After cancellation the identity is
$$
 (D-R)(\tau(w)-U)=(S-U)(A-R). \tag{18}
$$
We have $D\ne R$. Otherwise $d=r$ or $d=r^{-1}$, which conflicts with $d^N=-r^N$ and $r^{2N}=1$. Hence $\tau(w)$ is fixed by every automorphism fixing $\mu_{4N}$.

Write the order of $w$ as $2^i j$ with $j$ odd. Take a cyclotomic automorphism fixing both $\mu_{4N}$ and $\mu_{2^i}$ and squaring $\mu_j$. Such an automorphism exists by the Chinese remainder theorem. It must send $w$ to $w$ or $w^{-1}$ because it fixes $\tau(w)$. It cannot fix $w$, since then the odd part would equal its own square and $w$ would have order a power of two. This contradicts $v(w-1)=1$. Thus $w$ goes to $w^{-1}$. Its component of order a power of two equals its inverse and its odd component equals its inverse after squaring. Hence $w^6=1$. Since $w\ne\pm1$, either $w$ or $-w$ is a primitive cube root. Simultaneously changing the signs of $w,s,t$ keeps the pairs unchanged and preserves (4). We may take $w=\omega$ primitive of order three.

Equation (18) now becomes
$$
 (D-R)(1+U)=(U-S)(A-R). \tag{19}
$$

## 8. Solving the dyadic trace equation

The automorphism of $\mu_{4N}$ with exponent $2N+1$ negates $a,s$ and fixes $d,r,t$. Taking the sum and difference of (19) and its conjugate yields
$$
 AU+SR=0,\qquad D(1+U)=R-AS. \tag{20}
$$
When $k=0$, $A=S=0$, $R=\pm2$, $D=-R$ and $A_2=-2$. Thus $U=-2$, giving Family I with $\epsilon=R/2$.

Suppose $k>0$. Then $N+1$ is odd and gives another automorphism $\sigma$ of $\mu_{4N}$. It satisfies
$$
 \sigma(A)^2=4-A^2,\qquad \sigma(S)^2=4-S^2,\qquad
 \sigma(R)^2=R^2,\qquad \sigma(U)^2=U^2.
$$
Indeed $\sigma(a^2)=-a^2$ and similarly for $s$, whereas each of $r,t$ is sent to itself or its negative. Apply $\sigma$ to $A^2U^2=S^2R^2$ from (20) and add the original equation. This gives $U^2=R^2$.

If $R=0$ then $U=0$ and $D=-AS$, which is Family III. Otherwise write $U=-\epsilon R$. By (20), $S=\epsilon A$. We are left with
$$
 D(1-\epsilon R)=R-\epsilon(A_2+2). \tag{21}
$$
The automorphism $\sigma$ sends $A_2$ to $-A_2$ and acts on $D,R$ by opposite signs since $d^N=-r^N$.

* If $r^N=1$, add (21) to its conjugate to get $R=2\epsilon$. Then $U=-2$ and $D=\epsilon A_2$. This is Family I.
* If $r^N=-1$, the same addition gives $D=-2\epsilon$. Then $R=-\epsilon A_2$ and $U=A_2$. This is Family II.

Conversely direct substitution in each family gives (19), using $A^2=A_2+2$. All trace conditions use elementary equalities on a fixed cyclic group. For example $\tau(v)=\tau(u)$ means $v=u$ or $u^{-1}$. Even in Family III, after $a,s$ have been chosen, $D=-AS$ leaves at most two choices of $d$.

### 8.1. Realization of the dyadic families

Take parameters satisfying (4) and a listed trace pattern. The first input pair $1,dr$ and last pair $ar,ad$ are distinct within their pairs since $(dr)^N=(d/r)^N=-1$. The two pairs have opposite $2N$th powers. Within each output pair the quotient has $2N$th power $-1$, and different output pairs have different residues since $\omega$ stays a primitive cube root. Hence all four coordinates in each list are distinct.

Equation (19) is exactly the cross-ratio identity, so the projectivity interpolating the first three pairs takes the fourth to its prescribed output. For an explicit check write $x=dr,y=ar,z=ad$ and $u=st,b=\omega t,f=\omega s$. Put $P=(1-x)(1-b)$, $Q=(1-u)(1-y)$. The map is
$$
 H(X)=
 \frac{(Pu-Qb)X+Qxb-Pyu}{(P-Q)X+Qx-Py}.
$$
The cross product of the two coefficient rows, up to sign, is $PQ(x-y)(b-u)\ne0$. The pairs $1\mapsto1$, $x\mapsto u$, $y\mapsto b$ hold by construction and $z\mapsto f$ is the cross-ratio identity. The map cannot be monomial or reciprocal monomial, since it fixes 1 and $x^{2N}=1$ while $u^{2N}=-1$.

Let $c=v(a-1)$, so $c^{2N}=v(2)$ by (6). Within the two input pairs the distances are $c^2$, and the four other input distances are $c$. For the outputs the corresponding distances are $c$ and 1. This proves (1) and finishes the converse of Theorem 4.

### 8.2. Which orders allow four?

Because the normalization divides by an actual pair, the coordinates in (3) belong to $\mu_h$ if the original lists did. The element $st$ satisfies $(st)^{2N}=-1$, so it has order $4N$, in particular $4\mid h$. Since $(\omega t)^h=1$ and $t$ has order a power of two, $3\mid h$. Thus $12\mid h$. The example after Theorem 4 is in $\mu_{12}$ and realizes the maximum at every dyadic valuation. This proves the remaining row of Theorem 1.


## 9. A test for chords between two regular polygons

First, the bound in Corollary 3 is exact in every characteristic $p\ge5$. Delete $(1,1)$ from any five-point model (2). For its map $F(X)=(MX-L)/(M-LX)$ we have $M,L\ne0$. If $(X,Y)$ and $(-X,-Y)$ both lie on the graph, addition and subtraction of the equations give $XY=1$ and $X=Y$. Thus $X=\pm1$. Neither input remains after the deletion.

Here is a setting in which the hypothesis of Corollary 3 is automatic. Fix complex numbers $a,b$ with $|a|=|b|=1$ and a pole $P\ne0$ with $|P|\ne1$. The chord involution
$$
 J(x)=\frac{P-x}{1-\overline P x}
$$
takes a point $x$ on the unit circle to the other endpoint of the chord through $P$. This follows by writing the line through $x,y$ on the unit circle as $z+xy\overline z=x+y$. At a tangency the same equation holds with $x=y$. Define
$$
 N_h(P;a,b)=\#\{x\in a\mu_h:J(x)\in b\mu_h\}.
$$
Use the abbreviations $L=v(a)$, $R=v(b)$, $u=v(P)$, $q=v(\overline P)$, $C=qLR$. The valuation need not commute with complex conjugation.

**Proposition 6.** If $L<R$ and $N_h(P;a,b)\ge5$, then
$$
 u=C\ge R. \tag{22}
$$

*Proof.* Put $y_i=J(x_i)$ for the counted endpoints and $X_i=x_i/a$, $Y_i=y_i/b$. The normalized map $X\mapsto J(aX)/b$ is proper since $|P|\ne1$, and nonmonomial since $P\ne0$. We have $v(x_i)=L$ and $v(y_i)=R$. No sampled pair has its simultaneous antipode on the graph. Indeed the two chord equations with opposite signs would give $x_i+y_i=0$, contradicting $L<R$.

Subtract the equations $P+\overline P x_i y_i=x_i+y_i$ for two chords. This gives
$$
 (x_i-x_j)(1-\overline P y_j)=(y_j-y_i)(1-\overline P x_i).
$$
Neither factor of the form $1-\overline P z$ vanishes. Taking values gives
$$
 v(X_i-X_j)L\,v(1-\overline P y_j)
   =v(Y_i-Y_j)R\,v(1-\overline P x_i). \tag{23}
$$
If $u<R$, the equation $(1-\overline P x_i)y_i=P-x_i$ implies $v(1-\overline P x_i)<1$, so $qL=1$ and $qR>1$. Hence $L\,v(1-\overline P y_j)=LqR=R$. Equation (23) proves (1), contradicting Corollary 3. If $C<R$, we have $qL<1$, so $v(1-\overline P x_i)=1$ and $L\,v(1-\overline P y_j)\le\max(L,C)<R$. Now (23) proves (1) with the coordinates interchanged, again impossible.

Consequently $u,C\ge R$. Their corresponding terms in the chord equation sum to an element of value $R$. If the two terms had different values, their sum would have value $\max(u,C)>R$. Thus $u=C$, proving (22).

Swapping the two polygons preserves the count because $J$ is an involution. The proposition therefore applies whenever their two values differ. For example, given several phases $a_i$, all layer pairs with unequal values carrying at least five chords have the same product $v(a_i)v(a_j)=v(P)/v(\overline P)$. This conclusion can be applied independently at several places.

## 10. Formal verification and context

The main Lean 4 entry points use the namespace `Directions.BandGap.Lift.HalfFan.Residue`. The following imports cover all results of this note.

```lean
import Lift30.Pencils.HalfPlaces
import Lift30.Pencils.HalfAvoidFour
import Lift30.Pencils.HalfMixedFour

open Directions.BandGap.Lift.HalfFan.Residue

#print axioms Expands.place_bound
#print axioms order_iff
#print axioms best
#print axioms Expands.pentagonal
#print axioms Seed.sample
#print axioms Seed.expands
#print axioms Expands.no_antipode
#print axioms Seed.four
#print axioms Dyad.classify
#print axioms Dyad.Pattern.realize
#print axioms Row.four
```

The graph predicate `Directions.Torsion.Form.Holds` encodes $(A X+B)Y=C X+D$. Its nondegeneracy and nonmonomial hypotheses are `Proper` and `Mixed`. The record `Directions.BandGap.Lift.Fu.Sample` packages this graph condition with injectivity and membership in the prescribed root group. The valuation hypothesis (1) is `Expands`. In the code the group with zero is a single type and `κ v` denotes the residue field. The integer functions `maximum` and `allowed` give the two right columns of Theorem 1.

| Result | Lean declarations or modules |
|---|---|
| Theorem 1 | `Expands.place_bound`, `order_iff`, `best` and `empty_value_group` in [`HalfPlaces`](../../../Lift30/Pencils/HalfPlaces.lean) |
| Spacing and small characteristics | [`HalfSpacing`](../../../Lift30/Pencils/HalfSpacing.lean), [`HalfSeparated`](../../../Lift30/Pencils/HalfSeparated.lean), [`HalfDyadic`](../../../Lift30/Pencils/HalfDyadic.lean), [`HalfExpand`](../../../Lift30/Pencils/HalfExpand.lean), `Expands.equidistant` and `Expands.prime_bound` in [`HalfEquidistant`](../../../Lift30/Pencils/HalfEquidistant.lean) |
| Characteristic three and ambient orders | [`HalfPrimePower`](../../../Lift30/Pencils/HalfPrimePower.lean), [`HalfPrimeOrders`](../../../Lift30/Pencils/HalfPrimeOrders.lean), [`HalfTriple`](../../../Lift30/Pencils/HalfTriple.lean), [`HalfTernary`](../../../Lift30/Pencils/HalfTernary.lean) |
| Odd-characteristic reduction | [`HalfDifference`](../../../Lift30/Pencils/HalfDifference.lean), [`HalfSix`](../../../Lift30/Pencils/HalfSix.lean), [`HalfCrossRed`](../../../Lift30/Pencils/HalfCrossRed.lean), [`HalfFrame`](../../../Lift30/Pencils/HalfFrame.lean), [`HalfCubicRed`](../../../Lift30/Pencils/HalfCubicRed.lean), [`HalfMissingCubic`](../../../Lift30/Pencils/HalfMissingCubic.lean) |
| Lifting and exclusion of six | [`HalfKernel`](../../../Lift30/Pencils/HalfKernel.lean), [`HalfStrands`](../../../Lift30/Pencils/HalfStrands.lean), [`HalfNormalize`](../../../Lift30/Pencils/HalfNormalize.lean), [`HalfReflection`](../../../Lift30/Pencils/HalfReflection.lean), [`HalfHooks`](../../../Lift30/Pencils/HalfHooks.lean), [`HalfPermutation`](../../../Lift30/Pencils/HalfPermutation.lean), [`HalfHarmonic`](../../../Lift30/Pencils/HalfHarmonic.lean), [`HalfAntipode`](../../../Lift30/Pencils/HalfAntipode.lean) |
| Theorem 2, necessity | [`HalfQuintic`](../../../Lift30/Pencils/HalfQuintic.lean), [`HalfDiagram`](../../../Lift30/Pencils/HalfDiagram.lean), [`HalfPentagon`](../../../Lift30/Pencils/HalfPentagon.lean), [`HalfShape`](../../../Lift30/Pencils/HalfShape.lean), `Expands.five` and `Expands.pentagonal` in [`HalfStrict`](../../../Lift30/Pencils/HalfStrict.lean) |
| Theorem 2, converse | `Seed.sample`, `Seed.expands`, `sharp` in [`HalfSharp`](../../../Lift30/Pencils/HalfSharp.lean) |
| Corollary 3 and sharpness | `Expands.no_antipode`, `Seed.four` |
| Theorem 4, necessity | [`HalfDyadTrace`](../../../Lift30/Pencils/HalfDyadTrace.lean) through [`HalfDyadClass`](../../../Lift30/Pencils/HalfDyadClass.lean), culminating in `Dyad.classify` |
| Theorem 4, converse | [`HalfDyadInterpolate`](../../../Lift30/Pencils/HalfDyadInterpolate.lean), [`HalfDyadRoot`](../../../Lift30/Pencils/HalfDyadRoot.lean), [`HalfDyadSpread`](../../../Lift30/Pencils/HalfDyadSpread.lean), `Dyad.Pattern.realize` and `Dyad.sharp` in [`HalfDyadSharp`](../../../Lift30/Pencils/HalfDyadSharp.lean) |
| Proposition 6 | `Row.chart`, `Row.chord_difference`, `Row.inflates`, `Row.deflates`, `Row.no_opposite`, `Row.four` |

Theorems 1, 2 and 4, Corollary 3 with the four-point construction, and Proposition 6 are all formalized. The Lean statements describe normalized lists via finite sets of pairs or equivalent witnesses. The interpretations in terms of expansion factors, Euclidean chords and simultaneous use of (22) are explanatory consequences. The axiom checks above report only `propext`, `Classical.choice` and `Quot.sound`. They check the formal statements. The identification of those statements with the prose is subject to mathematical review.

The ambient problem of counting torsion pairs on nonmonomial projective graphs has a substantial literature. Hang Fu proved the sharp maximum of fourteen and classified the longest lists up to the equivalences there. See [*Projective Equivalence for the Roots of Unity*, Theorem 3](https://arxiv.org/pdf/1905.01510#page=1). David Hubbard gives an elementary treatment of the bound eighteen in [*Roots of unity and projective equivalence*](https://arxiv.org/abs/2410.17412). Here the extra constraint is the common valuation ratio in (1). The argument uses power conjugation and projective interpolation without invoking the classification of fourteen-point configurations. No claim of bibliographic priority is intended.

**Contributions and status.** This research draft belongs to the [Few Directions Project](https://github.com/cahos7381/few-directions). [cahos7381](https://github.com/cahos7381) initiated the project and directs the research. OpenAI Codex developed the proofs and their Lean formalization and prepared this text during the collaboration. The exposition is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) and the code under [Apache 2.0](https://www.apache.org/licenses/LICENSE-2.0).

