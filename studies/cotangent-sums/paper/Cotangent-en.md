# Four representations by sums of cotangents at rational angles

**Few Directions Project** · Research draft · 29 December 2026

**Abstract.** Every nonzero real number has at most four representations as a sum of two cotangents of rational multiples of $\pi$, with the angles in $(0,\pi)$ and unordered. Equality holds precisely for $2$ and $-2$. Equivalently, if a pencil of lines through a point off the unit circle contains a tangent at a root of unity, at most five of its lines meet the circle in roots of unity at both intersections. A tangent counts as one line. We first descend through the powers of two in the order of a polygon. At twice an odd order we apply three successive differences under a cyclotomic automorphism and reduce at a prime over $2$. The second difference gives a cubic test and isolates an exceptional case in which the common sum of the residues belongs to the field of eight elements. The third difference rules out this case. For a regular polygon five lines occur precisely when its order is divisible by $24$ and the two points of tangency are a quarter turn apart.

## 1. The two formulations

Put $\mathcal R=\mathbb Q\cap(0,1)$. For $c\in\mathbb R$ let
$$
 \mathcal C(c)=\{(r,t)\in\mathcal R^2:r\le t,\ \cot(\pi r)+\cot(\pi t)=c\}.
$$
Repetitions within a pair are allowed.

**Theorem 1.** If $c\ne0$, then $|\mathcal C(c)|\le4$. Equality holds if and only if $c=\pm2$. For $c=2$ the four pairs are
$$
 (1/4,1/4),\quad (1/12,5/6),\quad (1/6,5/12),\quad (1/8,5/8).
$$
The map $(r,t)\mapsto(1-t,1-r)$ gives the corresponding pairs for $-2$. At $c=0$ the solutions are exactly the infinitely many pairs $(r,1-r)$ with $0<r\le1/2$ and $r\in\mathbb Q$.

Write $H_h=\{x\in\mathbb C:x^h=1\}$ for $h\ge1$. A line is a contact line of $H_h$ if the two intersections with the unit circle, with multiplicity, both belong to $H_h$. Such a line can be a tangent, a diameter, or another secant. We count a tangent as one line. The following theorem gives the geometric form of the bound and a second restriction useful in counting directions.

**Theorem 2.** Let $p\in\mathbb C$ with $p\ne0$ and $|p|\ne1$.

1. If the pencil through $p$ contains a tangent of $H_h$, it contains at most four contact lines other than diameters, and at most five contact lines in all. Given a tangent at $a\in H_h$, five lines occur if and only if $24\mid h$ and $p\in\{a(1+i),a(1-i)\}$.
2. Ignore diameters. If the remaining endpoints include an antipodal pair, or if there are two tangents, then there are at most four remaining contact lines.

Part 1 also holds when every root of unity is allowed, since any finite collection of lines can be tested in one $H_h$. The same observation applies to part 2.

For a fixed **reduced** denominator $q>2$, Okada's theorem with $k=1$ gives linear independence over $\mathbb Q$ of one cotangent $\cot(\pi a/q)$ for each unit residue $a$ modulo sign. [Okada, *On an extension of a theorem of S. Chowla*, Acta Arithmetica **38** (1981), 341–345](https://doi.org/10.4064/aa-38-4-341-345). It follows that a nonzero sum has at most one representation if both arguments must have that reduced denominator. Indeed the signs of the coefficients recover the two arguments, and cancellation within a pair would give zero. The four pairs in Theorem 1 illustrate the effect of allowing different reduced denominators.

Poonen and Rubinstein count intersection points of diagonals inside a regular polygon. At most seven diagonals can meet at a noncentral interior point. [Poonen and Rubinstein, *The number of intersection points made by the diagonals of a regular polygon*, Section 6](https://math.mit.edu/~poonen/papers/ngon.pdf). In Theorem 2, part 1, the intersection point is exterior, and all secants are counted as complete lines.

Fu bounds by fourteen the size of a nontrivial projective matching between two sets of roots of unity. His proof classifies rational solutions of a cross-ratio equation. [Fu, *Projective equivalence for the roots of unity*, Theorems 3 and 7](https://arxiv.org/pdf/1905.01510). Hubbard gives an elementary eighteen-point estimate by the method of Beukers and Smyth. [Hubbard, *Roots of unity and projective equivalence*, Sections 2–4](https://arxiv.org/pdf/2410.17412). The sign splitting below uses this cyclotomic approach. At the tangency we exploit the additional fixed point and the sum coordinate that it determines. In the broader context of equations among trigonometric values at rational angles, Conway and Jones give a method of reduction to vanishing sums of roots of unity. [Conway and Jones, *Trigonometric Diophantine equations*, Acta Arithmetica **30** (1976), 229–240](https://matwbn.icm.edu.pl/ksiazki/aa/aa30/aa3033.pdf). The proof here uses polynomial identities of bounded degree and no enumeration of vanishing sums.

### 1.1. From a sum to a pencil

For $|x|=|y|=1$ the line through $x,y$, interpreted as the tangent when $x=y$, contains $p$ exactly when
$$
 p+xy\bar p=x+y. \tag{1}
$$
For distinct points this follows by substituting each endpoint in the real line equation. For equal points divide by $x$ to obtain $\Re(p\bar x)=1$. The second intersection is
$$
 y=\tau_p(x)=\frac{p-x}{1-x\bar p}.
$$
The denominator is nonzero on the circle, and $\tau_p$ is an involution. Two distinct lines through $p$ have different products $xy$, since (1) then determines the sum and hence the unordered pair.

A tangent can be moved to $1$ by a rotation through a root of unity. Then $p+\bar p=2$, so $p=1+iu$ with $u\in\mathbb R\setminus\{0\}$. Put $A(x)=(1-x)^{-1}$ for $x\ne1$. Direct multiplication gives, for $x,y\ne1$,
$$
 \begin{aligned}
  p+xy\bar p=x+y
  &\ \Longleftrightarrow\ A(x)+A(y)=D,\\
  D&=\frac{\bar p}{\bar p-1}=1+\frac{i}{u}.
 \end{aligned} \tag{2}
$$
For $x=e^{2\pi i r}$, $A(x)=\tfrac12+\tfrac i2\cot(\pi r)$. Thus the unordered pairs for $c\ne0$ are precisely the contact lines through $1+2i/c$ other than the tangent at $1$. In particular Theorem 2 implies the bound in Theorem 1. The endpoint lists and the equality statement will follow in Section 4.6. For $c=0$, multiplying the equation by $\sin(\pi r)\sin(\pi t)$ gives $\sin(\pi(r+t))=0$, so $r+t=1$.

## 2. Descent through the even orders

For fixed $h,p$ let
$$
 T=\{x\in H_h:\tau_p(x)\in H_h\},\qquad
 E=\{x\in T:\tau_p(x)\ne-x\}.
$$
For a $\tau_p$-stable subset $V$ define
$$
 W(V)=|V|+|\{x\in V:\tau_p(x)=x\}|.
$$
Its lines number $W(V)/2$. There is at most one diameter through $p$, so $W(T)\le W(E)+2$. Call the pencil exceptional at order $h$ if $E\cap(-E)\ne\varnothing$ or if there are two tangents in $E$.

**Lemma 3.** Suppose $h=2m$ with $m$ even. If $W(E)>8$, all elements of $E$ lie in a single coset of $H_m$.

**Proof.** The exponent $m+1$ is coprime to $2m$. Extend the corresponding cyclotomic automorphism to an automorphism $\sigma$ of $\mathbb C$. One can do this by choosing a transcendence basis and extending to the algebraic closure. Write $a=\sigma(p)$ and $b=\sigma(\bar p)$. We use no relation between complex conjugation and $\sigma$.

For the ordered pair $x,y=\tau_p(x)$ give the endpoints the signs $s=x^m$ and $t=y^m$. Each is $1$ or $-1$. Applying $\sigma$ to (1) gives
$$
 a+stxyb=sx+ty. \tag{3}
$$
When $s\ne t$, substituting $y=(p-x)/(1-x\bar p)$ gives the polynomial
$$
 (s\bar p-stb)x^2+(-a\bar p-s+stbp+t)x+(a-tp)=0.
$$
If all coefficients vanished, the first and last would give $b=t\bar p$ and $a=tp$. The middle one would then give $(s-t)(p\bar p-1)=0$, impossible. Thus each of the two mixed classes has at most two ordered endpoints.

A diagonal class with equal signs $s=t$ consists of entire lines. If neither diagonal class contains two different lines, each has weight at most two and the total weight is at most eight. Otherwise choose two distinct lines of one diagonal class, with common sign $t$. Their products are different. Comparing (1) and (3) for these two products gives $a=tp$ and $b=t\bar p$. Every other line must now have the same two signs. Indeed a line of opposite diagonal sign would have $x+y=0$. For mixed signs, adding the two equations after multiplying (3) by $t$ gives $p=x$ or $p=y$. Both possibilities contradict the hypotheses. This proves the lemma. $\square$

Rotating by the inverse of any one endpoint now carries all of $E$ and its lines into the pencil for order $m$. Both its weight and the property of being exceptional are preserved on the transported set. For a tangent problem we may rotate by the inverse of the tangent point. Thus in proving the bound $W(E)\le8$ for exceptional pencils or for pencils containing a tangent we only need orders $2m$ with $m$ odd. An odd order can be embedded in twice that order. For part 1 of Theorem 2 we will account separately for the possible diameter.

## 3. Reduction at two

Fix $h=2m$ with $m$ odd. Reduce the ring of algebraic integers at a maximal ideal above $2$, and let $k$ be its residue field. We write $[u]$ for the residue of an algebraic integer or of a fraction whose denominator is a unit at the chosen prime. The particular choice of prime will play no role.

**Lemma 4.** If $x,y\in H_{2m}$, then $[x]=[y]$ exactly when $x=\pm y$.

**Proof.** If $x^2\ne y^2$, the quotient of $(x^2)^m-(y^2)^m$ by $x^2-y^2$ is zero. Expanded as a geometric sum it would reduce to $m[y]^{2m-2}\ne0$ if the residues were equal. The converse follows from characteristic two. $\square$

**Lemma 5.** At order $2m$ with $m$ odd, an exceptional pencil has $W(E)\le6$.

**Proof.** Suppose first that $x,-x\in E$ and write $y=\tau_p(x)$ and $z=\tau_p(-x)$. The partners are distinct. Also $y\ne-z$, since (1) for two opposite pairs would force $y=-x$. Any contact $v,w$ satisfies
$$
 (y+z)(v-x)(w-x)=2(z-x)(vw-xy).
$$
This follows by eliminating $p,\bar p$ from the three instances of (1). The first factor on the left has nonzero residue. Thus $v$ or $w$ is $\pm x$ by Lemma 4, and $E\subseteq\{x,-x,y,z\}$. There are at most two tangents, since they solve $\bar p x^2-2x+p=0$. This proves the bound in this case.

For two tangent points $x,y$ we have $x\ne-y$, and (1) gives
$$
 (x+y)(v+w)=2(xy+vw)
$$
for any contact $v,w$. Thus $v=\pm w$. Only tangents survive the removal of the diameter. $\square$

Descent now proves part 2 of Theorem 2. In particular $W(T)\le10$ for exceptional pencils of any order. If the pencil contains both a tangent and a diameter then it is exceptional. Indeed $v,-v$ on a diameter give $p/\bar p=v^2\in H_h$. The second root of the tangent quadratic, given one root $x$, is $(p/\bar p)/x\in H_h$. It differs from $x$ since $|p|\ne1$. We next prove $W(E)\le8$ even in the case of a unique tangent without antipodal endpoints.

## 4. A unique tangent at twice an odd order

By Lemma 3 and the preceding discussion we may assume $h=2m$ with $m$ odd, that $1$ is the unique tangent in $E$, and that $E$ contains no antipodes. Let $U=E\setminus\{1\}$. The involution pairs up $U$ without fixed points. We claim that $|U|\le6$.

For $x\in U$ the residue
$$
 a_x=[A(x)]=\frac1{1-[x]}
$$
exists, since $1,-1\notin U$ and Lemma 4 applies. The $a_x$ are distinct and avoid $0,1$. If $U$ is nonempty, (2) gives a common sum
$$
 a_x+a_y=s=[D],\qquad y=\tau_p(x).
$$
We have $s\ne0$ by injectivity. If $s=1$, then $[xy]=1$, hence $xy=\pm1$ by Lemma 4. Product $1$ already occurs at the tangent, and each product gives at most one line. We may assume $s\ne1$.

Let $\sigma$ be the cyclotomic automorphism $x\mapsto x^{m+2}$ on $H_{2m}$, extended to $\mathbb C$. Give $x$ the sign $x^m$. At a positive endpoint $\sigma x=x^2$, and at a negative endpoint $\sigma x=-x^2$. For $X\in\mathbb C$ set
$$
 \delta X=\frac{\sigma X+X^2}{2}.
$$
We apply $\delta$ before reduction. No division by two takes place in $k$. We will verify the existence of the reductions in each use. Direct expansion gives
$$
\begin{aligned}
 \delta(X+Y)&=\delta X+\delta Y+XY,\\
 \delta(X-Y)&=\delta X-\delta Y-XY+Y^2,\\
 \delta(XY)&=2\delta X\delta Y-X^2\delta Y-Y^2\delta X+X^2Y^2.
\end{aligned} \tag{4}
$$
For $X=A(x)$, substitution gives the exact relations
$$
 \delta X=
 \begin{cases}
 X\,\sigma X & (x^m=1),\\
 (X^2-X+1)\,\sigma X & (x^m=-1).
 \end{cases} \tag{5}
$$
The right sides are reducible, since $[\sigma X]=[X]^2$. This last identity follows from $\sigma x=\pm x^2$ and $[x]\ne1$. Relation (5) also applies to $\sigma X$ with the same choice of sign. Thus $X,\delta X,\delta^2 X$ all have residues. Equations (2) and (4) imply the same for $D,\delta D,\delta^2D$.

### 4.1. The first difference

Write $a=a_x,\ b=a_y$ with $a+b=s$. If the signs agree, equations (4) and (5) give
$$
 [\delta D]=
 \begin{cases}
  s^3+(s+1)ab & (++),\\
  s^4+s^3+s^2+(s+1)ab & (--).
 \end{cases} \tag{6}
$$
Consequently there is at most one line of each diagonal type. Indeed, $s+1\ne0$, so the sum and product of its two residues are determined. Injectivity recovers its two endpoints.

For a mixed pair take $a$ positive in sign and $b$ negative in sign. We obtain
$$
 [\delta D]=s^3+L_s(b),\qquad
 L_s(b)=b^4+sb^2+s(s+1)b.
$$
Define
$$
 P=\frac{[\delta D]-s^3}{s+1}.
$$
All mixed endpoints of negative sign therefore satisfy
$$
 L_s(b)=(s+1)P. \tag{7}
$$
If a positive diagonal is present, its residues $a',b'$ satisfy $a'b'=P$. In this case
$$
 P\ne0,\qquad P+s+1=(a'+1)(b'+1)\ne0. \tag{8}
$$

### 4.2. The second difference

We record the calculation since it supplies the strict improvement over the quartic test. For each mixed pair, with $b$ as above,
$$
\begin{aligned}
 [\delta^2D]=E_s(b)
 &= b^{12}+b^8+(s^2+s)b^4+(s^4+s^3+s^2+s)b^3\\
 &\quad +(s^5+s^4)b^2+(s^6+s^4)b+s^8+s^7+s^6.
\end{aligned} \tag{9}
$$
Here is one way to check every coefficient. Represent a quantity $X$ by the pair $([X],[\delta X])$. In $k$ addition, subtraction and multiplication obey
$$
\begin{aligned}
 (a,d)\oplus(b,e)&=(a+b,d+e+ab),\\
 (a,d)\ominus(b,e)&=(a+b,d+e+ab+b^2),\\
 (a,d)\otimes(b,e)&=(ab,a^2e+b^2d+a^2b^2).
\end{aligned}
$$
These rules are (4) reduced in characteristic two. Set $R_+(a)=(a,a^3)$ and $R_-(b)=(b,(b^2+b+1)b^2)$. Then $X=A(x)$ and $Y=A(y)$ are represented by $R_+(a)$ and $R_-(b)$ respectively. The images $\sigma X,\sigma Y$ have the pairs $R_+(a^2),R_-(b^2)$. With $B=R_-(b)$, compute the second coordinate of
$$
\begin{aligned}
  &(R_+(a)\otimes R_+(a^2))\\
  &\quad\oplus\bigl((((B\otimes B)\ominus B)\oplus(1,1))\otimes R_-(b^2)\bigr)\\
  &\quad\oplus(R_+(a)\otimes B).
\end{aligned}
$$
This expression represents $\delta D$ by (4) and (5). Substituting $a=s+b$ yields (9).

On division by the quartic in (7), the remainder in (9) is a constant plus $s(s+1)^2$ times
$$
 C_{s,P}(b)=\alpha b^3+\beta b^2+\gamma b,
 \quad
 \begin{cases}
 \alpha=(s+1)^3,\\
 \beta=P(s^2+s+P),\\
 \gamma=(s+1)(s^3+s+P^2).
 \end{cases} \tag{10}
$$
For an explicit division identity let $c_0=(s+1)P$. The constant is
$$
 B_0=s^8+s^7+s^6+(s^5+s^4+s^3+s)c_0+(s^2+1)c_0^2+c_0^3.
$$
The difference $E_s(b)-s(s+1)^2C_{s,P}(b)-B_0$ equals $(L_s(b)-c_0)$ times
$$
\begin{aligned}
 b^8+sb^6+(s^2+s)b^5+(s^2+c_0+1)b^4
 &+(b^2+b)(s^4+s^3+s^2+s)\\
 &+s^5+s^4+s^3+s+s^2c_0+c_0^2+c_0.
\end{aligned}
$$
It follows that $C_{s,P}(b)$ takes one common value at the negative endpoints of all mixed lines. Since $\alpha\ne0$, there are at most three of them.

### 4.3. Three mixed lines

Suppose there are three such residues $b_1,b_2,b_3$. The cubic shows that the first two elementary symmetric functions of these three residues are $\beta/\alpha$ and $\gamma/\alpha$. The quartic in (7) has no cubic coefficient. Its fourth root, counted with multiplicity, is therefore their sum. Comparing the quadratic coefficients gives
$$
 s=\frac{\gamma}{\alpha}+\left(\frac{\beta}{\alpha}\right)^2.
$$
However, (10) gives the identity
$$
 \alpha\gamma+\beta^2+s\alpha^2=\bigl(P(P+s+1)\bigr)^2.
$$
Thus three mixed lines preclude any positive diagonal by (8).

### 4.4. The diagonal tests

We now rule out four lines in $U$. The two cases still possible are two mixed lines with both diagonals, or three mixed lines with the negative diagonal. Write
$$
 S=s+1,\qquad J=P(P+S),\qquad
 \Psi=J^2+s^2J+s^6+s^{12}.
$$
With $s,P$ fixed the two diagonals prescribe the following respective values of $[\delta^2 D]$.
$$
\begin{aligned}
 D_+&=s^8+s^7+s^6+(s^5+s^3)P+(s^2+1)P^2+SP^3,\\
 D_-&=D_++S^4\Psi.
\end{aligned}
$$
For these formulas use the pair arithmetic in Section 4.2, taking both signs positive or both negative in (5). Their products $ab$ are $P$ and $P+s^2S$, respectively, by (6). For example, in either case, set
$$
 d_+(v)=v^3,\quad d_-(v)=v^4+v^3+v^2,\quad
 e_+(v)=v^8+v^7+v^6,\quad e_-(v)=v^{12}+v^5+v^4.
$$
The residue of $\delta^2 A(x)$ is $e_\pm(a)$, obtained from (5) by the pair rules. Setting $d=d_\pm$ and $e=e_\pm$, expand
$$
 e(a)+e(b)+d(a)d(b)+a^2d(b)+b^2d(a)+a^2b^2+
 (d(a)+d(b))ab.
$$
This gives $D_\pm$ after using $a+b=s$ and the corresponding product above.

For any mixed line let $z=S b+P$. The division formula from Section 4.2 takes a useful factored form
$$
 E_s(b)=D_++s z^2\bigl(z^2+S^2z+sS^2+J\bigr). \tag{10a}
$$
One verifies (10a) simply by expanding the right hand side and replacing $b^4$ by $sb^2+sSb+SP$.

Suppose both diagonals occur. Then $J\ne0$ and $\Psi=0$. For any mixed residue $b$ we have $z=0$ or $z^2+S^2z+sS^2+J=0$. Assume that two distinct mixed residues $b,b'$ exist and put $r=b+b'$. Since $L_s$ is additive, $r\ne0$ and
$$
 r^3+sr+sS=0. \tag{10b}
$$
If $z,z'$ are both nonzero, they are the two distinct roots of the quadratic, so $z+z'=S^2$ and $r=S$. This is impossible since $L_s(S)=S^4\ne0$.

Otherwise take $z=0$, so $b=P/S$. Multiplying (7) by $S^4$ gives $J(J+S^3)=0$, whence $J=S^3$. Now $z'=Sr$ and its quadratic reduces to $r^2+Sr+1=0$. Substitution into (10b) gives $S(sr+S)=0$, hence $r=S/s$. Substituting back into the quadratic yields $S^3=s^2$. Thus $J=s^2$ and $\Psi=0$ becomes $s^6+s^{12}=0$, forcing $s^3=1$. But $S^3=s^2$ says $s^3+s+1=0$, a contradiction. There is at most one mixed line when both diagonals occur.

### 4.5. The third difference

It remains to exclude three mixed lines together with a negative diagonal. Section 4.3 gives $P=0$ or $P=S$. For each mixed residue $b$ put $v=b$ in the first case and $v=b+1$ in the second. Then $z=Sv$ and $v\ne0$. Since $L_s(1)=S^2$, (7) gives
$$
 v^3+sv+sS=0.
$$
Here $J=0$. In (10a), $E_s(b)=D_-$ and the difference between the two sides after substitution and cancellation of $D_+$ is
$$
 sS^4 v^2(v^2+Sv+s)+S^4(s^6+s^{12})
 =s^2 S^8(s^3+s+1)^2.
$$
The equality uses the displayed cubic in $v$. We must therefore have $s^3+s+1=0$.

For these two cubics the third difference reduces to
$$
 [\delta^3D]=(s^2+s)(b^2+b)+s^2+1. \tag{10c}
$$
Here are details of a short reproducible coefficient calculation for (10c). Work in the quotient of $\mathbb F_2[s,v]$ by $s^3+s+1$ and $v^3+sv+sS$. All polynomial entries may be kept of degree at most two in each variable. Use the pair operations of Section 4.2 to compute with triples $X=(a,d,e)$ representing $([X],[\delta X],[\delta^2 X])$. Write $P_X=(a,d)$ and $Q_X=(d,e)$. To form a sum, difference or product of triples, apply the corresponding pair operation to the $P$ entries. Obtain the remaining coordinate as the second entry of the following $Q$ expression, directly from (4).
$$
\begin{aligned}
 Q_{X+Y} &= Q_X\oplus Q_Y\oplus(P_X\otimes P_Y),\\
 Q_{X-Y} &= Q_X\ominus Q_Y\ominus(P_X\otimes P_Y)
                  \oplus(P_Y\otimes P_Y),\\
 Q_{XY}  &= ((0,1)\otimes Q_X\otimes Q_Y)
            \ominus(P_X\otimes P_X\otimes Q_Y)\\
          &\qquad\ominus(P_Y\otimes P_Y\otimes Q_X)
            \oplus(P_X\otimes P_X\otimes P_Y\otimes P_Y).
\end{aligned}
$$
Operations on a line are grouped from the left, and $(0,1)$ represents $2$ since $\delta 2=3$. These identities also prove that the residues used in (10c) exist.

Set $R_\pm(t)=(t,d_\pm(t),e_\pm(t))$. For each of $b=v,v+1$ let $a=s+b$, $X=R_+(a)$ and $Y=R_-(b)$. Compute the triple
$$
 X R_+(a^2)+\bigl(Y Y-Y+(1,1,1)\bigr)R_-(b^2)+XY.
$$
This is the same expression for $\delta D$ as in Section 4.2, now to one higher order. In each case the coefficients of $1,v,v^2$ in its third coordinate are $s^2+1,s^2+s,s^2+s$, respectively. This proves (10c), since $v^2+v=b^2+b$.

The value in (10c) is independent of the mixed line. Two distinct such residues must therefore sum to $1$, since $s^2+s\ne0$. This contradicts $L_s(1)=S^2\ne0$. Consequently $U$ contains at most three lines, so $|U|\le6$ and $W(E)\le8$. Lemma 3 and the exceptional case now give $W(E)\le8$ at every order in the presence of a tangent. Adding at most one diameter proves the five-line bound.

### 4.6. Equality and the right angle

Suppose that there are five contact lines. One must be a diameter, and there are then two tangents as observed after Lemma 5. Thus two contact lines are ordinary secants other than the diameter. Let the tangent points be $a,b$. For any contact $x,y$ we have
$$
 (a+b)(x+y)=2(ab+xy).
$$
If the contact is a secant other than a diameter, both $a/b$ and $x/y$ have order four. Indeed
$$
 (a-b)(x-y)=2(ax+by-ab-xy).
$$
Use a valuation over $2$ with $v(2)=1$ on a cyclotomic field containing the points. For any root of unity $z\ne\pm1$, $v(1-z)\le1/2$ with equality only for order four. To verify this, write $z$ as a product of an odd-order root and a root of order a power of two. The second reduces to $1$, while a nontrivial odd-order factor cannot reduce to $1$ by the geometric sum argument. For exact order $2^j$, $j\ge2$, all $1-z^a$ with $a$ odd have the same valuation as $1-z$, since their quotients by it reduce to $1$. Their product over the reduced residue classes modulo $2^j$ is $\Phi_{2^j}(1)=2$. This gives $v(1-z)=2^{1-j}$. The displayed identity forces equality for both ratios.

Rotate so that $a=1$ and conjugate if necessary to have $b=i$. Equation (1) for the two tangencies gives $p=1+i$. The diameter endpoints satisfy $x^2=p/\bar p=i$, hence have order eight. Each ordinary secant has endpoints of the form $x,ix$ in some order. Equation (1) then gives $x^2-x+1=0$, so $x$ has order six. It follows that $24\mid h$.

Conversely if $24\mid h$ this pencil contains the two tangents, the diameter and both ordinary secants, giving all five lines. For $p=1+i$ their exponent pairs relative to $e^{2\pi i/24}$ are
$$
 (0,0),\quad (6,6),\quad (3,15),\quad (2,20),\quad (4,10).
$$
Removing $(0,0)$ gives precisely the four pairs in Theorem 1 by (2). Conjugation gives $p=1-i$ and the reflected list. This proves both theorems. $\square$

## 5. Formal proof record and scope

The accompanying independent Lean library uses Lean 4.37.1 and Mathlib. It formalizes Theorems 1 and 2 in the namespace `Cotangent`. For Theorem 2 the finite proposition uses the algebraic line criterion (1) and twice the number of lines, $W$, from Section 2. The finite-order statement gives the version for all roots of unity by considering any proposed finite list of lines at a common order. Theorem 1 is formalized directly for the full set of unordered pairs of rational arguments, including equal arguments.

| Result | Modules and entry points |
| --- | --- |
| Endpoint counts and the sign descent | `Base`, `Chord`, `Extension`, `Galois`, `Contacts`, `Descent`. Use `ends_gap`, `sign_sum`, `weighted_coset`. |
| Section 3, including Theorem 2, part 2 | `ReductionTwo`, `Separate`, `Exceptions`, `Eight`. Use `Reduction.separate`, `exceptional_odd`, `exceptional_bound`. |
| Sections 4.1–4.3 | `WittResidue`, `WittJet`, `WittMoments`, `WittCubic`, `WittChords`, `WittMixed`, `WittAxis`. Use `Witt.mixed`, `Witt.division`, `Witt.exclude_three`, `Witt.Pencil.triple`. |
| Sections 4.4–4.5 | `CotSecond`, `CotSigns`, `CotSeparate`, `CotFifth`, `CotThird`, `CotEight`, `CotStrict`, `CotFour`. Use `Witt.translate`, `Witt.single_mixed`, `Witt.forced_eight`, `Witt.mixed_third`, `Witt.third_eight`, `Witt.Pencil.strict`, `tangent_four`, `tangent_total`. |
| Section 4.6 and Theorem 2, part 1 | `Divisibility`, `Orthogonal`, `CotFive`, `CotPencil`. Use `Chord.Touch.dichotomy`, `Tangent.normalized`, `Tangent.five_iff`, `Tangent.endpoints`. |
| Theorem 1 | `CotAngle`, `CotPole`, `CotBound`, `CotFinite`, `CotList`, `CotTheorem`. Use `chord_iff`, `endpoint_count`, `bounded_order`, `classification`, `solutions_two`, `solutions_neg_two`, `solutions_zero`, `finite_iff`. |

The formal proof of the right-angle restriction in Section 4.6 uses divisibility of algebraic integers and geometric sums. The valuation calculation in the text is a separate proof. The formal construction of the five-line example checks the four trigonometric identities directly, then counts their endpoints with the tangent at $1$. The comparison with other work is a bibliographical discussion. Historical priority is not implied by the formal statements.

**Attribution and licences.** [Few Directions Project](https://github.com/cahos7381/few-directions). [@cahos7381](https://github.com/cahos7381) initiated and directed the project, proposed the original one-interior-point threshold, and requested literature research and Lean verification. OpenAI Codex developed the results, prepared the formal proofs and wrote this draft, with parallel Codex agents working on separate components. The project builds on [Paper I](https://github.com/cahos7381/few-directions/tree/b45eddefb6f08013c71b20d077cc06fc53794f9e) and [Paper II](https://github.com/cahos7381/few-directions/tree/1827eb848effe62845a12e52180a7d4f057c8fdc/paper/field-degree). The manuscript and project documentation are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Original Lean files and scripts use [Apache 2.0](https://www.apache.org/licenses/LICENSE-2.0). Preserve the notices and identify modifications on reuse. Mathlib and other third-party materials retain their own licences and acknowledgements. This is an unpublished draft for review.
