# Triple and quadruple representations by sums of cotangents at rational angles

**Few Directions Project** · Research draft · 29 December 2026

**Abstract.** Let $r,t\in\mathbb Q\cap(0,1)$ with $r\le t$. We classify all nonzero real numbers with at least three representations as $\cot(\pi r)+\cot(\pi t)$. Exactly two numbers have four representations, namely $2$ and $-2$. Exactly twenty-two numbers have three, in families of sizes $6$, $8$ and $8$ with respective common denominators $18$, $30$ and $30$. All other nonzero numbers have at most two. We give the full lists of pairs. Geometrically the extremal pencils have five contact lines through an exterior point, including a tangent at a root of unity. Our argument combines descent through the powers of two, three successive differences under a cyclotomic automorphism and reduction at a prime above $2$. To determine the triple representations we sharpen the descent at weight eight using a totally real square and recover a distinguished chord from the residues. The classification and the counts are formalized in Lean.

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

For a positive integer $h$, let $k$ run over the units modulo $h$. For a given row and a choice of $k$, the notation $(j,\ell)$ means the pair consisting of the fractional parts of $jk/h$ and $\ell k/h$, put in increasing order.

**Theorem 2.** Exactly twenty-two real numbers have three representations. The three rows below list all these numbers, with their full sets of representing pairs. All parameter choices in the prescribed ranges give different numbers.

$$
\begin{array}{c|c|c|ccc}
 &h& c &\text{pair 1}&\text{pair 2}&\text{pair 3}\\
 \hline
 \mathrm A&18&\csc(2\pi k/18)&(1,16)&(2,8)&(3,4)\\
 \mathrm B&30&\csc(2\pi k/30)&(1,28)&(2,14)&(3,5)\\
 \mathrm C&30&\cot(4\pi k/30)+\cot(5\pi k/30)&(4,5)&(2,21)&(3,8)
\end{array}
$$

For example, $k=1$ in row A gives
$$
 \begin{aligned}
 \cot(\pi/18)+\cot(8\pi/9)
 &=\cot(\pi/9)+\cot(4\pi/9)\\
 &=\cot(\pi/6)+\cot(2\pi/9)
 =\csc(\pi/9).
 \end{aligned}
$$
The map $k\mapsto-k$ negates the value in every row. In particular, there are eleven positive numbers with exactly three representations. Theorems 1 and 2 leave at most two representations for every other nonzero number.

Write $H_h=\{x\in\mathbb C:x^h=1\}$ for $h\ge1$. A line is a contact line of $H_h$ if the two intersections with the unit circle, with multiplicity, both belong to $H_h$. Such a line can be a tangent, a diameter, or another secant. We count a tangent as one line. The following theorem gives the geometric form of the bound and a second restriction useful in counting directions.

**Theorem 3.** Let $p\in\mathbb C$ with $p\ne0$ and $|p|\ne1$.

1. If the pencil through $p$ contains a tangent of $H_h$, it contains at most four contact lines other than diameters, and at most five contact lines in all. Given a tangent at $a\in H_h$, five lines occur if and only if $24\mid h$ and $p\in\{a(1+i),a(1-i)\}$.
2. Ignore diameters. If the remaining endpoints include an antipodal pair, or if there are two tangents, then there are at most four remaining contact lines.

Part 1 also holds when every root of unity is allowed, since any finite collection of lines can be tested in one $H_h$. The same observation applies to part 2.

For a fixed **reduced** denominator $q>2$, Okada's theorem with $k=1$ gives linear independence over $\mathbb Q$ of one cotangent $\cot(\pi a/q)$ for each unit residue $a$ modulo sign. [Okada, *On an extension of a theorem of S. Chowla*, Acta Arithmetica **38** (1981), 341–345](https://doi.org/10.4064/aa-38-4-341-345). It follows that a nonzero sum has at most one representation if both arguments must have that reduced denominator. Indeed the signs of the coefficients recover the two arguments, and cancellation within a pair would give zero. The four pairs in Theorem 1 illustrate the effect of allowing different reduced denominators.

Poonen and Rubinstein count intersection points of diagonals inside a regular polygon. At most seven diagonals can meet at a noncentral interior point. [Poonen and Rubinstein, *The number of intersection points made by the diagonals of a regular polygon*, Section 6](https://math.mit.edu/~poonen/papers/ngon.pdf). In Theorem 3, part 1, the intersection point is exterior, and all secants are counted as complete lines.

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
For $x=e^{2\pi i r}$, $A(x)=\tfrac12+\tfrac i2\cot(\pi r)$. Thus the unordered pairs for $c\ne0$ are precisely the contact lines through $1+2i/c$ other than the tangent at $1$. In particular Theorem 3 implies the bound in Theorem 1. The equality statement and the lists at the maximum follow in Section 4.6. Sections 5–7 classify the triple representations. For $c=0$, multiplying the equation by $\sin(\pi r)\sin(\pi t)$ gives $\sin(\pi(r+t))=0$, so $r+t=1$.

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

**Lemma 4.** Suppose $h=2m$ with $m$ even. If $W(E)>8$, all elements of $E$ lie in a single coset of $H_m$.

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

Rotating by the inverse of any one endpoint now carries all of $E$ and its lines into the pencil for order $m$. Both its weight and the property of being exceptional are preserved on the transported set. For a tangent problem we may rotate by the inverse of the tangent point. Thus in proving the bound $W(E)\le8$ for exceptional pencils or for pencils containing a tangent we only need orders $2m$ with $m$ odd. An odd order can be embedded in twice that order. For part 1 of Theorem 3 we will account separately for the possible diameter.

## 3. Reduction at two

Fix $h=2m$ with $m$ odd. Reduce the ring of algebraic integers at a maximal ideal above $2$, and let $k$ be its residue field. We write $[u]$ for the residue of an algebraic integer or of a fraction whose denominator is a unit at the chosen prime. The particular choice of prime will play no role.

**Lemma 5.** If $x,y\in H_{2m}$, then $[x]=[y]$ exactly when $x=\pm y$.

**Proof.** If $x^2\ne y^2$, the quotient of $(x^2)^m-(y^2)^m$ by $x^2-y^2$ is zero. Expanded as a geometric sum it would reduce to $m[y]^{2m-2}\ne0$ if the residues were equal. The converse follows from characteristic two. $\square$

**Lemma 6.** At order $2m$ with $m$ odd, an exceptional pencil has $W(E)\le6$.

**Proof.** Suppose first that $x,-x\in E$ and write $y=\tau_p(x)$ and $z=\tau_p(-x)$. The partners are distinct. Also $y\ne-z$, since (1) for two opposite pairs would force $y=-x$. Any contact $v,w$ satisfies
$$
 (y+z)(v-x)(w-x)=2(z-x)(vw-xy).
$$
This follows by eliminating $p,\bar p$ from the three instances of (1). The first factor on the left has nonzero residue. Thus $v$ or $w$ is $\pm x$ by Lemma 5, and $E\subseteq\{x,-x,y,z\}$. There are at most two tangents, since they solve $\bar p x^2-2x+p=0$. This proves the bound in this case.

For two tangent points $x,y$ we have $x\ne-y$, and (1) gives
$$
 (x+y)(v+w)=2(xy+vw)
$$
for any contact $v,w$. Thus $v=\pm w$. Only tangents survive the removal of the diameter. $\square$

Descent now proves part 2 of Theorem 3. In particular $W(T)\le10$ for exceptional pencils of any order. If the pencil contains both a tangent and a diameter then it is exceptional. Indeed $v,-v$ on a diameter give $p/\bar p=v^2\in H_h$. The second root of the tangent quadratic, given one root $x$, is $(p/\bar p)/x\in H_h$. It differs from $x$ since $|p|\ne1$. We next prove $W(E)\le8$ even in the case of a unique tangent without antipodal endpoints.

## 4. A unique tangent at twice an odd order

By Lemma 4 and the preceding discussion we may assume $h=2m$ with $m$ odd, that $1$ is the unique tangent in $E$, and that $E$ contains no antipodes. Let $U=E\setminus\{1\}$. The involution pairs up $U$ without fixed points. We claim that $|U|\le6$.

For $x\in U$ the residue
$$
 a_x=[A(x)]=\frac1{1-[x]}
$$
exists, since $1,-1\notin U$ and Lemma 5 applies. The $a_x$ are distinct and avoid $0,1$. If $U$ is nonempty, (2) gives a common sum
$$
 a_x+a_y=s=[D],\qquad y=\tau_p(x).
$$
We have $s\ne0$ by injectivity. If $s=1$, then $[xy]=1$, hence $xy=\pm1$ by Lemma 5. Product $1$ already occurs at the tangent, and each product gives at most one line. We may assume $s\ne1$.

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

The value in (10c) is independent of the mixed line. Two distinct such residues must therefore sum to $1$, since $s^2+s\ne0$. This contradicts $L_s(1)=S^2\ne0$. Consequently $U$ contains at most three lines, so $|U|\le6$ and $W(E)\le8$. Lemma 4 and the exceptional case now give $W(E)\le8$ at every order in the presence of a tangent. Adding at most one diameter proves the five-line bound.

### 4.6. Equality and the right angle

Suppose that there are five contact lines. One must be a diameter, and there are then two tangents as observed after Lemma 6. Thus two contact lines are ordinary secants other than the diameter. Let the tangent points be $a,b$. For any contact $x,y$ we have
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
Removing $(0,0)$ gives precisely the four pairs in Theorem 1 by (2). Conjugation gives $p=1-i$ and the reflected list. This proves Theorems 1 and 3. $\square$

## 5. Descent at three representations

We turn to Theorem 2. Assume $c\notin\{0,2,-2\}$ and $|\mathcal C(c)|\ge3$. By Theorem 1 there are exactly three pairs. Use the tangent at $1$ and $p=1+2i/c$. At any common order of the three pairs we have four contact lines including that tangent. There is no other tangent. Indeed, with two tangents there would be at least one secant other than a diameter. The right-angle argument in Section 4.6 would force $p=1\pm i$, hence $c=\pm2$. A diameter is also impossible, since a diameter and a tangent give a second tangent. Thus the three pairs give six different endpoints, all different from $1$.

Lemma 4 requires weight strictly greater than eight. Here the weight is exactly eight. We need a stronger argument to obtain the same reduction in order.

**Lemma 7.** Under the assumptions of this section, if the six endpoints lie in $H_{2m}$ with $m$ even, they all lie in $H_m$.

**Proof.** Put
$$
 F(x)=2A(x)-1=\frac{1+x}{1-x},\qquad R=ic.
$$
Each of the three pairs satisfies $F(x)+F(y)=R$. Let $\sigma$ act on $H_{2m}$ by exponent $m+1$ and put $R'=\sigma R$. Both $R$ and $R'$ are nonzero. The map $F$ is injective off $1$. It satisfies
$$
 F(x^{-1})=-F(x),\qquad F(-x)=1/F(x)
$$
whenever the indicated arguments are defined. An endpoint is called positive or negative according as $x^m=1$ or $-1$. The automorphism fixes $F$ at the positive endpoints and inverts its value at the negative ones. A negative endpoint cannot equal $-1$ because $m$ is even.

Suppose some endpoint is negative. Then $R'\ne R$. For a mixed pair this follows from $F(-x)\ne F(x)$ at the negative endpoint. For a pair $v,w$ of two negatives,
$$
 F(v)F(w)=R/R',
$$
and a product of $1$ would imply $w=-v$. Consequently no pair has two positives. At most one pair has two negatives, since its sum and product are fixed. At a mixed pair the negative value $b$ solves $b-1/b=R-R'$, so there are at most two such pairs. We must have exactly one negative pair $v,w$ and two mixed pairs $x,y$ and $z,t$, with $y,t$ negative.

Write $a=F(x)$, $a'=F(z)$, $b=F(y)$, $b'=F(t)$, $e=F(v)$ and $f=F(w)$. The two roots $b,b'$ of the quadratic and the original pair equations yield
$$
 \begin{aligned}
 bb'&=-1,& b+b'&=R-R',& a+a'&=R+R',\\
 aa'&=RR'-1,& e+f&=R,& ef&=R/R'.
 \end{aligned}\tag{11}
$$

First assume $a+a'=0$. Then $ef=-1$ and $b+b'=2(e+f)$. Since
$$
 \bigl(F(y)-1/F(y)\bigr)(1-y^2)=4y,
$$
and likewise for $v$, we get $2v(1-y^2)=y(1-v^2)$. The quotient $(1-v^2)/2$ is an algebraic integer. The valuation bound of Section 4.6 gives $v^2=\pm1$. Neither $1$ nor $-1$ is a negative endpoint here, so $v^2=-1$. But $ef=-1$ also implies $vw=-1$, forcing $v=w$. This contradicts the absence of a second tangent.

Now assume $a+a'\ne0$. Using $bb'=-1$ we get
$$
 F(x)+F(z^{-1})=a-a'=b'-b=2F(y^{-2}).
$$
Indeed $2F(y^2)=F(y)+1/F(y)$. Setting $u=y^{-2}$ and clearing denominators gives
$$
 (1+u)(x+z^{-1})=2(u+xz^{-1}).
$$
The two ratios $u$ and $xz$ are different from $\pm1$. For $u$, use $y\ne\pm1$ and $b'\ne b$. For $xz$, the equality $xz=1$ would give $a+a'=0$, while $xz=-1$ would give $aa'=-1$, contrary to $RR'\ne0$. The right-angle calculation of Section 4.6 now gives $u^2=(xz)^2=-1$. Therefore
$$
 (a-a')^2=-4,\qquad (aa'+1)^2+(a+a')^2=0.
$$
For the latter identity use $aa'+1=F(xz)(a+a')$. Let $T=RR'$ and $Z=(e-f)R'$. Substitution from (11) gives
$$
 T^2+4T-8=0,\qquad Z^2=T^2-4T=8(1-T). \tag{12}
$$

Every cyclotomic conjugate of $Z$ is real. Indeed $R'=F(-v)+F(-w)$, and every conjugate of each $F$-value is purely imaginary. On the other hand there is a field automorphism $\rho$ taking $T$ to $-4-T$. For a primitive twelfth root $\xi$, the number $\xi+\xi^{-1}$ has square $3$ and changes sign under exponent $5$. Extend the latter automorphism to $\mathbb C$ and use $(T+2)^2=12$. Now
$$
 (Z\rho Z)^2=64(1-T)(5+T)=-192,
$$
impossible for a real square. This rules out all negative endpoints and proves the lemma. $\square$

Iterating the lemma and embedding an odd order in its double when needed, we may work at order $2m$ with $m$ odd. The signs in the next section refer to this new order. By Lemma 6 the pencil has no antipodal endpoints, since $W(E)=8$.

## 6. The three possible residue patterns

Use the notation of Section 4. We have $s\notin\{0,1\}$. Call the sign classes $++$, $--$ and mixed. Each diagonal class has at most one line by (6), so at least one of the three lines is mixed. Write $b$ for the residue $[A(y)]$ at the negative endpoint of a mixed line. The corresponding positive endpoint has residue $a=s+b$.

**Lemma 8.** At least one mixed line has a residue $b$ at its negative endpoint satisfying one of the following three rows. Here $S=s+1$ and $\pi_5(s)=s^4+s^3+s^2+s+1$.
$$
\begin{array}{c|cc}
 &\text{condition on }s&\text{condition on }b\\
 \hline
 \mathrm A&s^3+s+1=0& b^2+b=S\\
 \mathrm B&s^4+s+1=0& b^2+b=S\\
 \mathrm C&\pi_5(s)=0& b\in\{s^4+s+1,s^4+s\}
\end{array}
$$

### 6.1. Common equations and the third difference

Make the translation
$$
 u=P/S,\qquad q=u^2+u,\qquad d=b+u.
$$
Then $J=S^2q$ and $\Psi=S^4q^2+s^2S^2q+s^6+s^{12}$. By (7) and (10a),
$$
 \begin{aligned}
 d^4+sd^2+sSd+q(q+S)&=0,\\
 H(d)&=s d^2(d^2+Sd+s+q),\\
 E_s(b)&=D_++S^4H(d).
 \end{aligned} \tag{13}
$$
Thus a positive diagonal forces $q\ne0$ and $H(d)=0$, while a negative diagonal forces $H(d)=\Psi$. For any two distinct mixed lines the sum $r$ of their translated residues is nonzero and satisfies
$$
 \theta(r)=0,\qquad \theta(X)=X^3+sX+sS. \tag{14}
$$

We give a uniform rule for computing all third differences used below. This also permits short checks of the remainders in Sections 6.3–6.5 without expanding a polynomial of degree $32$ in print. Use the triple arithmetic of Section 4.5 with
$$
 \begin{aligned}
 \Delta_+(v)&=R_+(v)R_+(v^2),\\
 \Delta_-(v)&=\bigl(R_-(v)R_-(v)-R_-(v)+(1,1,1)\bigr)R_-(v^2).
 \end{aligned}
$$
Let $N_{\epsilon,\eta}(a,b)$ be the third entry of
$$
 \Delta_\epsilon(a)+\Delta_\eta(b)+R_\epsilon(a)R_\eta(b).
$$
It equals $[\delta^3D]$ on a line with these signs by (4) and (5). Write
$$
 M(b)=N_{+,-}(s+b,b),\qquad
 P_\pm(L)=N_{\pm,\pm}(s+v,v)\pmod {v^2+sv+L}.
$$
The diagonal expression is symmetric in its two arguments, so the indicated polynomial remainder is independent of $v$. In particular the values to compare, whenever the lines are present, are
$$
 M(b),\qquad P_+(Su),\qquad P_-\bigl(S(u+s^2)\bigr).
 \tag{15}
$$
Their equality follows from the common sum $D$. All remainders in this section use ordinary polynomial division over $\mathbb F_2$ by the stated monic polynomials, in the variable order specified at each step.

### 6.2. One positive diagonal and two mixed lines

The argument following (10b) uses $\Psi=0$ only at the final contradiction. With the positive diagonal alone, the two mixed lines still force one translated residue $d$ to vanish. Otherwise the two distinct nonzero roots of $X^2+SX+s+q$ have sum $S$, contrary to (14). By (13) we get $q=S$ because $q\ne0$. Thus $b=u$ satisfies $b^2+b=S$. The other residue $r$ satisfies $r^2+Sr+1=0$. As in Section 4.4, (14) now yields $S^3=s^2$, or $s^3+s+1=0$. This is row A.

### 6.3. Both diagonals and one mixed line

Here $q\ne0$, $\Psi=0$ and $H(d)=0$. If $d=0$ then $q=S$ and
$$
 \Psi=S^2(s^4+s+1)(s^6+s^4+s^3+s+1).
$$
The sextic factor is impossible by the first row of the calculation below. The quartic factor gives row B of Lemma 8.

If $d\ne0$ then $d^2+Sd+s+q=0$. Reducing the first equation of (13) by this quadratic gives a linear equation in $d$. Substitution back gives
$$
 S^3 d=S^2s+s^2q,\qquad
 K(q)=s^4q^2+S^4q+s^2S^4=0.
$$
Since $K$ and $\Psi$ have a common root, their resultant in $q$ vanishes. The quadratic resultant and a linear combination are
$$
 \begin{aligned}
 \operatorname{Res}_q(K,\Psi)
 &=s^8S^4(s^5+s^2+1)^2(s^5+s^3+s^2+s+1)^2,\\
 S^4K+s^4\Psi&=(s^6+1)q+s^{16}+s^2 .
 \end{aligned}
$$
For the first identity one can use $(af+cd)^2+(ae+bd)(bf+ce)$ for the resultant of $aX^2+bX+c$ and $dX^2+eX+f$ in characteristic two. Both quintics are coprime to $s^6+1$. The linear equation gives $q=s^2+s$ for the first and $q=s^4$ for the second. In the first case $d=s^4+s^2$.

To finish, put $P_0=P_+(Su)$ and $P_1=P_-(S(u+s^2))$. For each row let $f$ denote the displayed polynomial in $s$ assumed to vanish. The last column is the remainder of the preceding expression, reducing first by $u^2+u+q$ in $u$ and then by $f$ in $s$.
$$
 \begin{array}{c|c|c|c}
 f & q & \text{expression} & \text{remainder}\\
 \hline
 s^6+s^4+s^3+s+1 & S & P_0+P_1 & s^5+s^4+s^3\\
 s^5+s^2+1 & s^2+s & P_0+M(s^4+s^2+u) & s^3+s\\
 s^5+s^3+s^2+s+1 & s^4 & P_0+P_1 & s+1
 \end{array}
$$
Each remainder is coprime to its $f$, whereas (15) requires zero. This proves that only $d=0$ and $s^4+s+1=0$ survive.

### 6.4. One negative diagonal and two mixed lines

We show that this case is empty. For $q=0$ one has $P=0$ or $P=S$, and the contradiction in Section 4.5 applies. After those alternatives are known, that argument needs only two mixed lines. Thus assume $q\ne0$.

Let the two translated residues be $d,d'$ with sum $r$ and product $T$. Reducing (13) modulo $X^2+rX+T$ and using (14) gives
$$
 \begin{aligned}
 ST&=S(s+r^2)+rq,\\
 T^2+(r^2+s)T+q(q+S)&=0,\\
 sT(T+r^2+Sr+s+q)&=\Psi .
 \end{aligned} \tag{16}
$$
Indeed each polynomial vanishing at $d,d'$ has zero linear and constant remainders. The first and third identities come from $H(X)+\Psi$ and the second from the quartic. Multiplying the second by $S$ and using the first gives $rT=S(q+S)$ after cancellation of $q$. Multiplying the first by $r$ and using (14) then gives
$$
 q(r+S)^2=S^2.
$$
In particular $L=r+S\ne0$. Set $A=(r^2+s)L^2+Sr=TL^2$. Multiplying the last identity of (16) by $L^4$ gives the obstruction
$$
 \begin{aligned}
 G={}&sA\bigl(A+(r^2+Sr+s)L^2+S^2\bigr)\\
 &+(s^6+s^{12})L^4+S^8+s^2S^4L^2=0 .
 \end{aligned}
$$

Here is a determinant calculation to eliminate $r$. Reducing $G$ in $r$ by $\theta(r)$ gives $S^2 B(r)$, where $B(r)=D_2 r^2+D_1 r+D_0$ and
$$
 \begin{aligned}
 D_2&=s^{11}+s^9+s^7+s^4+s^3+s^2+s,\\
 D_1&=s^{12}+s^{11}+s^{10}+s^9+s^8+s^7+s^4+s^3+s^2+s,\\
 D_0&=s^{14}+s^{12}+s^8+s^4+s^2+1 .
 \end{aligned}
$$
The coefficient rows of $B,rB,r^2B$ modulo $\theta$ annihilate $(1,r,r^2)^{\mathsf T}$. Expanding their determinant gives
$$
 \begin{vmatrix}
 D_0&D_1&D_2\\
 D_2sS&D_0+D_2s&D_1\\
 D_1sS&D_2sS+D_1s&D_0+D_2s
 \end{vmatrix}
 =S^4\pi_5(s)^6(s^7+s^4+1)^2.
$$
Write $g=s^7+s^4+1$. Modulo $\pi_5$, the polynomial $B$ becomes
$$
 s^3(r+s^2+s+1)(r+s^3+s^2).
$$
Modulo $g$, the polynomial $D_2^2\theta(r)+(D_2r+D_1)B(r)$ becomes
$$
 (s^6+s^5+s^3+1)(r+s^5).
$$
The coefficient of $r$ in this last expression is coprime to $g$.

Substitute each resulting $r$ into $qL^2=S^2$ and the first line of (16). This gives the columns $q,T$ below. The last column is the remainder of $M(d+u)+M(d+r+u)$ computed by (15), reducing successively in $d,u,s$ by $d^2+rd+T$, $u^2+u+q$ and the displayed $f$.
$$
 \begin{array}{c|c|c|c|c}
 f & r &q&T&\text{remainder}\\
 \hline
 \pi_5 & s^2+s+1 &s^3+s &s^2+1 &s^3+s\\
 \pi_5 & s^3+s^2 &s^3+s+1 &s &s^3+s^2\\
 g & s^5 &s^5+s^4+s^3+s^2 &s^6+s^3+s^2+s &s^6+s^4+s^2+s+1
 \end{array}
$$
Again every remainder is coprime to its $f$. None of these possibilities is compatible with equality of the two third differences.

### 6.5. Three mixed lines

Section 4.3 gives $P=0$ or $P=S$, so $u$ is $0$ or $1$. In either case $d=b+u$ is nonzero and satisfies $\theta(d)=0$ by (13). Reduce $M(b)$ by $\theta(b+u)$ in $b$ for the two possible choices of $u$. The result is
$$
 M(b)=s^3S^9\pi_5(s)^2(b^2+b)+C_u(s)
$$
on these roots, where
$$
 \begin{aligned}
 C_0(s)&=s^{20}+s^{15}+s^{12}+s^{11}+s^9+s^8+s^6,\\
 C_1(s)&=s^{20}+s^{15}+s^{14}+s^{13}+s^{10}+s^6+s^5+s^4+1 .
 \end{aligned}
$$
If $\pi_5(s)\ne0$, two distinct residues with equal third difference must sum to $1$, impossible by $L_s(1)=S^2\ne0$ and (7). Hence $\pi_5(s)=0$. Direct substitution modulo $\pi_5(s)$ gives $\theta(s^4+s+1)=0$. The three translated residues exhaust the three roots of $\theta$, so one of them equals $s^4+s+1$. Restoring $b=d+u$ gives row C and finishes the proof of Lemma 8. $\square$

## 7. Recovering the three tables

### 7.1. Lifting one line

Take the mixed line from Lemma 8, with endpoints $x,y$ of positive and negative sign respectively. Their residues are
$$
 \alpha=[x]=\frac{1+a}{a},\qquad \beta=[y]=\frac{1+b}{b},
 \qquad a=s+b .
$$
By Lemma 5 any product of endpoints with residue $1$ equals $1$ or $-1$. Its $m$-th power distinguishes these two choices because $m$ is odd.

In rows A and B the relation $b^2+b=S$ gives $\alpha\beta^2=1$. Indeed $a=b^2+1$ and $(1+a)(1+b)^2=ab^2$. The sign forces $xy^2=1$. To determine the order of $\beta$ put $J_j=(1+b)^j+b^j$. Reducing by $b^2+b+S$ in $b$ gives
$$
 \begin{aligned}
 J_3&=s,& J_5&=s^2+s+1,\\
 J_9&=s(s^3+s+1),& J_{15}&=s(s^2+s+1)(s^4+s+1).
 \end{aligned}
$$
Thus $\beta$ has exact order $9$ in A and $15$ in B. In the latter case $s^2+s+1$ cannot vanish because it is coprime to $s^4+s+1$. As $y^m=-1$, the root $y$ has twice the order of $\beta$. Taking $w=y$ gives the first chord of A or B, namely $(w,w^{16})$ or $(w,w^{28})$.

In row C substitute either $b=s^4+s+1$ or $b=s^4+s$. Modulo $\pi_5(s)$ one obtains
$$
 \begin{aligned}
 (1+a)^5b+a^5(1+b)&=0,& (1+b)^3+b^3&=0,\\
 (1+a)^3+a^3&=s^2+s,& (1+b)^2+b^2&=1 .
 \end{aligned}
$$
Thus $\alpha^5=\beta$, $\beta^3=1$, $\alpha^3\ne1$ and $\beta^2\ne1$. Restoring signs gives $x^5=-y$ and $y^3=-1$. Put $w=y/x$. Then $w^5=y$ and $w^4=x$. We have $w^{15}=-1$, while $w^6\ne1$ and $w^{10}\ne1$ because $x^3\ne1$ and $y^2\ne1$. Therefore $w$ is primitive of order $30$, and we have the first chord of C.

### 7.2. Verification and completeness

Conversely let $w=e^{2\pi i k/h}$ be any primitive root of the indicated order in a row of Theorem 2. For each of its three exponent pairs $(j,\ell)$ the value of $ic$ is
$$
 F(w^j)+F(w^\ell)
 =2\,\frac{1-w^{j+\ell}}{(1-w^j)(1-w^\ell)}. \tag{17}
$$
All denominators are nonzero. To check equality within the row let $(a,b)$ be the first exponent pair. For each of the other pairs $(j,\ell)$ form
$$
 (1-X^{j+\ell})(1-X^a)(1-X^b)
 -(1-X^{a+b})(1-X^j)(1-X^\ell).
$$
In row A its remainder modulo $X^6-X^3+1$ is zero for both pairs. In rows B and C its remainder modulo $X^8+X^7-X^5-X^4-X^3+X+1$ is zero for all four pairs. For a direct check, expand the three factors on each side, subtract, and replace each highest power using $X^6=X^3-1$ or $X^8=-X^7+X^5+X^4+X^3-X-1$ until its degree drops below $6$ or $8$, respectively. These polynomials are $\Phi_{18}$ and $\Phi_{30}$. Their vanishing at $w$ also follows by factoring $w^9+1$ and $(w^{15}+1)(w+1)$, respectively. For A and B the first pair gives $\cot(\pi k/h)-\cot(2\pi k/h)=\csc(2\pi k/h)$. For C the first pair gives the sum printed in the table.

In each row the pairs are distinct and (17) is nonzero, as is clear from the first pair. The value cannot be $\pm2$. All endpoints for those two values have order dividing $24$ by Theorem 1, whereas the first endpoint in our rows has order $18$, $30$ or $15$. Therefore each row gives exactly the three displayed representations. Conversely, Section 7.1 supplies its first chord for any value with three representations. Since $F(e^{2\pi i r})=i\cot(\pi r)$ and $r\mapsto e^{2\pi i r}$ is injective on $(0,1)$, reading the endpoint pairs gives the complete list of sorted rational arguments.

Finally, equality of values forces equality of the three chord sets. In A the only primitive eighteenth root among the six endpoints is $w$. In B the only primitive thirtieth root is $w$. In C there is no primitive thirtieth root, and neither B nor C can contain a primitive eighteenth root. Within C the unique endpoint of order six is $w^5$, whose partner is $w^4$. Their quotient recovers $w$. Hence the families are disjoint and all parameters within a family are distinct. The count is
$$
 \varphi(18)+2\varphi(30)=6+8+8=22.
$$
This completes the proof of Theorem 2. $\square$

## 8. Formal proof record and scope

The libraries `Cotangent` and `CotTrio` use Lean 4.37.1 and Mathlib. The declarations are in the namespace `Cotangent`. The entry point for the combined results is `import CotTrio`. Theorems 1 and 2 concern the full set of sorted rational pairs, including equal arguments. Theorem 3 uses the algebraic line criterion (1) and twice the number of lines, $W$, from Section 2. A proposed finite list of contact lines at arbitrary roots of unity lies at a common finite order.

| Result | Modules and entry points |
| --- | --- |
| Endpoint counts and the sign descent | `Base`, `Chord`, `Extension`, `Galois`, `Contacts`, `Descent`. Use `ends_gap`, `sign_sum`, `weighted_coset`. |
| Section 3, including Theorem 3, part 2 | `ReductionTwo`, `Separate`, `Exceptions`, `Eight`. Use `Reduction.separate`, `exceptional_odd`, `exceptional_bound`. |
| Sections 4.1–4.3 | `WittResidue`, `WittJet`, `WittMoments`, `WittCubic`, `WittChords`, `WittMixed`, `WittAxis`. Use `Witt.mixed`, `Witt.division`, `Witt.exclude_three`, `Witt.Pencil.triple`. |
| Sections 4.4–4.5 | `CotSecond`, `CotSigns`, `CotSeparate`, `CotFifth`, `CotThird`, `CotEight`, `CotStrict`, `CotFour`. Use `Witt.translate`, `Witt.single_mixed`, `Witt.forced_eight`, `Witt.mixed_third`, `Witt.third_eight`, `Witt.Pencil.strict`, `tangent_four`, `tangent_total`. |
| Section 4.6 and Theorem 3, part 1 | `Divisibility`, `Orthogonal`, `CotFive`, `CotPencil`. Use `Chord.Touch.dichotomy`, `Tangent.normalized`, `Tangent.five_iff`, `Tangent.endpoints`. |
| Theorem 1 | `CotAngle`, `CotPole`, `CotBound`, `CotFinite`, `CotList`, `CotTheorem`. Use `chord_iff`, `endpoint_count`, `bounded_order`, `classification`, `solutions_two`, `solutions_neg_two`, `solutions_zero`, `finite_iff`. |
| Section 5 | `Cayley`, `Integral`, `EvenAngle`, `Conjugate`, `Mixed`, `EvenSplit`, `Halve`, `Descent` in `CotTrio`. Use `EvenStep.impossible`, `EvenStep.even_coset`, `Trio.second_tangent`, `Trio.reduce`. |
| Sections 6.1–6.3 | `Diagonal`, `Shift`, `PosShape`, `BothCert`, `BothShape`. Use `Witt.plus_third`, `Witt.minus_third`, `Witt.positive_zero`, `Witt.both_zero`. |
| Sections 6.4–6.5 | `NegRoots`, `NegCert`, `NegImpossible`, `MixShape`, `Trichotomy`. Use `Witt.negative_shape`, `Witt.negative_coincidence`, `Witt.forced_pent`, `Witt.Pencil.trichotomy`. |
| Section 7.1 | `ResidueOrders`, `Witness`, `OddCase`, `Descent`. Use `Witt.witness_of_template`, `Witt.odd_witness`, `witness_of_three`. |
| Section 7.2 and Theorem 2 | `Marks`, `Tables`, `Cyclotomic`, `Distinct`, `Classification`. Use `Trio.Table.exact_table`, `Trio.read_A`, `Trio.read_B`, `Trio.read_C`, `three_iff`, `count_three`, `at_least_three`. |

In Theorem 2 the formal tables use primitive roots $w$ and unordered pairs $\{w^j,w^\ell\}$. Their real value is defined as the imaginary part of the sum in (17) for the first chord. The parameterization $w=e^{2\pi i k/h}$ and the cosecant notation in the statement give the elementary trigonometric reading of these definitions. For the longer polynomial reductions the formal proofs establish the required identities or contradictions in arbitrary fields of characteristic two. In particular the remainders printed in Sections 6.3 and 6.4 describe a way to reproduce these contradictions by hand. The Lean proofs may eliminate the same variables in a different order.

The formal proof of the right-angle restriction in Section 4.6 uses divisibility of algebraic integers and geometric sums. The valuation calculation in the text is a separate proof. The formal construction of the five-line example checks the four trigonometric identities directly, then counts their endpoints with the tangent at $1$. The comparison with other work is a bibliographical discussion. Historical priority is not implied by the formal statements.

**Attribution and licences.** [Few Directions Project](https://github.com/cahos7381/few-directions). [@cahos7381](https://github.com/cahos7381) initiated and directed the project, proposed the original one-interior-point threshold, and requested literature research and Lean verification. OpenAI Codex developed the results, prepared the formal proofs and wrote this draft, with parallel Codex agents working on separate components. The project builds on [Paper I](https://github.com/cahos7381/few-directions/tree/b45eddefb6f08013c71b20d077cc06fc53794f9e) and [Paper II](https://github.com/cahos7381/few-directions/tree/1827eb848effe62845a12e52180a7d4f057c8fdc/paper/field-degree). The manuscript and project documentation are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Original Lean files and scripts use [Apache 2.0](https://www.apache.org/licenses/LICENSE-2.0). Preserve the notices and identify modifications on reuse. Mathlib and other third-party materials retain their own licences and acknowledgements. This is an unpublished draft for review.
