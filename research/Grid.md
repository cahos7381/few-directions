# Extremal conics in a square grid

How many points of a square grid can lie on one nonsingular conic? On sufficiently large grids, allowing the axis of a parabola to run parallel to a side is worth **exactly two points**. In the class with a nonzero mixed term, every winner is a translate or reflection of the same diagonal parabola.

[Paper](../paper/grid-conics/grid.pdf) · [LaTeX](../paper/grid-conics/grid.tex) · [Joint theorem](../Grid31/Grid/GridConics.lean) · [All conics](../Grid31/Grid/GridMain.lean) · [Nonzero mixed term](../Grid31/Oblique/GridObliqueMain.lean)

## The two counts

Take the closed lattice square $G_N=\lbrace 0,\ldots,N\rbrace^2$. There are **$N+1$ lattice points on each side**. For a real polynomial

$$
F(x,y)=ax^2+bxy+cy^2+dx+ey+f
$$

write $n_N(F)$ for the size of its zero set in $G_N$. The coefficients may depend on $N$. Two discriminants play different roles. In the [formal definitions](../Grid31/Grid/GridInput.lean) they are

$$
\begin{aligned}
\mathcal D &=4acf+bde-ae^2-cd^2-b^2f &&(\text{Form.disc}),\\
\Delta &= b^2-4ac &&(\text{Form.delta}).
\end{aligned}
$$

We require $\mathcal D\ne0$, which says the homogenized conic is nonsingular. Indeed, the determinant of the symmetric matrix with rows $(2a,b,d)$, $(b,2c,e)$ and $(d,e,2f)$ is $2\mathcal D$. Parabolas have $\Delta=0$.

Let $L=L(N)$ count the perfect squares among $1,25,49,\ldots,24N+1$. For all sufficiently large $N$ the two exact maxima are

| Conditions on $F$ | Maximum of $n_N(F)$ | All winners |
| --- | --- | --- |
| $\mathcal D\ne0$ | $2L$ | Parabolas with an axis parallel to a side, in the placements below |
| $\mathcal D\ne0$ and $b\ne0$ | $2L-2$ | Diagonal parabolas in the placements below |

The condition $b\ne0$ refers to the **original grid coordinates**. Ellipses and hyperbolas with $b\ne0$ compete in the second problem too. The threshold is uniform in the equation. The proof gives no numerical value for that threshold.

For a calculation using only integer operations, put $R=\lfloor\sqrt{24N+1}\rfloor$. Then

$$
L=\left\lfloor\frac{2\lfloor(1+R)/2\rfloor+1}{3}\right\rfloor,
\qquad
\left|2L-\frac{4\sqrt{6}}{3}\sqrt N\right|\le 2.
$$

Both numerical statements hold at every $N$. The identification of $2L$ and $2L-2$ with the two maxima is eventual. See [`count_formula` and `count_error`](../Grid31/Grid/GridFormula.lean).

## All equations and their full traces

Define

$$
H(t)=\frac{t(t-1)}6,\qquad
s_j=\left\lfloor\frac{3j+3}{2}\right\rfloor,\qquad
g_j=H(s_j)\quad (j=0,1,\ldots).
$$

For an integer $t$, the value $H(t)$ is integral precisely when $t\equiv0,1\pmod 3$. The $s_j$ list the positive allowed parameters, and $1-s_j$ list the others. Each level $g_j$ has both parameters. The first levels are $0,1,2,5,7,12,15,22,26$. Since $24g_j+1=(2s_j-1)^2$ and the $2s_j-1$ run through the positive integers coprime to six, exactly $L$ levels lie in $[0,N]$.

The following lists are up to multiplication of the equation by a nonzero real number. A reflection replaces a coordinate $z$ by $N-z$. The indicated traces use the same coordinates as the equations. Transform both back together to read the original grid points.

### Unrestricted maximum

Allow interchange of coordinates and reflection of either one. In these coordinates every maximizing equation takes the form

$$
(x-x_0)(x-x_0-K)=6K^2(y-y_0),
$$

where $K\ge1$, $x_0$ and $y_0$ are integers. Choose one of the following placements.

| First index $i$ | Vertical placement |
| --- | --- |
| $0$ | $0\le y_0\le N-g_{L-1}$ |
| $1$ | $y_0=-1$ and $N=g_L-1$ |

Put $S=s_{i+L-1}$. The horizontal condition is $K(S-1)\le x_0\le N-KS$. The full trace consists of

$$
(x_0+Kt,\ y_0+H(t)),\qquad
t\in\lbrace s_j,1-s_j\rbrace,\quad i\le j<i+L .
$$

Every admissible choice works. The second placement drops the level $g_0=0$ and admits $g_L$ one step before it would enter the unshifted square. See [`Shape`](../Grid31/Grid/GridShape.lean), [`Placement`](../Grid31/Grid/GridBlock.lean) and the [real equation](../Grid31/Grid/GridRealShape.lean).

### Nonzero mixed term

Allow reflection of either coordinate. Take integers $0\le x_0,y_0\le N-g_{L-1}$ and write $X=x-x_0$, $Y=y-y_0$. All maximizing equations are given by

$$
(X-Y)^2=3(X+Y)-2.
$$

The full trace consists of

$$
(x_0+H(t+3),\ y_0+H(t)),\qquad
t\in\lbrace s_j:0\le j<L-2\rbrace
\ \cup\ \lbrace 1-s_j:0\le j<L\rbrace .
$$

Here $H(t+3)-H(t)=t+1$ recovers $t$ from the point. The displayed parameters yield $2L-2$ distinct points. The equation is symmetric in $X$ and $Y$. See [`Oblique.Copy`](../Grid31/Oblique/GridObliqueExtract.lean), its [real equation](../Grid31/Oblique/GridObliqueReal.lean) and its [trace](../Grid31/Oblique/GridObliqueTrace.lean).

**Example.** For $N=25$, we have $L=8$ and $g_8=26$. The exceptional placement $(x-12)(x-13)=6(y+1)$ gives 16 points. The diagonal equation $(x-y)^2=3(x+y)-2$ gives 14. The example illustrates both constructions without assuming the eventual theorems apply at $N=25$.

## Why the two points are lost

The proof counts a single integer parameter for each grid point. At maximal density, every coordinate that depends quadratically on the parameter has to run through translates of the levels $g_j$. When both coordinates are quadratic, their allowed parameters have to match. This forces a shift of three, which removes exactly two values at one end.

### 1. Reduce real coefficients to bounded integers

Any five points on a nonsingular conic determine its equation up to scale. No three are collinear. To isolate one of the five evaluations, pair the other four and multiply the two line equations. Their product vanishes at those four points and is nonzero at the fifth. Thus the evaluation map on polynomials of degree at most two has rank five.

For $N\ge7$, evaluate all polynomials with six coefficients in $\lbrace 0,\ldots,N^{16}\rbrace$ at the five points. Each output coordinate is an integer in $[0,7N^{18})$. There are more polynomials than possible outputs. Subtracting two with the same output and dividing by the coefficient gcd gives a primitive integral equation of height at most $N^{16}$. The rank argument makes it proportional to the given real equation on the entire plane. See [`Model.real_model`](../Grid31/Model/ModelEnd.lean).

If $\Delta\ne0$, an integral shear can arrange $a\ne0$. Completing the square in the resulting coordinates gives

$$
(\Delta y+bd-2ae)^2-\Delta(2ax+by+d)^2=-4a\mathcal D\ne0.
$$

The two linear expressions determine $(x,y)$. Extracting the square part of $\Delta$ gives a norm equation of polynomial height. The [divisor and size bound](../Grid31/Pell/PellCount.lean) implies that for each fixed positive integer $k$ the number of points has $k$th power at most $N$ eventually. This is [`Pell.uniform`](../Grid31/Pell/PellEnd.lean) for integral models. Taking $k=3$ suffices to eliminate every nonparabolic competitor near the two maxima.

### 2. A common parameter for both coordinates

When $\Delta=0$, the quadratic part factors as $A(ux+vy)^2$ with integral $A,u,v$ and $\gcd(u,v)=1$. Since $\mathcal D=-A(ue-vd)^2$, choose signs so $m=ue-vd>0$. Complete $t=ux+vy$ to a unimodular coordinate system $(t,r)$. Our equation becomes $At^2+Jt+f+mr=0$. Each $t$ therefore specifies a point. See [`Form.frame`](../Grid31/Grid/GridFrame.lean).

Subtract the equation at a reference point, denoting $t-t_*$ by $h$ and $2At_*+J$ by $B$. We obtain $m\mid h(Ah+B)$ and $\gcd(m,A,B)=1$. For the latter, a common prime would divide $J$, then $d,e$, then $f$ by the reference equation. This would violate primitivity.

Choose the largest $g>0$ with $g^2\mid m$ and $g\mid B$. Write $m=g^2M$ and $B=gU$. The [compression lemma](../Grid31/Grid/GridCompress.lean) gives $h=gs$ and $M\mid s(As+U)$. In fact each prime $p\mid g$ must divide $h$ by reduction modulo $p$. Substitute $h=ph'$ and cancel $p^2$ to repeat. In the reduced congruence $p^2\mid M$ forces $p\nmid U$.

Label $s$ by the set of prime divisors of $M$ that divide $s$. Two parameters with the same label agree modulo $M$. To see this at $p^e\Vert M$, suppose $p\mid s$. Either $e=1$ or $p\nmid U$, so in both cases $p^e\mid s$. When $p\nmid s$, we have $p^e\mid As+U$ and $A$ is a unit modulo $p$. Each label thus fixes one residue class. See [`Reduced.spacing`](../Grid31/Grid/GridResidue.lean).

### 3. The count forces denominator six

Either original coordinate $W$ satisfies $M(W-W_*)=a_0s^2+b_0s$ with integer coefficients. The two quadratic coefficients are $vA$ and $-uA$. Take one with $R_0=|a_0|>0$. On either side of its vertex,

$$
R_0(s-s')^2\le M|W-W'|\le MN .
$$

The congruence spacing gives, for $n$ points and $\alpha$ distinct labels,

$$
n\le 2\alpha(k+1),\qquad
k=\left\lfloor\sqrt{\frac{N}{MR_0}}\right\rfloor.
$$

We have $\alpha\le 2^{\omega(M)}\le\tau(M)$, with $\omega$ counting distinct prime divisors and $\tau$ counting positive divisors. Since $M\le N^{40}$, the divisor estimate gives $100\alpha^2\le N$ eventually. Except at $(M,R_0,\alpha)=(6,1,4)$,

$$
15\alpha^2\le32MR_0 .
$$

Indeed $4^{\omega(M)}/M$ is at most the product of $4/p$ over $p\mid M$. The factors from 2 and 3 together give $8/3$. Any additional prime contributes at most $4/5$, and a repeated prime costs at least a factor of two. At $M=6$ one checks $R_0\ge2$ or $\alpha<4$ directly. The [label estimate](../Grid31/Grid/GridBudget.lean) and [`Window.rigid`](../Grid31/Grid/GridWindow.lean) then give, outside the exceptional triple,

$$
n^2\le \tfrac92\alpha^2 k^2+36\alpha^2
\le (9.6+0.36)N<10N .
$$

For large $N$ even $(2L-2)^2>10N$. Thus every quadratic coordinate near either optimum must have the exceptional triple. Reflecting that coordinate if necessary gives $6(W-W_*)=s(s+B')$. All four labels occur, including a parameter coprime to six. Consequently $B'$ is coprime to six and $\beta_W=(B'+1)/2$ is an integer in the allowed classes modulo three. We obtain

$$
W=d_W+H(s+\beta_W),\qquad d_W\in\mathbb Z.
$$

This is [`Window.profile`](../Grid31/Grid/GridProfile.lean), applied to the [two coordinates](../Grid31/Grid/GridBridge.lean). The same $s$ works for both.

### 4. Which translates fit?

Let $P_d$ consist of the integers $t$ with $H(t)$ integral and $0\le d+H(t)\le N$. The allowed $j$ form a consecutive block of levels. The [level inequalities](../Grid31/Grid/GridLevels.lean) give

$$
g_{i+h}-g_i\ge g_h,\qquad
g_{i+h}-g_i\ge g_{h+1}\quad\text{if }i,h\ge2.
$$

The first inequality rules out $L+1$ levels. The second prevents a full block of $L$ levels from starting at $i\ge2$ for large $N$. At $i=0,1$ the endpoint conditions give exactly the two placements in the table. In particular $|P_d|\le2L$.

At $2L$ points every quadratic coordinate uses its entire $P_d$. Its smallest and largest parameters sum to one and hence give equal values of that coordinate. If both coordinates were quadratic, the two extreme values of $s$ would give the same point. Thus [one coordinate is linear](../Grid31/Grid/GridFull.lean). After swapping axes and reflecting, it has the form $x=x_0+Kt$ with $K=g>0$, and $y=y_0+H(t)$. The extreme parameters give the horizontal bounds. Eliminating $t$ gives the stated equation. The [equation identification](../Grid31/Grid/GridIdentify.lean) holds at all real pairs $(x,y)$.

### 5. The shift forced by the endpoints

With $b\ne0$, both $u$ and $v$ are nonzero. Suppose there are at least $2L-2$ points. We have two quadratic coordinates. The shifts $\beta_x,\beta_y$ are distinct, since equal shifts would force collinearity. They agree modulo three. Indeed $s=0$ occurs, so each shift is $0$ or $1$ modulo three. If they differ modulo three, the two integrality conditions force $3\mid s$ for every parameter, contrary to the four labels.

By symmetry put $h=\beta_x-\beta_y>0$ and $t=s+\beta_y$. Thus $h\ge3$ and the two parameters are $t+h$ and $t$. Let $S_x,S_y$ be the maxima of $P_{d_x},P_{d_y}$. Their minima are $1-S_x,1-S_y$. At most two parameters of either set can be missing. Since $s_{j+2}=s_j+3$, the three largest values span three units, as do the three smallest. At least one of the top three $y$ parameters and one of the bottom three $x$ parameters occur. Hence

$$
S_y-3+h\le S_x,\qquad S_x-3+h\le S_y .
$$

Adding forces $h=3$ and then $S_x=S_y$. The two largest $y$ parameters now overshoot the $x$ endpoint. The two smallest $x$ parameters undershoot the $y$ endpoint. These exhaust the allowable omissions, so both sets have size $2L$ and exactly $2L-2$ points occur.

A full block includes the level with parameters $-3,4$. The realized $y$ parameter $-3$ gives the $x$ parameter $0$, and the realized $x$ parameter $4$ gives the $y$ parameter $1$. Thus both offsets are nonnegative. Both blocks start at zero. Eliminating $t$ gives the diagonal parabola and the missing parameters give precisely the trace above. See [`match_windows`](../Grid31/Oblique/GridObliqueBlock.lean) and [`aligned`](../Grid31/Oblique/GridObliqueProfile.lean).

## Relation to earlier work

The order of growth has a classical setting. The general curve bound of Bombieri and Pila gives $N^{1/2+o(1)}$ in degree two, and a uniform $O(\sqrt N\log N)$ bound follows after the integral reduction from the affine curve theorem of Castryck, Cluckers, Dittmann and Nguyen. [Bombieri–Pila, Theorem 5 and the following paragraph](https://people.maths.ox.ac.uk/pila/Ovals.pdf#page=17) · [Castryck et al., Theorem 3](https://arxiv.org/pdf/1904.13109#page=4)

The subpower estimate for nonparabolic conics is also known. Apply Konyagin and Shparlinski with height and side bound $N^{16}$ after the five-point reduction. [Konyagin–Shparlinski, Lemma 5](https://arxiv.org/pdf/1012.1444v2#page=5)

For an integral parabola, swap coordinates if necessary to make $a\ne0$. Completing the square gives

$$
(2ax+by+d)^2=(2bd-4ae)y+d^2-4af.
$$

As $y$ runs through the rows, the right side is an arithmetic progression of length $T=N+1$. Its step is nonzero by nonsingularity. Each occupied row gives a square, and each row has at most two points. Thus a uniform comparison with $24j+1$ gives the unrestricted numerical upper bound once the nonparabolic cases are removed.

* The progression $24j+1$, its generalized pentagonal indices and uniqueness questions at lengths where the count increases are classical in the strong form of Rudin's problem. The optimal limiting coefficient $\sqrt{8/3}$ for squares in a fixed progression is also known. [González-Jiménez and Xarles](https://arxiv.org/pdf/1301.5122) · [Hajdu and Tengely, Theorem 1](https://link.springer.com/content/pdf/10.1007/s11139-020-00331-5.pdf#page=3)
* Henriksson's public Lean statement `strong_ranges` covers integral starts, positive integral steps and in particular $T\ge17877$. Reverse the progression if necessary. This gives the numerical row comparison. [Henriksson, revision `4137d599`](https://github.com/ad-he-nx/strong-super-strong-rudin-lean/blob/4137d59996089609c9ca5d5a8fefc28098d5166f/RudinSolution.lean)
* Koc proves strict comparison for primitive progressions with polynomially bounded positive step different from 24 and nonnegative start. Kravatskiy's note gives the coefficient separation and **both** translations used above. In its notation $T=N+1$, $t_L=g_{L-1}$ and $t_{L+1}=g_L$. Its second family $24j+25$ gives precisely $y_0=-1$ and $N=g_L-1$. Its argument for arbitrary step sizes assumes a height theorem. In this grid problem five points already supply polynomial height. [Koc, `strict_polynomial_competitors`](https://github.com/vincentkoc/solved-conjectures/blob/1b550b81d0bfb47077a068c22091aa87aa14c66e/research/wikipedia/rudin-squares/RudinPolynomialExtremal.lean#L84-L86) · [Kravatskiy, §§2–3](https://github.com/alexlegeartis/RudinConjecture/blob/d914ac1eac6ae511e6a06e571e1b433faf36bc7d/research/notes/eventual-classification.md)

These comparisons explain the arithmetic input to the problem. Recovering the horizontal dilation and the whole equation requires the geometric equality argument. With a nonzero mixed term, the signed parameters of the two coordinates must also describe the very same points. The endpoint argument above accounts for that additional constraint. We claim no priority for the arithmetic benchmark, coefficient separation or one-dimensional placements.

## Formal scope and credits

Import `Grid31`. In namespace `Directions.Grid`, `grid_conics` combines both equality classifications and `grid_gap` states the difference of the maxima. The results `grid_full` and `grid_oblique_full` start with an arbitrary subset of the board on the curve of size at least the respective maximum. They identify that subset with the complete listed trace. The size thresholds in individual estimates, including $10000$ in [`near_large`](../Grid31/Oblique/GridObliqueBlock.lean), do not give a cutoff for the whole theorem.

The [integral interpolation argument](../Grid31/Model/ModelUnique.lean) adapts the project's [five-point method](../Directions/Occupancy/HullFive.lean) to integer pairs. The grid proof imports Mathlib and local grid modules. The outside progression proofs are cited for comparison and are independent of the Lean proof here. The [power theorem](Power.md) treats a different extremum and permits reducible conics.

[@cahos7381](https://github.com/cahos7381) initiated and directed the Few Directions Project. OpenAI Codex developed the arguments, checked the literature, formalized the proofs and wrote this guide. The exposition is a research draft open to independent review. [Documentation under CC BY 4.0](../LICENSE-CC-BY) · [Code under Apache 2.0](../LICENSE-APACHE)
