# Odd point sets with the minimum number of directions

*Few Directions Project · Research draft*

[117 coordinate models](CriticalCatalogue.md) · [Results](../RESULTS.md) · [Verification](../VERIFICATION.md) · [Earlier work](#earlier-work-and-scope)

Let $P$ be a finite set of $n$ real planar points, not all on one line. Count each unoriented direction of a joining line once, including the vertical direction. Write $m(P)$ for the count. Ungar's lower bound is $m(P)\ge 2\lfloor n/2\rfloor$. [Ungar, 1982](https://www.sciencedirect.com/science/article/pii/0097316582900450)

**The classification.** Suppose $n$ is odd. Then $m(P)=n-1$ exactly when $P$ is an invertible real affine image of a member of the four families below or of one of **117 sporadic models**. The sporadic models represent distinct affine classes outside the four families. Of these classes, 110 have central symmetry and seven lack it. [Formal classification](../Atlas31/SporadicMain.lean) · [Unique parameters](../Odd31/FullIndex.lean)

Two sharp thresholds follow.

| Property of every odd equality case of size $n$ | Least integer cutoff $n\ge n_0$ | First odd size covered | Obstruction immediately below |
| --- | ---: | ---: | --- |
| Central symmetry | 14 | 15 | Three 13-point classes |
| Membership in the four families | 50 | 51 | The $7\times7$ grid, with 48 directions |

This guide calls the odd equality cases **critical**. Collinear triples are allowed. [Paper I](../paper/README.md) studied a different threshold under the hypothesis that no three points are collinear. The present proof draws on the earlier library's [stationary median](../Directions/Reduction/JamisonMedian.lean), direction counts and affine coordinates. It does not require an asymptotic size threshold or a conic hypothesis.

- [The four families](#the-four-families) gives precise boundary conventions.
- [Why the list closes](#why-the-list-closes) explains the reduction from arbitrary real coordinates to finite checks.
- [Census by size](#census-by-size) and [coordinate fields](#coordinate-fields) distinguish affine classes from order types.
- [Order and parallelism](#order-and-parallelism) gives counts for all odd sizes and a rigidity statement about permutations.
- [Even sets and completion](#even-sets-and-completion) describes exactly what one-point deletion recovers.
- [Primitive segments](#primitive-segments) classifies four failures and records a separate 29-point example.

## The four families

Write $D(S)=\{0\}\cup S\cup(-S)$ for a finite set of vectors. Use $e=(1,0)$, $f=(0,1)$ and

$$
 X(A,B)=D\bigl(\{ae:a\in A\}\cup\{bf:b\in B\}\bigr),\qquad
 G(q,a)=\{q^i:0\le i<a\}.
$$

All progression indices are integers. The models are as follows.

1. **Even regular polygon with centre.** Write $U_s$ for a regular $2s$-gon together with its centre, $s\ge2$.
2. **Bipencil.** Take $X(A,\{1\})$ for an arbitrary finite nonempty $A\subset(0,\infty)$. The positive radii on the long axis can have arbitrary ratios.
3. **Exponential cross.** Take $X(G(q,a),G(q,b))$ with $q>1$ and $a,b\ge2$.
4. **Tricolumnar array.** Take
   $$
   \begin{aligned}
     H(u,v)&=\{1,\ldots,u\}\cup\{j+1/2:0\le j<v\},\\
     R(r,u,v)&=D\bigl(\{xe:x\in H(u,v)\}\cup\{(j,1):0\le j<r\}\bigr)
   \end{aligned}
   $$
   with $r\ge2$ and $u,v\ge0$. Either or both middle chains may be empty. The lower row consists of $(-j,-1)$.

Each model attains equality. In the chart $x/y$ on the nonhorizontal directions, the axes give the two axis directions and the ratios $\pm a/b$ for $a\in A,b\in B$. In both axis families $\lvert A/B\rvert=\lvert A\rvert+\lvert B\rvert-1$. For the rows, the nonhorizontal directions have coordinates $j$, $j\pm x$ or $(j+k)/2$. They fill the integers from $-u$ to $r-1+u$ and the strict half-integers from $1/2-v$ to $r-3/2+v$. Including the horizontal gives $2(r+u+v)$. For the polygon, chord and radial angles are multiples of $\pi/(2s)$ modulo $\pi$ after a rotation. The direction bound then gives equality. See the [axis and row definitions](../Critical31/Geometry/CriticalModels.lean), [polygon characterization](../Critical31/Spokes/CentrexPolygon.lean), [converses](../Critical31/Geometry/CriticalFamilies.lean) and [endpoints](../Critical31/Geometry/CriticalEndpoints.lean).

**Removing overlaps.** For the bipencil normalize $\min A=1$ and require $\lvert A\rvert\ge2$. For crosses impose $a\le b$. Keep only row parameters with $r\ge3$ or $u+v\ge2$. Keep all polygons. The small coincidences, up to affine equivalence, are

$$
 X(\{1\},\{1\})\sim R(2,0,0)\sim U_2,\qquad
 R(2,1,0)\sim U_3,\qquad R(2,0,1)\sim R(3,0,0).
$$

Together with the numbered sporadic models this gives exactly one parameter for every affine class. The affine map realizing that parameter can have many choices. [Reduction](../Odd31/Index/FamilyNormalize.lean) · [Uniqueness](../Odd31/Index/FamilyUnique.lean) · [Family memberships](../Odd31/Index/FamilyOverlap.lean)

## Why the list closes

### A fixed median and a sharp count in every gap

Write $n=2N+1$. Every one-point deletion is noncollinear. Otherwise the $2N$ points left on the line and the deleted point would already give $2N+1$ directions. By the even lower bound every deletion retains all directions.

A critical set has a unique **centrex**, a point $o\in P$ such that each open ray from $o$ carries as many points as its opposite. One way to find it is to rotate a generic projection axis through a half-turn. In each of the $2N$ changes of projection order the tied blocks reverse. The equality case for the even deletions forces the median label of the odd set to stay fixed. A reversal through that label has equally many points on either side of it, giving the ray condition. Conversely the ray condition keeps the rank constant through the half-turn. Reversal forces this rank to be the median, proving uniqueness. [Median argument](../Directions/Reduction/JamisonMedian.lean) · [Passage to rays](../Critical31/Geometry/CriticalCentrex.lean)

Translate $o$ to the origin. Number the occupied rays cyclically, with ray $i+s$ opposite ray $i$. Write their occupancies as $d_i=d_{i+s}$, so $\sum_{i=0}^{s-1}d_i=N$. Choose vectors $e_i$ along the rays, $e_{i+s}=-e_i$, and write the two opposite point sets as $U_i e_i$ and $-V_i e_i$ for positive radius lists $U_i,V_i$.

The $s$ directions through the centrex divide the projective circle into gaps. In the gap from $e_i$ to $e_{i+1}$, chords joining opposite sides of consecutive lines give directions parametrized by the two quotient sets $U_i/V_{i+1}$ and $V_i/U_{i+1}$. Each has at least $d_i+d_{i+1}-1$ elements. Indeed, in the quotient matrix a path that successively increases the numerator or decreases the denominator gives that many distinct increasing values. The lower bounds exhaust the entire budget,

$$
 s+\sum_{i=0}^{s-1}(d_i+d_{i+1}-1)=2N.
$$

Consequently both quotient sets coincide and fill the gap. In a nonsingleton pair, equality on every path forces all entries on a common antidiagonal to agree. Comparing neighbours gives geometric progressions of a common ratio. Comparing the two descriptions of the same gap, also when one list is a singleton, gives $V_i=t_iU_i$ and $t_it_{i+1}=1$. If all $t_i=1$ there is central symmetry. Otherwise $s$ is odd and the factors alternate between $T>1$ and $T^{-1}$. Equal occupancies alone leave this second possibility open. [Ordered rays](../Critical31/Fan/CriticalFanBuild.lean) · [Saturation](../Critical31/Fan/CriticalFanGaps.lean) · [Symmetry](../Critical31/CentralSymmetry.lean)

### What the local tests force

Two occupied lines give an axis model by the quotient argument. For $s\ge3$ split according to how many points lie on each occupied ray.

- **Unequal opposite scales.** If any ray is multiple, the asymmetric local tests force $N\le6$. With all rays single, $s\ge6$ already forces equal scales. The remaining configurations reduce to the [seven models without central symmetry](../Atlas31/Asymmetric/LowAsymmetric.lean). Their sizes are $7,7,9,11,13,13,13$. This proves sharpness of the symmetry threshold. [Multiple rays](../Critical31/Spokes/CentrexAsymm.lean) · [Single rays](../Critical31/Rational/CriticalAsymSingle.lean)
- **All radii paired, every ray single.** If $s\ge9$, the only possibilities are the tricolumnar array and the polygon with centre. With one point $p_i$ per ray the intervening gap has just the direction $p_i+p_{i+1}$. Successive sums and differences constrain short strings of points. Four consecutive collinear ones propagate to rows. Otherwise the resulting common recurrence $p_{i+2}=a p_{i+1}-p_i$ leads to an affine regular polygon. The cases $3\le s\le8$ leave seven sporadic models. [Long strings](../Critical31/Singleton/SingleEnd.lean) · [Short strings](../Atlas31/Singleton/SingleMiniEnd.lean)
- **All radii paired, every occupied ray multiple.** The local restrictions force $N\le20$. The remaining finite classification gives twelve sporadic models. [Bound](../Critical31/Spokes/CentrexRepeated.lean) · [Representatives](../Atlas31/Repeated/SmallListed.lean)
- **All radii paired, single and multiple rays both present.** Start at a multiple ray followed by a single ray. For $N\ge25$ the outcome is necessarily tricolumnar. The smaller cases outside the four families supply the remaining 91 centrally symmetric classes. [Large case](../Critical31/Mixed/MixedMain.lean) · [Small case](../Atlas31/Assembly/AtlasMixed.lean)

The mixed case illustrates how the finite tests enter a claim about arbitrary real coordinates. Normalize the first two ray vectors to a basis and the least radius to 1. A consecutive string of rays may retain only initial portions of its first and last radius lists. Each omitted endpoint deletes a direction at the corresponding end of a gap, by the path argument above. Sums of retained vectors still have to hit retained directions. Differences pointing inside the retained arc must also match known directions. These are exact restrictions on extensions of a string. The [symbolic tests](../Critical31/Symbolic/CertMixedEnd.lean) handle the free initial parameter. A [finite transition graph](../Critical31/Graph/CriticalMixed.lean) handles the remaining extensions after the row cases are removed.

For the graph argument one chooses a realizable state of least rank. The extension rule cannot lower its rank. At equal rank a fixed vector $x$ in the original plane continues to satisfy $\det(x,p_j)>0$ as the last ray advances. A half-turn gives $p_{j+s}=-p_j$, contradicting that sign. Thus the graph excludes indefinite continuation, even for sets whose sizes were never bounded in advance. [Advancement and contradiction](../Critical31/Mixed/MixedTrack.lean) · [Assembly of the cutoff theorem](../Critical31/Jamison.lean)

Finally, a covering argument alone would allow duplicates and false positives. The formal proof checks each listed model for criticality and exclusion from the four families. For centred models it also checks separation using size and the determinant moment

$$
 b(x)=\sum_{y\in P}\det(x,y)^2,\qquad
 \frac{\sum_{x\in P} b(x)^2}{(\sum_{x\in P} b(x))^2}.
$$

The determinant factor cancels after an invertible linear change. An affine map between centred models sends the centre to the centre. The remaining seven entries are checked separately. See the [moment](../Atlas31/Invariant/MomentAffine.lean), [distinct tags](../Atlas31/Invariant/MomentTags.lean), [validity and pairwise separation](../Atlas31/Assembly/SporadicList.lean) and [coverage](../Atlas31/Assembly/SporadicCover.lean).

## Census by size

The first three counts concern **affine** classes outside the four families. The next column identifies classes under ordinary order equivalence. The last counts classes of $(n-1)$-point sets obtained by one deletion from the models in that row. Unlisted sizes contribute zero.

| $n$ | With central symmetry | Without | Affine total | Order types | Deletions |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 7 | 0 | 2 | 2 | 2 | 8 |
| 9 | 4 | 1 | 5 | 3 | 25 |
| 11 | 17 | 1 | 18 | 14 | 85 |
| 13 | 20 | 3 | 23 | 21 | 98 |
| 15 | 15 | 0 | 15 | 15 | 87 |
| 17 | 19 | 0 | 19 | 19 | 111 |
| 19 | 4 | 0 | 4 | 4 | 22 |
| 21 | 6 | 0 | 6 | 6 | 41 |
| 23 | 7 | 0 | 7 | 7 | 57 |
| 25 | 4 | 0 | 4 | 4 | 26 |
| 27 | 1 | 0 | 1 | 1 | 9 |
| 29 | 4 | 0 | 4 | 4 | 39 |
| 31 | 2 | 0 | 2 | 2 | 9 |
| 33 | 1 | 0 | 1 | 1 | 11 |
| 35 | 2 | 0 | 2 | 2 | 23 |
| 37 | 1 | 0 | 1 | 1 | 6 |
| 45 | 1 | 0 | 1 | 1 | 9 |
| 47 | 1 | 0 | 1 | 1 | 15 |
| 49 | 1 | 0 | 1 | 1 | 10 |
| **Total** | **110** | **7** | **117** | **109** | **691** |

[Affine census and uniqueness at size 49](../Atlas31/SporadicCensus.lean) · [Order counts](../Odd31/Order/OrderExtras.lean) · [Deletion counts](../Odd31/Punctures/PunctureCensus.lean) · [Grid witness](../Critical31/Grid/SevenEnd.lean) · [Literal slopes and cutoffs](../Critical31/SharpFour.lean)

## Coordinate fields

Let $\mathbb Q\subseteq K\subseteq\mathbb R$. A point set is realizable over $K$ if some invertible real affine map sends it into $K^2$. Equivalently one can choose an affine frame on the point set and test coordinates in that frame. A different noncollinear triple changes an existing $K$-frame by a map defined over $K$. [Frame equivalence](../Atlas31/SporadicCoordinates.lean)

In the reduced families the field requirements are simple. The pencil needs all normalized radii in $K$, the cross needs $q\in K$, and every row model works over $\mathbb Q$. The polygon $U_s$ requires the real trace $\zeta+\zeta^{-1}$ of a primitive $(2s)$th root of unity. [Family conditions](../Odd31/Index/CanonicalFields.lean) · [Trace definition](../Directions/Arithmetic/Arithmetic28Axes.lean) · [Unified criterion](../Odd31/FullIndex.lean)

For the sporadic classes let $I_j$ be the indicator of $\sqrt j\in K$ for $j=2,3,5$. Let $I_h$ indicate membership in $K$ of the real root $h$ of $h^3=h^2+1$ in $(7/5,3/2)$. The respective numbers $A(K)$ of realizable affine classes and $O(K)$ of realizable ordinary order types are

$$
\begin{aligned}
 A(K)&=75+18I_2+2I_3+21I_5+I_h,\\
 O(K)&=75+15I_2+2I_3+15I_5\\
 &\quad+\max(I_2,I_5)+\max(I_h,I_5).
\end{aligned}
$$

The representatives used to compute $O(K)$ must themselves be odd critical sets outside the four families. These counts concern realizations under the exact direction constraint. For instance entry 116 needs the cubic root, but entry 115 has the same order type and uses only $\sqrt5$. This accounts for the last maximum. [Coordinate counts](../Atlas31/SporadicCoordinates.lean) · [Order-type counts](../Odd31/Order/OrderFields.lean) · [Repeated order types](CriticalCatalogue.md#checks)

Now allow **one common** number field $K$ with $[K:\mathbb Q]\le D$. Each row gives the greatest number of classes attainable at that budget. The last row concerns only deletions whose odd completion is sporadic.

| $D$ | 1 | 2–3 | 4–7 | 8–23 | 24 or more |
| --- | ---: | ---: | ---: | ---: | ---: |
| Affine classes | 75 | 96 | 114 | 116 | 117 |
| Ordinary order types | 75 | 92 | 107 | 109 | 109 |
| Deletion classes | 485 | 588 | 677 | 686 | 691 |

The smallest field containing representatives of every order type is $K_0=\mathbb Q(\sqrt2,\sqrt3,\sqrt5)$, of degree 8. All affine classes, and likewise all their deletion classes, require $K_0(h)$ of degree 24. Each selected quadratic generator doubles the degree, and the cubic generator contributes a factor of three. Testing the subsets of these generators yields the table. One can attain the columns by adjoining $\sqrt5,\sqrt2,\sqrt3,h$ successively to $\mathbb Q$. [Degree calculation](../Odd31/Index/FieldProfiles.lean) · [Affine optimum](../Odd31/FieldOptimum.lean) · [Order optimum](../Odd31/OrderOptimum.lean) · [Deletions](../Odd31/PunctureFields.lean)

## Order and parallelism

For ordered tuples of points put

$$
 \chi(a,b,c)=\operatorname{sgn}\det(b-a,c-a),\qquad
 \psi(a,b,c,d)=\operatorname{sgn}\det(b-a,d-c).
$$

An order isomorphism is a bijection preserving $\chi$ up to one global sign. Collinear triples contribute zero. Adding parallelism means preserving the zero set of $\psi$ in both directions. Preserving the full signs of $\psi$ up to one global sign defines directed chord equivalence. On critical sets the last two tests are equivalent, even for a specified order isomorphism with its given sign. [Order definition](../Odd31/Order/OrderBasic.lean) · [Parallel and chord tests](../Odd31/Order/OrderParallel.lean) · [Classification](../Odd31/Order/OrderClassify.lean) · [Specified maps](../Odd31/Automorphisms/OrderAutoIso.lean)

For sporadic sets the integer

$$
 S(P)=\sum_{a\in P}\left(\sum_{b\in P}
             \left(\sum_{c\in P}\chi(a,b,c)\right)^2\right)^2
$$

is a complete invariant of ordinary order type. The innermost sum is the signed difference between the numbers of points on the two sides of a line. The squares remove the global sign. On the finite list, equality of the scores can be checked against explicit order isomorphisms. Six pairs and one triple coalesce, leaving 109 order types. The 110 centrally symmetric classes give 103 types and the other seven give six. Recording parallelism separates all 117. [Score theorem](../Odd31/Order/OrderCritical.lean) · [Groups with equal scores](CriticalCatalogue.md#checks)

The infinite families also admit short tests. Use the reduced parameters from the first section.

- For polygons retain $s$. On two axes retain the sorted pair of positive arm sizes. For crosses, comparing mixed chord directions only requires comparing sums of exponents because $q>1$. Arbitrary pencil radii retain their order.
- For rows retain $r$, $u+v$, $\min(u,\lfloor(r-1)/2\rfloor)$ and $\min(v,\lfloor r/2\rfloor)$ for ordinary order. With parallelism, retain $r,u,v$ in full. Indeed, the triple $(x,0),(j,1),(-k,-1)$ has determinant $2x-(j-k)$. Only radii below $r/2$ can be detected individually by such collinearities. Parallel chords testing $x$ and $x+1$ then recover each entire chain. [Family tests](../Odd31/Order/OrderFamilyCode.lean)

At $n=2N+1$ with $N\ge4$, the contributions from the four families to the ordinary and parallel counts are respectively

$$
 N+\left\lfloor N^2/4\right\rfloor,\qquad
 1+\left\lfloor N^2/2\right\rfloor.
$$

Add the order column of the census to the first number and the affine column to the second. For $N\ge25$ both corrections vanish. At $N=2$ the totals are $(1,1)$ and at $N=3$ they are $(5,5)$. There is no critical triple. [Family summation](../Odd31/Order/OrderSums.lean) · [All sizes](../Odd31/OrderTotal.lean)

**Rigidity of a permutation.** Every order automorphism of a critical realization extends uniquely to an invertible affine map. More generally, for a specified order isomorphism $P\to Q$ of critical sets, an affine extension exists exactly when the two sets are affinely equivalent. For this deduction compose with the inverse of any affine equivalence. Three noncollinear points give uniqueness. The theorem does not assert that two sets of the same ordinary order type are affinely equivalent.

A sign and the images of two distinct points already determine an order automorphism, a special case of a result for oriented matroids. [Miyata, Corollary 4.3](https://arxiv.org/pdf/1301.6451#page=15) The additional issue is whether the permutation is affine on the particular realization. This is tested by the family models and by [finite certificates](../Odd31/Automorphisms/OrderAutoCertificate.lean). The [extension theorem](../Odd31/Automorphisms/OrderAutoIso.lean) and [refined counts](../Odd31/OrderAutoEnd.lean) also distinguish the numbers of orientation-preserving and orientation-reversing automorphisms.

## Even sets and completion

Suppose now that $P$ is noncollinear, $n$ is even and $m(P)=n$. A **completion** is a point $a\notin P$ such that adjoining $a$ creates no new direction. Equivalently, $P\cup\{a\}$ is odd critical.

**Uniqueness at every size.** Two distinct completions $a,b$ would add at most the single direction of $ab$ to the original $n$ directions. The resulting set has even size $n+2$ and needs at least $n+2$ directions. Conversely deleting any one point of an odd critical set preserves every direction. Thus an affine equivalence between two such deletions extends to their completions and carries the two missing points to each other. [Deletion](../Odd31/Even/EvenDelete.lean) · [Uniqueness](../Odd31/Even/EvenComplete.lean) · [Marked classification](../Odd31/EvenEnd.lean)

**Existence.** Say a set is nearly symmetric if it has central symmetry or becomes centrally symmetric after one deletion. For $n\ge14$, a completion exists exactly when $P$ is nearly symmetric.

- If $P$ is centrally symmetric about $o$, add $o$. Each new direction already occurs between opposite points.
- If $P\setminus\{x\}$ is centrally symmetric about $o$, then the odd symmetric core contains $o$. Add $2o-x$. Reflection preserves the old directions through $x$, and $x$ and its new partner determine the direction of $xo$.
- Conversely, a centrally symmetric odd completion gives one of these two cases according as the missing point was the centre or a point of an opposite pair. Above the stated cutoff every odd completion is centrally symmetric.

At smaller sizes there are exactly **33** completable affine classes that fail this test. They are the deletions from the seven models lacking central symmetry, with $3,5,7,3,5,5,5$ classes respectively. These 33 are included in the 691 classes obtained by deleting a point from a sporadic model. The 691 count excludes completions in the four infinite families. [Criterion](../Odd31/Even/EvenCriterion.lean) · [All exceptions](../Odd31/EvenException.lean) · [Counts](../Odd31/Punctures/PunctureCensus.lean)

Two further tests help interpret these counts.

1. A completion preserves the available coordinate fields. In a $K$-frame the missing point is the intersection of two nonparallel lines through known points in known directions. [Coordinates](../Odd31/Even/EvenCoordinates.lean)
2. On a fixed odd critical set $Q$ with centrex $o$, deletions of $x$ and $y$ are affinely equivalent precisely when $L(x)=L(y)$ and $B(x)=B(y)$, where
   $$
   L(x)=\{t\in\mathbb R:o+t(x-o)\in Q\},\qquad
   B(x)=\sum_{z\in Q}\det(x-o,z-o)^4.
   $$
   In particular $L(o)=\mathbb R$. This is a test within **one** set. [Orbit criterion](../Odd31/RadialMain.lean)

There is also a [complete description on two lines](../Odd31/TwoEnd.lean) of the even equality cases that admit no completion. Up to an affine map these are the following three forms.

- An odd set of at least three points on one line, with no centre of symmetry on that line, and one point off it.
- Two arithmetic progressions on parallel lines, with the same step, unequal lengths at least two and even total length.
- The origin together with two geometric progressions of nonzero coordinates on the respective axes. The lengths are at least two and have odd sum. The common real ratio $q$ satisfies $\lvert q\rvert>1$, so the signs may alternate.

The general even result classifies the **completable** sets. A classification of all noncompletable even equality cases would go beyond it.

## Primitive segments

A segment between two distinct points of $P$ is primitive if its interior contains no point of $P$. Use segments on distinct supporting lines. A pair is non-avoiding if the supporting line of at least one meets the other closed segment. A meeting at an endpoint counts. Let $\nu(P)$ be the maximum number of pairwise non-avoiding primitive segments. Parallel segments cannot coexist, so a complete system has $\nu(P)=m(P)$. [Formal conventions](../Odd31/Segments/SystemBasic.lean)

For **odd critical** sets there are exactly four affine classes without a complete system.

| Entry in the coordinate list | Points | Directions | Maximum $\nu$ |
| ---: | ---: | ---: | ---: |
| 14 | 15 | 14 | 13 |
| 24 | 17 | 16 | 14 |
| 42 | 23 | 22 | 21 |
| 90 | 17 | 16 | 15 |

In particular $\nu(P)\ge n-3$ on odd critical sets. Equality occurs only for the affine class of entry 24, represented by

$$
 (\{-3,3\}\times\{-4,-2,0,2,4\})
 \cup(\{0\}\times\{-2,-1,0,1,2\})
 \cup\{(-1,0),(1,0)\}.
$$

The other 17-point failure, entry 90, is $\{0\}\cup\{-\rho,-1,1,\rho\}^2$ with $\rho=2+\sqrt5$. [Classification](../Odd31/Segments/SystemMain.lean) · [Exact maxima](../Odd31/Segments/SystemBounds.lean) · [Grid](../Odd31/Segments/SystemGrid.lean) · [Coordinate changes](../Odd31/SystemCharts.lean)

For the finite checks, use one vertex per primitive segment and join two when their directions differ and the segments are non-avoiding. The test is exact. For $ab$ and $cd$, at least one of $\chi(a,b,c)\chi(a,b,d)$ and $\chi(c,d,a)\chi(c,d,b)$ must be nonpositive. Thus a system is a clique. A list of segments certifies a lower bound. Upper bounds can split on a vertex or cover the available vertices by independent sets.

The criticality hypothesis matters. The 29-point set

$$
 (\{-3,3\}\times\{-8,-6,\ldots,8\})
 \cup(\{0\}\times\{-4,-3,\ldots,4\})
 \cup\{(-1,0),(1,0)\}
$$

has 30 directions and $\nu=25=n-4$. This rules out an $n-3$ guarantee over all noncollinear planar sets. [Integer certificate](../Odd31/Segments/SystemExample29.lean) · [Exact statement](../Odd31/SystemExample29Final.lean)

## Earlier work and scope

The four families and the centrex have a substantial history. Jamison described the classical families and developed the spoke structure. [Planar configurations which determine few slopes](https://link.springer.com/article/10.1007/BF00147419) · [Structure of slope-critical configurations](https://link.springer.com/article/10.1007/BF00147871)

Fernández-Merchant and Hämäläinen state Jamison's 50-point conjecture and treat centrally symmetric configurations in which all lines with three or more points pass through the centre. Their results also concern allowable sequences and an even case. The odd classification here concerns actual point sets and allows unrestricted collinearities away from the centre. [Thai Journal of Mathematics 21 (2023), §4](https://thaijmath.com/index.php/thaijmath/article/download/1557/1518/1815#page=8)

Parameter conventions matter in comparing the statements. The introduction to §4 of that article prints lower bounds of two for all three tricolumnar parameters. We include the boundary cases. With the axes exchanged and an affine adjustment, $R(r,u,v)$ has Timmreck's parameters $(r-1,u,v)$. Her nonnegative convention allows each middle chain to be empty. When the outer rows have only one point and the middle row has other points, the result is already a bipencil. [Timmreck, §1.5.1.3](https://refubium.fu-berlin.de/bitstream/handle/fub188/10267/Dagmar_Timmreck.diss?isAllowed=y&sequence=1#page=29)

The four examples drawn in [Figure 2 of Fernández-Merchant and Hämäläinen](https://thaijmath.com/index.php/thaijmath/article/download/1557/1518/1815#page=9) correspond, in figure order, to entries **111, 112, 114, 113** of our [coordinate list](CriticalCatalogue.md#entries-111-to-117). Among the 117 classes these are exactly the ones of size at most eleven without central symmetry. Here are coordinate checks for the comparison. Put $g=(1+\sqrt5)/2$.

* **Fano triangle, 111.** The three vectors in $A(2)$ sum to zero. The vertices are their multiples by $-2$. The vectors themselves are the side midpoints, and the origin is the centroid.
* **Golden kite, 112.** Under $(x,y)\mapsto(x/g,2y+x/g+1)$ the hull vertices are $(\pm1,0),(0,-1),(0,2g+1)$. The remaining points are $(0,1)$ and $(\pm(g-1),g)$.
* **Pentagram, 114.** Take the vectors in $C(g)$ in order $1,4,2,5,3$ and call them $v_j$ with cyclic indices. They satisfy $v_{j-1}+v_{j+1}=(g-1)v_j$, the recurrence for a regular pentagon since $g-1=2\cos(2\pi/5)$. Two consecutive vectors are independent, so an invertible linear map relates the two pentagons. The outer vertices are $w_j=-g^2v_j$. Each $v_j$ is a diagonal crossing, since $v_j=g^{-2}w_{j+s}+g^{-1}w_{j+3s}$ for both $s=\pm1$.
* **Spike, 113.** Put $r=\sqrt2$. In coordinates $(-y,-x-y/r)$ the five points on the vertical axis have heights $-2-r,-1,0,r,2(1+r)$. The other four are $(\pm1,1/r)$ and $(\pm r,-1)$.

The [finite check](../scripts/critical/geometry.py) verifies these identities in exact arithmetic. The three remaining classes without central symmetry all have 13 points.

The Jamison–Hill catalogue appeared in *Congressus Numerantium* **40** (1983), 101–125. Later accounts report different counts. Fernández-Merchant and Hämäläinen give 102 sporadic configurations, four without central symmetry. Timmreck describes 97 examples. These figures concern historical lists. The 117 above counts distinct real affine classes for the precise models in this guide. A claim about the first appearance of particular examples would require an entry-by-entry comparison. [Historical account and figures](https://thaijmath.com/index.php/thaijmath/article/download/1557/1518/1815#page=8) · [Timmreck, 2015](https://doi.org/10.17169/refubium-14465) · [Dissertation, §1.5](https://refubium.fu-berlin.de/bitstream/handle/fub188/10267/Dagmar_Timmreck.diss?isAllowed=y&sequence=1#page=27)

Pach, Pinchasi and Sharir proved the lower bound $2\lfloor n/2\rfloor$ for non-avoiding segments on distinct lines when interior points are allowed. [Theorem 1.3](https://cs.nyu.edu/~pach/publications/PPSreprint.pdf#page=4) Timmreck records the primitive version attributed to Ziegler and disproves it. Her dissertation includes constructions for the classical families and reports three failures in the catalogue tested. Her 15-point example has the coordinates of entry 14 after the change of frame above, and she gives the maximum 13. The two larger examples in [her Figure 1.12](https://refubium.fu-berlin.de/bitstream/handle/fub188/10267/Dagmar_Timmreck.diss?isAllowed=y&sequence=1#page=40) have 17 and 23 points. The classification here leaves just one possible class for a 23-point failure, entry 42. Size alone cannot distinguish the two 17-point failures, entries 24 and 90. [Question](https://refubium.fu-berlin.de/bitstream/handle/fub188/10267/Dagmar_Timmreck.diss?isAllowed=y&sequence=1#page=11) · [Constructions and counterexamples, §§1.5–1.6](https://refubium.fu-berlin.de/bitstream/handle/fub188/10267/Dagmar_Timmreck.diss?isAllowed=y&sequence=1#page=27)

This guide is a research draft. The numbered coordinate table and exposition are aids to reading the linked formal statements. Independent mathematical and historical review is welcome.

[@cahos7381](https://github.com/cahos7381) initiated and directed the project. OpenAI Codex developed the arguments, formalized the proofs and wrote this guide. [Project contributions and licences](../README.md#open-research-and-attribution) · [Text under CC BY 4.0](../LICENSE-CC-BY) · [Code under Apache 2.0](../LICENSE-APACHE)
