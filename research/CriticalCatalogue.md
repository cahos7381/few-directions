# Coordinates of the 117 sporadic classes

*Few Directions Project · Research draft*

[Classification and proof guide](Critical.md) · [Verification](../VERIFICATION.md) · [Results](../RESULTS.md)

This table gives one finite real point set in each affine class of odd direction-critical sets outside the four families. Numbering starts at **1** and follows the concatenated [Lean list](../Atlas31/Assembly/SporadicList.lean). For entry $i$, use index $i-1$ in [the formal parameter set](../Odd31/FullIndex.lean). The numbers are local to this catalogue.

**How to read a row**

- $n$ is the number of points. Each set determines exactly $n-1$ unoriented directions.
- $d$ gives the smallest real coordinate field after an invertible affine change. Read $1$ as $\mathbb Q$, $2,3,5$ as $\mathbb Q(\sqrt d)$ and c as the cubic field $\mathbb Q(h)$ defined below.
- $O$ gives the first entry of the same unlabelled order type, allowing a global reversal of orientation. A **bold** number refers to an earlier entry.
- $(a_+,a_-)$ counts order automorphisms preserving and reversing orientation. Each extends uniquely to an affine automorphism of the given model.
- $p$ counts inequivalent one-point deletions. It equals the number of point orbits under the affine automorphism group.
- $\nu$ is the maximum size of a pairwise non-avoiding system of primitive segments on distinct lines. The **four bold maxima** fall short of $n-1$.

The first 110 entries have central symmetry. In each row let $S$ be the set of additional vectors in the last column. The complete point set is

$$
 \{(0,0),\pm(1,0),\pm(0,1)\}\ \cup\ \bigcup_{v\in S}\{v,-v\}.
$$

For these entries use $r=\sqrt d$ throughout one row. A denominator after a pair divides **both** coordinates. For example, entry 1 adds the vectors $(-2,1)/3$ and $(-2,1)$ and their negatives. It has nine points, eight directions and five inequivalent deletions. Entry 66 shares its order type but requires $\sqrt5$ in the coordinate field.

**Contents** · [1 to 65](#entries-1-to-65) · [66 to 91](#entries-66-to-91) · [92 to 98](#entries-92-to-98) · [99 to 110](#entries-99-to-110) · [111 to 117](#entries-111-to-117) · [Checks](#checks)

## Entries 1 to 65

These are the [rational mixed cases](../Atlas31/Models/AtlasRational.lean). Here at least one occupied ray from the centre carries a single point and another carries several. Entry 65 is an affine image of the $7\times7$ grid.

| No. | $n$ | $d$ | $O$ | $(a_+,a_-)$ | $p$ | $\nu$ | Additional vectors |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| 1 | 9 | 1 | 1 | 2,0 | 5 | 8 | (−2,1)/3 (−2,1) |
| 2 | 11 | 1 | 2 | 2,0 | 6 | 10 | (−3,2) (−2,1) (−6,3) |
| 3 | 11 | 1 | 3 | 2,2 | 5 | 10 | (−1,1) (−2,1)/3 (−2,1) |
| 4 | 11 | 1 | 4 | 2,2 | 5 | 10 | (−1,4) (−1,2)/3 (−1,2) |
| 5 | 11 | 1 | 5 | 2,2 | 4 | 10 | (0,2) (−1,1) (−2,2) |
| 6 | 11 | 1 | 6 | 2,2 | 4 | 10 | (0,3) (−2,3)/3 (−2,3) |
| 7 | 11 | 1 | 7 | 2,0 | 6 | 10 | (−4,3) (−2,1) (−6,3) |
| 8 | 11 | 1 | 8 | 2,2 | 4 | 10 | (0,2) (−1,2)/2 (−1,2) |
| 9 | 13 | 1 | 9 | 2,2 | 4 | 12 | (−1,2)/3 (−1,2) (−2,1)/3 (−2,1) |
| 10 | 13 | 1 | 10 | 4,4 | 4 | 12 | (0,2) (−1,2) (−1,1) (−2,2) |
| 11 | 13 | 1 | 11 | 4,4 | 4 | 12 | (0,2) (−1,4) (−1,2)/2 (−1,2) |
| 12 | 13 | 1 | 12 | 4,4 | 4 | 12 | (0,3) (−1,3) (−2,3)/3 (−2,3) |
| 13 | 13 | 1 | 13 | 2,2 | 5 | 12 | (−4,3) (−3,2) (−2,1) (−6,3) |
| 14 | 15 | 1 | 14 | 2,2 | 6 | **13** | (−4,3) (−2,1) (−6,3) (−8,3) (−4,1) |
| 15 | 15 | 1 | 15 | 2,2 | 6 | 14 | (−1,1) (−4,3) (−3,2) (−2,1)/3 (−2,1) |
| 16 | 15 | 1 | 16 | 2,2 | 5 | 14 | (−1,2)/3 (−1,2) (−1,1)/2 (−2,1)/3<br>(−2,1) |
| 17 | 15 | 1 | 17 | 2,2 | 6 | 14 | (0,2) (−1,2)/2 (−1,2) (−1,1) (−2,2) |
| 18 | 15 | 1 | 18 | 2,2 | 6 | 14 | (−3,2) (−2,1) (−6,3) (−5,2) (−4,1) |
| 19 | 15 | 1 | 19 | 2,2 | 6 | 14 | (0,2) (−1,2) (−2,4) (−1,1) (−2,2) |
| 20 | 15 | 1 | 20 | 2,2 | 6 | 14 | (−1,1) (−3,2) (−2,1) (−4,2) (−3,1) |
| 21 | 15 | 1 | 21 | 2,2 | 5 | 14 | (−1,1) (−2,2) (−2,1) (−4,2) (−3,1) |
| 22 | 17 | 1 | 22 | 2,2 | 7 | 16 | (−4,3) (−2,1) (−4,2) (−6,3) (−8,3)<br>(−4,1) |
| 23 | 17 | 1 | 23 | 2,2 | 7 | 16 | (−1,1) (−3,2) (−2,1) (−4,2) (−6,3)<br>(−3,1) |
| 24 | 17 | 1 | 24 | 2,2 | 7 | **14** | (−1,1)/2 (−1,1) (−4,3) (−3,2)<br>(−2,1)/3 (−2,1) |
| 25 | 17 | 1 | 25 | 4,4 | 4 | 16 | (−1,2)/3 (−1,2) (−4,5)/3 (−5,4)/3<br>(−2,1)/3 (−2,1) |
| 26 | 17 | 1 | 26 | 2,2 | 6 | 16 | (−1,2)/3 (−1,2) (−1,1)/2 (−3,3)/2<br>(−2,1)/3 (−2,1) |
| 27 | 17 | 1 | 27 | 2,0 | 9 | 16 | (−4,3) (−3,2) (−8,5) (−7,4) (−2,1)<br>(−6,3) |
| 28 | 17 | 1 | 28 | 2,2 | 7 | 16 | (−3,2) (−2,1) (−6,3) (−10,5) (−5,2)<br>(−4,1) |
| 29 | 17 | 1 | 29 | 2,2 | 6 | 16 | (0,2) (−1,2) (−2,4) (−2,3) (−1,1)<br>(−2,2) |
| 30 | 17 | 1 | 30 | 2,2 | 7 | 16 | (0,2) (−1,2)/2 (−1,2) (−2,4) (−1,1)<br>(−2,2) |
| 31 | 17 | 1 | 31 | 2,2 | 5 | 16 | (−5,4) (−4,3) (−3,2) (−9,6) (−2,1)<br>(−6,3) |
| 32 | 17 | 1 | 32 | 2,2 | 6 | 16 | (−1,1) (−2,2) (−3,2) (−2,1) (−4,2)<br>(−3,1) |
| 33 | 19 | 1 | 33 | 2,2 | 7 | 18 | (−4,3) (−3,2) (−8,5) (−12,7) (−7,4)<br>(−2,1) (−6,3) |
| 34 | 19 | 1 | 34 | 6,6 | 4 | 18 | (0,2) (−1,3) (−1,2) (−2,4) (−2,3)<br>(−1,1) (−2,2) |
| 35 | 19 | 1 | 35 | 2,2 | 7 | 18 | (−1,1) (−4,3) (−3,2) (−5,3) (−2,1)<br>(−4,2) (−3,1) |
| 36 | 21 | 1 | 36 | 2,2 | 7 | 20 | (−6,5) (−5,4) (−4,3) (−12,9) (−3,2)<br>(−9,6) (−2,1) (−6,3) |
| 37 | 21 | 1 | 37 | 2,2 | 7 | 20 | (−4,3) (−3,2) (−8,5) (−7,4) (−2,1)<br>(−6,3) (−5,2) (−4,1) |
| 38 | 21 | 1 | 38 | 2,2 | 8 | 20 | (0,2) (−1,2) (−2,4) (−2,3) (−4,6)<br>(−3,4) (−1,1) (−2,2) |
| 39 | 21 | 1 | 39 | 2,2 | 8 | 20 | (−1,1) (−4,3) (−3,2) (−5,3) (−2,1)<br>(−4,2) (−6,3) (−3,1) |
| 40 | 21 | 1 | 40 | 2,2 | 6 | 20 | (−5,4) (−4,3) (−3,2) (−9,6) (−8,5)<br>(−7,4) (−2,1) (−6,3) |
| 41 | 21 | 1 | 41 | 4,4 | 5 | 20 | (−1,1) (−2,2) (−4,3) (−3,2) (−5,3)<br>(−2,1) (−4,2) (−3,1) |
| 42 | 23 | 1 | 42 | 2,2 | 7 | **21** | (−4,3) (−2,1) (−6,3) (−8,3) (−10,3)<br>(−4,1) (−12,3) (−14,3) (−6,1) |
| 43 | 23 | 1 | 43 | 2,2 | 8 | 22 | (−3,2) (−2,1) (−6,3) (−9,4) (−12,5)<br>(−5,2) (−8,3) (−3,1) (−4,1) |
| 44 | 23 | 1 | 44 | 2,2 | 9 | 22 | (0,2) (−1,4) (−1,3) (−2,6) (−1,2)/2<br>(−1,2) (−2,4) (−1,1) (−2,2) |
| 45 | 23 | 1 | 45 | 2,2 | 8 | 22 | (−4,3) (−3,2) (−8,5) (−7,4) (−2,1)<br>(−6,3) (−10,5) (−5,2) (−4,1) |
| 46 | 23 | 1 | 46 | 2,2 | 9 | 22 | (−1,1) (−2,2) (−4,3) (−3,2) (−5,3)<br>(−2,1) (−4,2) (−6,3) (−3,1) |
| 47 | 23 | 1 | 47 | 2,2 | 8 | 22 | (−1,1) (−2,2) (−4,3) (−3,2) (−6,4)<br>(−5,3) (−2,1) (−4,2) (−3,1) |
| 48 | 23 | 1 | 48 | 2,2 | 8 | 22 | (−1,1) (−4,3) (−3,2) (−8,5) (−5,3)<br>(−7,4) (−2,1) (−4,2) (−3,1) |
| 49 | 25 | 1 | 49 | 4,4 | 6 | 24 | (−1,1) (−2,2) (−3,3) (−4,3) (−3,2)<br>(−5,3) (−2,1) (−4,2) (−6,3) (−3,1) |
| 50 | 25 | 1 | 50 | 4,4 | 6 | 24 | (0,2) (−1,3) (−1,2) (−2,4) (−3,5)<br>(−2,3) (−4,6) (−3,4) (−1,1) (−2,2) |
| 51 | 25 | 1 | 51 | 2,2 | 9 | 24 | (−1,1) (−4,3) (−3,2) (−8,5) (−5,3)<br>(−7,4) (−2,1) (−4,2) (−6,3) (−3,1) |
| 52 | 25 | 1 | 52 | 4,4 | 5 | 24 | (−5,4) (−4,3) (−3,2) (−9,6) (−8,5)<br>(−13,8) (−12,7) (−7,4) (−2,1) (−6,3) |
| 53 | 27 | 1 | 53 | 2,2 | 9 | 26 | (−1,1) (−2,2) (−5,4) (−4,3) (−7,5)<br>(−3,2) (−6,4) (−5,3) (−2,1) (−4,2)<br>(−3,1) |
| 54 | 29 | 1 | 54 | 2,2 | 9 | 28 | (−6,5) (−5,4) (−4,3) (−12,9) (−11,8)<br>(−10,7) (−3,2) (−9,6) (−8,5) (−7,4)<br>(−2,1) (−6,3) |
| 55 | 29 | 1 | 55 | 2,2 | 10 | 28 | (−4,3) (−3,2) (−8,5) (−12,7) (−7,4)<br>(−16,9) (−11,6) (−2,1) (−6,3)<br>(−10,5) (−5,2) (−4,1) |
| 56 | 29 | 1 | 56 | 2,2 | 10 | 28 | (−1,1) (−4,3) (−3,2) (−8,5) (−5,3)<br>(−12,7) (−7,4) (−9,5) (−2,1) (−4,2)<br>(−6,3) (−3,1) |
| 57 | 29 | 1 | 57 | 2,2 | 10 | 28 | (−1,1) (−2,2) (−4,3) (−3,2) (−6,4)<br>(−8,5) (−5,3) (−7,4) (−2,1) (−4,2)<br>(−6,3) (−3,1) |
| 58 | 31 | 1 | 58 | 6,6 | 5 | 30 | (−1,1) (−2,2) (−5,4) (−4,3) (−7,5)<br>(−3,2) (−6,4) (−8,5) (−5,3) (−7,4)<br>(−2,1) (−4,2) (−3,1) |
| 59 | 33 | 1 | 59 | 2,2 | 11 | 32 | (−1,1) (−2,2) (−5,4) (−4,3) (−7,5)<br>(−3,2) (−6,4) (−8,5) (−5,3) (−7,4)<br>(−2,1) (−4,2) (−6,3) (−3,1) |
| 60 | 35 | 1 | 60 | 2,2 | 12 | 34 | (−1,1) (−2,2) (−4,3) (−3,2) (−6,4)<br>(−8,5) (−5,3) (−10,6) (−12,7) (−7,4)<br>(−9,5) (−2,1) (−4,2) (−6,3) (−3,1) |
| 61 | 35 | 1 | 61 | 2,2 | 11 | 34 | (−1,1) (−2,2) (−5,4) (−4,3) (−7,5)<br>(−3,2) (−6,4) (−9,6) (−8,5) (−5,3)<br>(−7,4) (−2,1) (−4,2) (−6,3) (−3,1) |
| 62 | 37 | 1 | 62 | 6,6 | 6 | 36 | (−1,1) (−2,2) (−3,3) (−5,4) (−4,3)<br>(−7,5) (−3,2) (−6,4) (−9,6) (−8,5)<br>(−5,3) (−7,4) (−2,1) (−4,2) (−6,3)<br>(−3,1) |
| 63 | 45 | 1 | 63 | 4,4 | 9 | 44 | (−1,1) (−2,2) (−5,4) (−4,3) (−7,5)<br>(−3,2) (−6,4) (−9,6) (−11,7) (−8,5)<br>(−13,8) (−5,3) (−10,6) (−12,7)<br>(−7,4) (−9,5) (−2,1) (−4,2) (−6,3)<br>(−3,1) |
| 64 | 47 | 1 | 64 | 2,2 | 15 | 46 | (−1,1) (−2,2) (−5,4) (−4,3) (−7,5)<br>(−3,2) (−6,4) (−9,6) (−11,7) (−8,5)<br>(−13,8) (−5,3) (−10,6) (−15,9)<br>(−12,7) (−7,4) (−9,5) (−2,1) (−4,2)<br>(−6,3) (−3,1) |
| 65 | 49 | 1 | 65 | 4,4 | 10 | 48 | (−1,1) (−2,2) (−3,3) (−6,5) (−5,4)<br>(−9,7) (−4,3) (−8,6) (−12,9) (−11,8)<br>(−7,5) (−10,7) (−3,2) (−6,4) (−9,6)<br>(−8,5) (−5,3) (−7,4) (−2,1) (−4,2)<br>(−6,3) (−3,1) |

## Entries 66 to 91

The [remaining mixed cases](../Atlas31/Models/AtlasExtras.lean) include one further rational example, entry 67, and 25 with quadratic coordinate fields. The convention $r=\sqrt d$ applies separately to each row.

| No. | $n$ | $d$ | $O$ | $(a_+,a_-)$ | $p$ | $\nu$ | Additional vectors |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| 66 | 9 | 5 | **1** | 2,0 | 5 | 8 | (1−r,3−r)/2 (−3−r,1+r)/2 |
| 67 | 11 | 1 | 67 | 2,2 | 5 | 10 | (−1,3) (−2,3)/5 (−2,3) |
| 68 | 11 | 2 | 68 | 2,2 | 5 | 10 | (−1,r) (−r,1) (−2−r,1+r) |
| 69 | 11 | 2 | 69 | 2,0 | 6 | 10 | (−2+r,−1+r) (−r,1) (−2−r,1+r) |
| 70 | 11 | 2 | 70 | 2,2 | 4 | 10 | (0,1+r) (−r,1) (−2−r,1+r) |
| 71 | 11 | 2 | **67** | 2,2 | 5 | 10 | (−1,2r) (1−r,2−r) (−1−r,2+r) |
| 72 | 11 | 2 | **8** | 2,2 | 4 | 10 | (0,1+r) (−2+r,1) (−r,1+r) |
| 73 | 11 | 2 | 73 | 2,2 | 5 | 10 | (−1,r) (−2+r,−1+r) (−r,1) |
| 74 | 11 | 5 | **3** | 2,2 | 5 | 10 | (−1,−1+r) (1−r,3−r)/2 (−3−r,1+r)/2 |
| 75 | 11 | 5 | **67** | 2,2 | 5 | 10 | (−1,1+r) (−3+r,−1+r)/2 (−1−r,3+r)/2 |
| 76 | 13 | 2 | 76 | 2,2 | 6 | 12 | (−1,r) (−2+r,−1+r) (−r,1) (−2−r,1+r) |
| 77 | 13 | 2 | 77 | 2,2 | 4 | 12 | (−1,r) (−1−r,2+r) (−r,1) (−2−r,1+r) |
| 78 | 13 | 2 | 78 | 4,4 | 4 | 12 | (0,1+r) (−1,r) (−r,1) (−2−r,1+r) |
| 79 | 13 | 2 | 79 | 2,2 | 6 | 12 | (−1,2r) (1−r,2−r) (−1,r) (−1−r,2+r) |
| 80 | 13 | 2 | 80 | 2,2 | 5 | 12 | (0,1+r) (−1−r,2+r) (−r,1) (−2−r,1+r) |
| 81 | 13 | 2 | 81 | 2,2 | 4 | 12 | (1−r,2−r) (−1,r) (−2+r,−1+r) (−r,1) |
| 82 | 13 | 2 | 82 | 4,4 | 4 | 12 | (0,1+r) (−1,2+r) (−2+r,1) (−r,1+r) |
| 83 | 13 | 3 | 83 | 4,4 | 4 | 12 | (0,2+r) (−1,1+r) (1−r,1) (−1−r,2+r) |
| 84 | 13 | 5 | 84 | 2,2 | 4 | 12 | (−3+r,−1+r)/2 (−1−r,3+r)/2<br>(1−r,3−r)/2 (−3−r,1+r)/2 |
| 85 | 13 | 5 | **82** | 4,4 | 4 | 12 | (0,3+r)/2 (−1,1+r) (1−r,2)/2<br>(−1−r,3+r)/2 |
| 86 | 15 | 2 | 86 | 2,2 | 6 | 14 | (0,1+r) (−1,r) (−1−r,2+r) (−r,1)<br>(−2−r,1+r) |
| 87 | 15 | 2 | 87 | 2,2 | 6 | 14 | (0,1+r) (1−r,r) (−1,2+r) (−2+r,1)<br>(−r,1+r) |
| 88 | 15 | 5 | 88 | 2,2 | 5 | 14 | (0,1+r)/2 (0,3+r)/2 (1−r,2)/2<br>(−2,1+r)/2 (−1−r,3+r)/2 |
| 89 | 15 | 5 | 89 | 2,2 | 7 | 14 | (0,1+r)/2 (0,3+r)/2 (−1,1+r)<br>(1−r,2)/2 (−1−r,3+r)/2 |
| 90 | 17 | 5 | 90 | 4,4 | 4 | **15** | (−3+r,−1+r)/2 (−1−r,3+r)/2 (−2,r)<br>(−r,2) (1−r,3−r)/2 (−3−r,1+r)/2 |
| 91 | 17 | 5 | 91 | 4,4 | 5 | 16 | (0,1+r)/2 (0,3+r)/2 (−1,1+r)<br>(1−r,2)/2 (−2,1+r)/2 (−1−r,3+r)/2 |

## Entries 92 to 98

Every occupied ray from the centre contains [one point](../Atlas31/Models/AtlasSingles.lean).

| No. | $n$ | $d$ | $O$ | $(a_+,a_-)$ | $p$ | $\nu$ | Additional vectors |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| 92 | 9 | 1 | 92 | 2,2 | 4 | 8 | (−3,2) (−3,1) |
| 93 | 9 | 5 | **92** | 2,2 | 4 | 8 | (−3−r,1+r)/2 (−1−r,1) |
| 94 | 11 | 1 | 94 | 2,2 | 4 | 10 | (−3,2) (−2,1) (−3,1) |
| 95 | 13 | 1 | 95 | 6,6 | 3 | 12 | (−1,1) (−3,2) (−2,1) (−3,1) |
| 96 | 13 | 1 | 96 | 4,4 | 3 | 12 | (−3,2) (−2,1) (−5,2) (−4,1) |
| 97 | 15 | 1 | 97 | 2,2 | 5 | 14 | (−3,2) (−2,1) (−5,2) (−3,1) (−4,1) |
| 98 | 17 | 1 | 98 | 4,4 | 4 | 16 | (−1,1) (−4,3) (−3,2) (−5,3) (−2,1)<br>(−3,1) |

## Entries 99 to 110

Every occupied ray from the centre contains [at least two points](../Atlas31/Repeated/SmallAtlas.lean).

| No. | $n$ | $d$ | $O$ | $(a_+,a_-)$ | $p$ | $\nu$ | Additional vectors |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| 99 | 13 | 1 | 99 | 6,6 | 3 | 12 | (2,0) (0,2) (−1,1) (−2,2) |
| 100 | 17 | 1 | 100 | 4,4 | 5 | 16 | (2,0) (0,2) (−1,1) (−2,2) (−2,1)<br>(−4,2) |
| 101 | 13 | 2 | 101 | 2,2 | 5 | 12 | (1+r,0) (0,1+r) (−1,r) (−1−r,2+r) |
| 102 | 17 | 2 | 102 | 8,8 | 3 | 16 | (1+r,0) (0,1+r) (−1,r) (−1−r,2+r)<br>(−r,1) (−2−r,1+r) |
| 103 | 13 | 5 | 103 | 6,6 | 3 | 12 | (1+r,0)/2 (0,1+r)/2 (−1,1)<br>(−1−r,1+r)/2 |
| 104 | 15 | 5 | 104 | 2,2 | 6 | 14 | (1+r,0)/2 (3+r,0)/2 (0,1+r)/2 (−1,1)<br>(−1−r,1+r)/2 |
| 105 | 17 | 5 | 105 | 2,2 | 6 | 16 | (1+r,0)/2 (0,1+r)/2 (0,3+r)/2 (−1,1)<br>(−1−r,1+r)/2 (−3−r,3+r)/2 |
| 106 | 19 | 5 | 106 | 6,6 | 4 | 18 | (1+r,0)/2 (3+r,0)/2 (0,1+r)/2<br>(0,3+r)/2 (−1,1) (−1−r,1+r)/2<br>(−3−r,3+r)/2 |
| 107 | 15 | 5 | 107 | 2,2 | 6 | 14 | (1+r,0)/2 (3+r,0)/2 (0,1+r)/2<br>(−1−r,2)/2 (−3−r,1+r)/2 |
| 108 | 17 | 5 | 108 | 2,2 | 7 | 16 | (1+r,0)/2 (3+r,0)/2 (2+r,0)<br>(0,1+r)/2 (−1−r,2)/2 (−3−r,1+r)/2 |
| 109 | 17 | 5 | 109 | 2,2 | 6 | 16 | (1+r,0)/2 (0,1+r)/2 (0,3+r)/2<br>(1−r,2)/2 (−2,1+r)/2 (−1−r,3+r)/2 |
| 110 | 31 | 5 | 110 | 10,10 | 4 | 30 | (1+r,0)/2 (3+r,0)/2 (0,1+r)/2<br>(0,3+r)/2 (−2,1+r)/2 (−1−r,3+r)/2<br>(−3−r,4+2r)/2 (−1−r,1+r)/2<br>(−3−r,3+r)/2 (−2−r,2+r) (−1−r,2)/2<br>(−3−r,1+r)/2 (−4−2r,3+r)/2 |

## Entries 111 to 117

The last seven models have **no centre of symmetry**. In this table the final column gives the entire set, with no implicit vectors. Use the following three numbers.

$$
 g=\frac{1+\sqrt5}{2},\qquad
 h^3=h^2+1,\quad \frac75<h<\frac32,\qquad
 k=\frac{1+\sqrt3}{2}.
$$

Write $U(t,S)=\{(0,0)\}\cup S\cup(-tS)$ and put

$$
\begin{aligned}
 A(t)&=\{(1,0),(0,-1),(-1,t-1)\},\\
 B(t)&=\{(1,0),(0,-1),(-t,1),(t+2,0)\},\\
 C(g)&=\{(1,0),(0,-1),(-1,g),(g,-g),(-g,1)\}.
\end{aligned}
$$

The final three sets use the same three lines. With $W=\{(1,0),(0,-1),(-1,1)\}$ put

$$
 V(q,t)=\{(0,0)\}\cup\{av:v\in W,\ a\in\{1,q,-t,-tq\}\}.
$$

The coordinates are given by the [seven models](../Atlas31/Asymmetric/LowModels.lean), the [three-line formula](../Atlas31/Asymmetric/TripodBasic.lean) and the [isolating intervals](../Atlas31/Asymmetric/TripodThree.lean).

| No. | $n$ | $d$ | $O$ | $(a_+,a_-)$ | $p$ | $\nu$ | Complete model |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| 111 | 7 | 1 | 111 | 3,3 | 3 | 6 | $U(2,A(2))$ |
| 112 | 7 | 5 | 112 | 1,1 | 5 | 6 | $U(g,A(g))$ |
| 113 | 9 | 2 | 113 | 1,1 | 7 | 8 | $U(\sqrt{2},B(\sqrt{2}))$ |
| 114 | 11 | 5 | 114 | 5,5 | 3 | 10 | $U(g+1,C(g))$ |
| 115 | 13 | 5 | 115 | 3,3 | 5 | 12 | $V(g,g)$ |
| 116 | 13 | c | **115** | 3,3 | 5 | 12 | $V(h^2,h)$ |
| 117 | 13 | 3 | 117 | 3,3 | 5 | 12 | $V(2k,k)$ |

## Checks

There are six pairs and one triple of distinct entries with the same ordinary order type.

| Size | Equal-type groups |
| ---: | --- |
| 9 | (1, 66), (92, 93) |
| 11 | (3, 74), (8, 72), (67, 71, 75) |
| 13 | (82, 85), (115, 116) |

Hence the 117 classes give $117-6-2=109$ order types. Recording parallelism separates all 117. The column of deletion counts sums to 691, including 33 from the seven entries without central symmetry. The cubic field occurs only in entry 116. Its order type also occurs in entry 115 over $\mathbb Q(\sqrt5)$.

| Data | Formal source |
| --- | --- |
| Coordinates and catalogue order | [Vector interpretation](../Atlas31/Models/AtlasVector.lean) · [List of 110](../Atlas31/Models/AtlasSpecs.lean) · [Final seven](../Atlas31/Asymmetric/LowModels.lean) |
| Sizes and field requirements | [Sizes](../Odd31/Order/OrderExtras.lean) · [Field labels](../Odd31/FullIndex.lean) |
| Ordinary order types | [First 110 scores](../Odd31/Order/OrderTags.lean) · [Last seven](../Odd31/Order/OrderTail.lean) · [Completeness of the test](../Odd31/Order/OrderCritical.lean) |
| Automorphism counts | [First 110](../Odd31/Automorphisms/OrderAutoSymmetric.lean) · [Last seven](../Odd31/Automorphisms/OrderAutoTripod.lean) · [Affine extension](../Odd31/Automorphisms/OrderAutoIso.lean) |
| Deletions | [Orbit table](../Odd31/Index/MarkTable.lean) · [All sizes](../Odd31/Punctures/PunctureCensus.lean) |
| Segment maxima | [Four failures](../Odd31/Segments/SystemMain.lean) · [Exact maxima](../Odd31/Segments/SystemBounds.lean) |

[Back to the proof guide](Critical.md) · [Contributions and licences](../README.md#open-research-and-attribution)
