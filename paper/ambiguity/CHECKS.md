# Reproducing the critical square root counts

These checks reproduce [Section 8 of the companion note](ambiguity.pdf#page=11). On 30 December 2026 all three commands exited with status 0 under CPython 3.12.16, using only the standard library with assertions enabled. Run them from the repository root.

| Command | Recorded result |
| --- | --- |
| `python pilot/direction_count.py --test` | 259,620 small configurations in 145 cases, plus 6 large lifts |
| `python pilot/critical_spectrum.py --test 300` | 8,714 positive witnesses and 3,874 samples of the affine count formula |
| `python pilot/critical_count.py --check 22` | 4,194,150 supports, 12,149 with at least one root, 106,492 roots in total |

## What each check covers

[The direction count test](../../pilot/direction_count.py) compares ordinary and compressed inputs. For ranks 1 through 6 it computes directions from chords and radii and identifies circular subsets up to dihedral symmetry. These small tests cover the constructed families only. The six large examples use compressed labels and satisfy the size bound in Theorem 7.1.

[The spectrum test](../../pilot/critical_spectrum.py) builds one rational witness for every positive pair of root count and reflection type returned by the rules at each rank from 3 through 300. It checks the root count by the forward recursion and tests reflection symmetry directly. The deepest trace has three cuts. The affine formula samples use $h$ in $\{7,8,9,14,15\}$ and $n=kh-j$ for $0\le j\le\lfloor(h-7)/2\rfloor$.

[The exhaustive check](../../pilot/critical_count.py) compares the recursion with direct enumeration for every aperiodic support of odd size modulo each integer from 1 through 22. The same support in different moduli contributes once per modulus. The enumeration allows roots both on the input grid and on its translate by half a step. The deepest trace has one cut.

| First test selected by the recursion | Supports |
| --- | ---: |
| `one-hole` | 505 |
| `long arc` | 8,469 |
| `no cut` | 4,181,923 |
| `arc` | 2,852 |
| `full` | 401 |

## Figure 1

A separate evaluation of the [three illustrated supports](ambiguity.pdf#page=2) used $k=9$, $n=9h$ and `h = threshold(17) + 1`. In each row the evaluator returned `all planar sets`.

| Modulus | Omitted residues | Reflection symmetry | Roots | Affine classes |
| ---: | --- | --- | ---: | ---: |
| 24 | 0, 3, 7, 11, 15, 19, 23 | No | 6 | 3 |
| 20 | 0, 10, 15 | Yes | 8 | 2 |
| 18 | 0 | Yes | 504 | 133 |

The six positive witnesses at this rank give affine counts 1, 2, 3 and 133. The support consisting of zero and all odd residues modulo 32 gives zero. To repeat both calculations, run the following Python code from the repository root.

```python
import sys
sys.path.insert(0, "pilot")
from direction_count import evaluate, threshold
from critical_spectrum import rows, witness

h = threshold(17) + 1

def score(N, T):
    result = evaluate(9*h, N, T, h)
    assert result["scope"] == "all planar sets"
    return result["mirror"], result["roots"], result["total"]

for N, missing in [(24, {0, 3, 7, 11, 15, 19, 23}), (20, {0, 10, 15}), (18, {0})]:
    print(N, score(N, set(range(N)) - missing))

assert {score(*witness(9, key))[2] for key in rows(9)} == {1, 2, 3, 133}
assert score(32, {0} | set(range(1, 32, 2)))[2] == 0
```

These finite tests check the implementations. The unrestricted circle result and the large-sample planar result are stated in the [manuscript](ambiguity.pdf) and in the [Lean declarations](README.md#lean-guide).

## Script fingerprints

SHA-256 of the tested files with LF line endings.

```text
ff41cc8bd52b11f15bfd69ba76fa1fa34b0ec250d189b79187dc3c77b7e8a446  pilot/direction_count.py
90b09c30863784db6d30744cc74414b39d11f8f2946693bd674efab2192d5d61  pilot/critical_spectrum.py
e239271b6df4f57da381cda5e9e85322ae410918d0bbbdc38d5179cf989bffa8  pilot/critical_count.py
```
