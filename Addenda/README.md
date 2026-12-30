# Additional results and methods

[All modules](MODULES.md) · [Root imports](../Addenda.lean) · [Verification](../VERIFICATION.md) · [Project overview](../README.md)

The root `import Addenda` collects further results of the directions project. Each source below can also be imported directly. The statements range from exact minima to estimates used in intermediate models. They share lemmas with [Papers I and II](../Directions/README.md) and the [background to Paper III](../Lift30/Background).

## Recovering a configuration

* **One interior point.** In general position with exactly one point in the interior of the convex hull, the minimum number of unoriented directions is $6\lfloor n/4\rfloor+3$ for every $n\ge2500$. See [`Directions.direction_minimum` and `direction_range`](Results/HullMinimum.lean) for the coordinate statement, the low spectrum and the range of the class counts. This question led to [the sharp rigidity problem](../paper/README.md) for all sets in general position.
* **Prescribed directions.** The [companion manuscript](../paper/ambiguity/README.md) starts from the entire direction set. [`jamison_direction_count`](Results/JamisonDirectionCount.lean) counts affine classes under the exact rotational symmetry, direction and size hypotheses. Its inputs include the [critical product problem](Counting) on a circle. The [integer checks](../paper/ambiguity/CHECKS.md) illustrate the formulas.
* **Polygon chords and stability.** See [equal-length chords in odd polygons](Results/JamisonFiveChords.lean), [midpoint stability](Results/TenthStability.lean) and [the configuration results](Configurations).

## Additive growth of ordinary slopes

For this statement all first coordinates are distinct, so every direction has a real slope. Let $S$ be the set of such slopes of $n$ points in general position. Fix $c<2$ and positive integers $A,B$. For sufficiently large $n$ with $|S|\le cn$, every finite $T\subset\mathbb R$ satisfying $n\le A|T|$ has $|S+T|>Bn$. In particular, both $|S+S|/|S|$ and $|S-S|/|S|$ grow without bound under that fixed ratio constraint.

At the endpoint a parabolic example has $|S|=2n-3$, $|T|=n$, $|S+T|=3n-4$ and $|S+S|=|S-S|=4n-7$. The [Cartesian statement](Asymptotics/SlopeStatement.lean) contains `SlopeAudit.mixed`, `doubling`, `ellipse` and `boundary_exact`. The [main argument](Asymptotics/SlopeSum29Macro.lean) uses constraints on [finite steps](Asymptotics/Steps28Macro.lean) and [relative gaps](Asymptotics/Focus29Macro.lean).

## Auxiliary methods and their limits

* [Gradient entropy and the Cauchy transform](../paper/entropy/README.md) explains how the equilibrium argument used in Paper I leads to [the result on polar targets](Limits/JamisonBandGapTracePolar.lean). The guide specifies which applications require external results.
* The [single-tail rotation estimate](../scripts/rotation/README.md) bounds the strength of one family of tests used before Paper III. Its upper bound concerns the method alone.
* [Antisymmetric interpolation](Asymptotics/Anti28Criterion.lean) supplies a criterion with its own numerical hypotheses. See also [the support argument](Asymptotics/Anti28Support.lean).
* [`jamison_escape_blocks`](Asymptotics/BlockRows.lean) constructs a continuous model of angular mass $83/50<5/3$ satisfying the stated cascade and block inequalities. This bounds what can follow from those inequalities alone. It gives no planar point-set counterexample. Recompute the two rational Bernstein certificates with `python pilot/escape28.py` and `python pilot/telescope.py` from the repository root. The second program also compares its generated certificate with [TelescopeNet](Asymptotics/TelescopeNet.lean).

See the [full index](MODULES.md) for the other results in the angle, incidence, counting and limit arguments.
