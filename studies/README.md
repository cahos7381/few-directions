# Independent Lean projects

These three studies use the same pinned Lean 4.37.1 toolchain as the [main library](../README.md). Each directory contains its own Lake project, audit program, source inventory, verification logs, citation, licences and checksums.

| Project | Main import in that project | Statement |
| --- | --- | --- |
| [Paper IV](eleven-roots/README.md) | [Fourteen](eleven-roots/Fourteen.lean) | Eleven torsion inputs force and determine the full fourteen-point domain. |
| [Paper V](cotangent-sums/README.md) | [CotTrio](cotangent-sums/CotTrio.lean) | All triple and quadruple cotangent sums at rational angles. |
| [Technical note](residue-directions/README.md) | [Directions](residue-directions/Directions.lean) | A direction bound for residue classes with missing pairs. |

Run each verification in the corresponding directory. For example, from the repository root, use

```sh
cd studies/eleven-roots
lake exe cache get
python verify.py --jobs 3 --fresh
```

The residue note has its own `Directions` module. Use its local build environment to distinguish it from the [main project's module](../Directions.lean). The [root verification](../VERIFICATION.md) describes the checks across all four projects.
