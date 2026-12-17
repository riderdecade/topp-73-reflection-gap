# Source provenance

## Proof sources

The release is self-contained apart from the toolchain and the packages pinned by Lake. The original research workspace used the following relative paths.

| Original source | Content included here |
| --- | --- |
| `OpenProofs/topp-073-reflections-near-perfect/` | 11 modules for the isosceles family, area estimates and final results |
| `OpenProofs/topp-073-near-perfect-congruent-tiles/` | 13 shared modules for topology, measure, rotation, displacement and compactness |
| `OpenProofs/vendor/` | The 28 Lean modules described below, with their license files |

Local imports now use the [`ReflectionGap` module prefix](../ReflectionGap). Existing declaration namespaces are preserved. The [comparison corollary](../ReflectionGap/Comparison.lean) brings the two kinds of motion under one admissibility condition. The imported shared estimates do not turn this package into a release of the other two problems. See [problem and credit](problem.md).

## Third-party Lean sources

Only modules imported transitively by the proof are included. The following upstream revisions identify the base sources. The original notices and Apache-2.0 licenses accompany the subsets.

| Upstream version | Modules | Local license |
| --- | ---: | --- |
| [kim-em/isoperimetric · 919aa52](https://github.com/kim-em/isoperimetric/tree/919aa52aca02625e4525d67d688940261ab5d459) | 9 | [Isoperimetric](../third_party/Isoperimetric/LICENSE) |
| [deancureton/MovingSofa · 4d55691](https://github.com/deancureton/MovingSofa/tree/4d5569131940815f47a9ccf3e90a4c5043c56127) | 15 | [MovingSofa](../third_party/MovingSofa/LICENSE) |
| [rkirov/jordan_pick · b3c9b7c](https://github.com/rkirov/jordan_pick/tree/b3c9b7cf7358bf81a077d78ad67e6e8247869ddd) | 4 | [JordanPick](../third_party/JordanPick/LICENSE) |

- [`Parametrization.lean`](../third_party/Isoperimetric/Parametrization.lean) unfolds `length` and `ENNReal.toReal` in a simplification step for Mathlib 4.36.0.
- [`JordanCurve.lean`](../third_party/JordanPick/JordanCurve.lean) raises the heartbeat budget for the port.
- [`Topp73JordanOrientation.lean`](../ReflectionGap/Topp73JordanOrientation.lean) adapts Kim Morrison's [`Isoperimetric.Topology.Orientation`](https://github.com/kim-em/isoperimetric/blob/919aa52aca02625e4525d67d688940261ab5d459/Isoperimetric/Topology/Orientation.lean) to a continuous interval path. Its original authorship and adaptation notice appear in the file header.

The project uses [Mathlib at fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). The [manifest](../lake-manifest.json) records immutable Git revisions for its dependencies. Downloaded packages, caches and generated Lean objects stay outside version control.
