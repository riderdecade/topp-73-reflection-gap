# Forbidding reflections costs positive area

[中文说明](README.zh-CN.md) · [Paper](paper/paper.pdf) · [Lean comparison theorem](ReflectionGap/Comparison.lean#L56) · [Proof guide](docs/proof-overview.md)

**Can two congruent polygonal tiles with connected interiors fill a triangle almost perfectly if they can slide and turn but cannot be flipped?** For the tall isosceles triangles below, the answer is **no** when the interiors must be disjoint. Allow a flip and one straight cut gives an exact cover.

This answers the qualitative question in [TOPP #73, related item 3](https://topp.openproblem.net/p73), posed by R. Nandakumar in [§2(10), p. 4](https://arxiv.org/pdf/1002.0122v3#page=4). The contribution is a **uniform positive lower bound on uncovered area for the same triangle** when reflections are forbidden.

![Height-two example. Two reflected halves cover the triangle. A sample pair of translated pieces leaves the hatched area empty.](docs/two-placements.svg)

*At height 2, the left cut is exact. The right picture shows one translation, with no claim of optimality. Even a sequence of admissible direct packings with different tile shapes cannot approach full area.*

## The result

Fix a height $`h>\sqrt{3}`$ and take the triangle with vertices $`(-1,0)`$, $`(1,0)`$ and $`(0,h)`$.

```math
P_h = \{(x,y) \in \mathbb{R}^2 : 0 \le y,\ h\lvert x\rvert + y \le h\}.
```

- **Allow reflection.** The two closed halves cut by the vertical axis cover the triangle exactly. They are convex, meet only along a segment of area zero and are exchanged by reflection. This construction works for every positive height.
- **Allow only translations and rotations.** There exists $`\varepsilon_h>0`$ such that every nonempty connected open set $`U`$ and every direct Euclidean isometry $`g`$ with $`U,gU\subseteq P_h`$ and $`U\cap gU=\varnothing`$ satisfy

```math
\mathrm{area}(U\cup gU)+\varepsilon_h \le \mathrm{area}(P_h).
```

The gap depends only on the height. For tiles with **connected interior and boundary of area zero**, only the interiors must be disjoint. This includes polygonal tiles with connected interior. The open-set theorem needs no boundary regularity.

## What was already solved?

Alexey Kravatskiy published two related solutions in the [SLOP project](https://mathnotslop.github.io/) on 16 December 2026 (UTC). Both manuscripts credit assistance from OpenAI Dot. The section numbers below refer to [Nandakumar's paper](https://arxiv.org/pdf/1002.0122v3).

| Question | Result and credit |
| --- | --- |
| §2(5) · Planar approximation | [Kravatskiy's planar proof](https://github.com/alexlegeartis/MathNotSlop/blob/a1f1e76b22d87c1af0296d921d9e1a5e8791b2d5/results/geometry/nandakumar-near-perfect-connected-partitions/solution.md#L18-L53) gives a positive gap for two disjoint congruent connected open sets in **every scalene triangle**, even allowing reflections. Allowing disconnected tiles gives arbitrarily good packings of any bounded polygon for every prescribed tile count. |
| §2(6) · Higher dimensions | [Kravatskiy's higher-dimensional proof](https://github.com/alexlegeartis/MathNotSlop/blob/7da43fbf7cedee208d5f90eacf41fd4690c6dd64/results/geometry/nandakumar-near-perfect-connected-d3/solution.md#L16-L47) settles the approximation alternative. In every bounded, nonempty, connected open region of dimension at least three, any prescribed number of translates of one tile with connected interior can approach full volume. |
| §2(10) · Restricting the motions | **This repository** treats isosceles triangles where a reflection gives an exact cover. It proves a positive gap for every direct two-piece packing under the hypotheses above. |

The mirror cut is classical. The equal base angles prevent the scalene argument from settling this case. We exclude the remaining rotations by examining which directions near a base vertex can fit inside the target angle. [Earlier exact-dissection results, shared methods and references](docs/problem.md) explain the distinction.

The result is specific to two pieces and this family of triangles. It gives neither an optimal gap value nor a classification of all polygons or heights.

## Lean 4 formalization

All four declarations are in the namespace `Topp73Reflections`.

| Statement | Declaration |
| --- | --- |
| Positive gap for open pieces | [`topp73_reflections_positive_gap`](ReflectionGap/Topp73PhFinal.lean#L96) |
| Tiles that may share boundary points | [`topp73_reflections_positive_gap_tile`](ReflectionGap/Topp73PhFinal.lean#L109) |
| Exact mirror cover | [`topp73_reflection_exact_cover`](ReflectionGap/Topp73PhFinal.lean#L163) |
| Both outcomes with the same tile conditions | [`topp73_reflection_separation`](ReflectionGap/Comparison.lean#L56) |

With Git, [Elan](https://github.com/leanprover/elan) and Python 3 installed, run the following from the repository root.

```sh
python scripts/verify.py --cache
```

Use `python3` where needed. The script downloads Mathlib build artifacts, runs `lake build`, checks the four statements and their axioms, then replays their dependencies in an empty Lean kernel environment. For a warm cache, omit `--cache`. See [verification](docs/verification.md) and [dependency provenance](docs/provenance.md).

## Citation and licensing

Use [CITATION.cff](CITATION.cff) for the software. Please credit the problem and the related proofs separately. [Contributions](CONTRIBUTING.md) are welcome.

[Apache-2.0](LICENSE) covers the code and repository documentation. The [paper and its LaTeX source](paper/PAPER_LICENSE.md) are licensed under CC BY 4.0. Third-party files retain their notices.
