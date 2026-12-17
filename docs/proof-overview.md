# From almost full packings to a forbidden motion

[Paper](../paper/paper.pdf) · [Model and references](problem.md) · [Final statements](../ReflectionGap/Topp73PhFinal.lean)

Fix the triangle $`P=P_h`$ with $`h>\sqrt{3}`$. The base has length 2, and the two equal sides have length $`s=\sqrt{1+h^2}>2`$. Suppose that disjoint connected open tiles and their direct copies could leave arbitrarily little area uncovered.

## 1. Take a limit of the motions

Each rotation matrix belongs to a compact set. The translation part is bounded because each motion takes at least one point of the fixed triangle to another point of it. Pass to a subsequence along which the motions and their inverses converge uniformly on the triangle. The shapes of the tiles can change freely.

Every covered point has a partner in the triangle under the forward or inverse motion. The limiting motion must therefore satisfy

```math
P \subseteq gP \cup g^{-1}P.
```

If both images of a point of $`P`$ were outside, a fixed neighborhood of that point would be missed eventually. Even at a vertex the neighborhood meets the triangle in a set of positive area.

Lean proves this reduction for bounded closed convex containers with nonempty interior in [`uniform_gap_of_classification`](../ReflectionGap/Topp73GapCompactness.lean).

## 2. Rule out convergence to the identity

For a connected open tile disjoint from its direct copy, let $`D`$ bound its diameter and $`\delta`$ bound the displacement of each of its points. The area satisfies

```math
\mathrm{area}(U) \le \frac{\pi}{2}D\delta.
```

Thus if the motions tend to the identity, both areas go to zero. This is the step where connectivity matters.

- [Translations](../ReflectionGap/Topp73FreeTranslation.lean) use the fact that disjointness from a translate forces disjointness from its nonzero integer iterates. The proof uses [projection to a cylinder](../ReflectionGap/Topp73CylinderProjection.lean) and [Jordan curve winding](../ReflectionGap/Topp73JordanOrientation.lean).
- [Rotations](../ReflectionGap/Topp73RotationBranch.lean) are lifted to logarithmic polar coordinates. The angle becomes a translation coordinate. [Integration over slices](../ReflectionGap/Topp73PolarMeasure.lean) and the [displacement estimate](../ReflectionGap/Topp73DisplacementBound.lean) give the rotation bound.
- [`proper_iso_area_le`](../ReflectionGap/Topp73ProperIso.lean) combines the two cases.

## 3. Classify the other limiting motions

A [nonzero translation](../ReflectionGap/Topp73ReflectionsGeneralTriangle.lean) fails the necessary covering condition. A supporting line parallel to its direction can be chosen to meet the triangle at a single vertex. Neither translated image of that vertex can stay in the triangle.

For a rotation, a point farthest from the center must be a vertex. Coverage pairs each farthest vertex with another such vertex. After possibly reversing the motion, [`exists_base_arrow`](../ReflectionGap/Topp73PhArrows.lean) finds a farthest **base** vertex sent to a different vertex.

If the inverse image of this base vertex also lies in the triangle, the rotation either swaps two vertices or links three. The swap would force a half-turn incompatible with coverage. A three-vertex path through a base vertex would require the two incident sides to have equal lengths.

If the inverse image lies outside, continuity forces every sufficiently close point in the triangle to stay inside under the forward motion. The whole local angle must fit. A base angle is too wide for the apex. At the opposite base vertex the two angles agree, but the direct rotation matching them puts both images of the apex outside. The strict inequality $`s>2`$ enters these [wedge tests](../ReflectionGap/Topp73PhWedges.lean) through [elementary algebra](../ReflectionGap/Topp73PhAlgebra.lean).

[`classify_rotation`](../ReflectionGap/Topp73PhClassify.lean) and [`classify_all`](../ReflectionGap/Topp73PhGap.lean) leave only the identity, already excluded as a limit of almost full packings. This contradiction gives a positive area gap.

## 4. Put the two outcomes in one model

For a tile with connected interior and null frontier, replacing it and its copy by their interiors preserves covered area. Reflection in the vertical axis exchanges the two closed halves. Convexity and explicit interior points give connected interiors, convex frontiers are null, and the shared segment has empty interior. [`topp73_reflection_separation`](../ReflectionGap/Comparison.lean#L56) combines both conclusions with identical admissibility conditions.
