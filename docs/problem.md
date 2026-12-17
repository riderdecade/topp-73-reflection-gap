# Problem, scope and attribution

[English](../README.md) · [中文](../README.zh-CN.md) · [Proof guide](proof-overview.md)

## Which question?

R. Nandakumar posed [TOPP #73, *Congruent Partitions of Polygons*](https://topp.openproblem.net/p73) in May 2009. The main optimization problem asks how little area can remain uncovered by a prescribed number of congruent polygonal pieces. The third item under *Partial and Related Results* asks what changes when the only allowed motions are translations and rotations.

The corresponding question is §2(10) on [page 4 of *‘Congruent Partitions’ of Polygons – a Short Introduction*, arXiv:1002.0122v3](https://arxiv.org/pdf/1002.0122v3#page=4). Items §2(5) and §2(6) are numbered within that manuscript. They concern different questions about approximation.

## What is established here?

For a fixed height $`h>\sqrt{3}`$ and base length two, the same isosceles triangle has two different outcomes.

1. An exact two-piece partition exists when a tile may be flipped.
2. Under direct congruence the infimum of the uncovered areas is strictly positive over all two-piece packings with connected interiors and null boundaries. The open-set theorem also handles arbitrary connected open pieces, with no smoothness or boundary assumptions.

This excludes a sequence of increasingly intricate packings converging to full area. Ruling out an exact partition alone would leave that possibility open. A concrete integer-coordinate example has height 2. The proof does not yield the best constant, settle the other heights, determine the optimum for general polygons, or address every number of pieces.

## Model in Lean

- [`PH`](../ReflectionGap/Topp73PhGeometry.lean) is the closed triangular region in the real coordinate plane. The hypotheses `0 < h` and `3 < h ^ 2` together express the strict height condition.
- [`IsDirectIsometry`](../ReflectionGap/Topp73PhFinal.lean) preserves squared Euclidean distances and signed doubled areas for all triples. The lemmas `isDirect_eq_piMap` and `piMap_isDirect` identify precisely the rotations followed by translations, including pure translations. Using explicit Euclidean formulas avoids relying on the product type's default norm for the notion of congruence.
- `IsConnected U` includes nonemptiness. The tile theorem concerns the **interior** of a set and requires its frontier to have zero planar Lebesgue measure. The statement does not require the set itself to be closed. A finite polygonal boundary is a finite union of null segments. The formal statement takes the null-frontier hypothesis directly.
- [`AdmissiblePair`](../ReflectionGap/Comparison.lean) requires containment of both pieces, connected interiors, null frontiers and disjoint interiors. The reflection and direct-motion cases satisfy the same definition. The mirror identity, distance preservation and sign reversal are proved in [`topp73_reflection_exact_cover`](../ReflectionGap/Topp73PhFinal.lean#L163).
- The positive constant is chosen **before** the motion and the tile. It may depend on the height. The theorem would fail without an appropriate connectivity condition, since the disconnected construction below uses translations alone.

## Related solutions

Alexey Kravatskiy made the following manuscripts public through [SLOP](https://mathnotslop.github.io/) on 16 December 2026 (UTC). Both acknowledge assistance from OpenAI Dot. The year 2010 in their titles refers to the problems.

1. [*Near-perfect congruent partitions: connected and disconnected pieces (2010)*](https://github.com/alexlegeartis/MathNotSlop/blob/a1f1e76b22d87c1af0296d921d9e1a5e8791b2d5/results/geometry/nandakumar-near-perfect-connected-partitions/solution.md#L18-L53), §2(5). Every scalene triangle has a positive gap for two connected open pieces even under the full isometry group. In contrast, disconnected tiles suffice to approach full area in every bounded polygon for any prescribed number of tiles. The isosceles mirror cut also appears explicitly in this manuscript.
2. [*Near-perfect congruent packings by connected pieces in dimension three and higher (2010)*](https://github.com/alexlegeartis/MathNotSlop/blob/7da43fbf7cedee208d5f90eacf41fd4690c6dd64/results/geometry/nandakumar-near-perfect-connected-d3/solution.md#L16-L47), §2(6). For any bounded nonempty connected open region in dimension at least three and any prescribed positive number of pieces, translates of a compact tile with connected interior can fill all but an arbitrarily small volume. This answers the approximation alternative. Exact filling is a separate question.

The planar proof and the present argument both use compactness of motions, a necessary covering condition for the limiting motion, small-displacement area estimates and farthest vertices. In a scalene triangle the angles are distinct. Here the base angles agree, so one must also handle a possible rotation between the two base vertices. The [local wedge arguments](../ReflectionGap/Topp73PhWedges.lean) and [rotation classification](../ReflectionGap/Topp73PhClassify.lean) address this obstruction. Neither of Kravatskiy's two results is claimed here. The contribution is identified by its mathematical statement, without a global priority claim.

## Earlier work

- Kimmo Eriksson, [*Splitting a Polygon into Two Congruent Pieces*](https://doi.org/10.1080/00029890.1996.12004758), *American Mathematical Monthly* 103 (1996), 393–400. Exact two-piece dissection by direct congruence.
- Dania El-Khechen, Thomas Fevens, John Iacono and Günter Rote, [*Partitioning a Polygon into Two Mirror Congruent Pieces*](https://cccg.ca/proceedings/2008/paper32.pdf), CCCG 2008, 131–134. Exact mirror congruence.
- R. Nandakumar, [*Cutting Mutually Congruent Pieces from Convex Regions*](https://arxiv.org/pdf/1012.3106v3#page=1), §2, Lemma 1 and the subsequent corollary. These consider loss of area when the pieces must be convex.
- Frédéric Le Roux, [*Bounded recurrent sets for planar homeomorphisms*](https://doi.org/10.1017/S0143385799141646), *Ergodic Theory and Dynamical Systems* 19 (1999), 1085–1091, Corollary 3. The connected-set translation argument is related to the free-disk lemma. Its required special case is proved in Lean here.
