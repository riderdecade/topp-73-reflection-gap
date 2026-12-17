# Verification

The project pins [Lean 4.36.0](../lean-toolchain), [Mathlib](../lakefile.toml) and its transitive packages in [lake-manifest.json](../lake-manifest.json). The [local source subsets](provenance.md) build as part of the project. No sibling repository, absolute import path or prebuilt project proof is required.

## Reproduce the checks

Use Git, [Elan](https://github.com/leanprover/elan) and Python 3. From the directory containing `lakefile.toml`, run

```sh
python scripts/verify.py --cache
```

The wrapper `scripts/verify.sh --cache` runs the same script with the first compatible interpreter it finds among `python` and `python3`. [GitHub Actions](../.github/workflows/verify.yml) runs the wrapper after fetching Mathlib's cache on pushes and pull requests. On Windows a short checkout path helps with deep dependency paths. The first run needs network access to obtain the pinned packages and, with `--cache`, Mathlib's prebuilt artifacts. Omit `--cache` for an existing cache or to let Lake build missing dependencies from source.

The underlying Lean commands also work without Python.

```sh
lake exe cache get
lake build
lake env lean scripts/CheckTheorems.lean
lake env lean scripts/KernelReplay.lean
```

To rebuild the project's own modules while retaining installed dependencies, run `lake clean ReflectionGap` followed by the verification script.

## What each check establishes

1. [`verify.py`](../scripts/verify.py) checks source text for placeholders and selected unsafe shortcuts. This is a preliminary check.
2. `lake build` builds the [entry point](../ReflectionGap.lean), the [comparison](../ReflectionGap/Comparison.lean) and all imported proofs. Warnings about legacy module imports, deprecated tactic names and lint suggestions may appear.
3. [`CheckTheorems.lean`](../scripts/CheckTheorems.lean) checks the model and restates the four results as Lean examples. It prints each axiom list and rejects dependencies beyond `propext`, `Classical.choice` and `Quot.sound`.
4. [`KernelReplay.lean`](../scripts/KernelReplay.lean) collects the constants reachable from all four results, rejects unsafe or partial declarations and nonstandard axioms, then replays them with the Lean kernel in an empty environment at trust level zero. It checks that all four results are present afterwards.

The Windows verification run with the pinned versions reported the following. The closure size is diagnostic and may change after proof edits.

```text
ALL_THEOREMS_USE_ONLY_STANDARD_AXIOMS
CLOSURE_CONSTANTS 64369
KERNEL_REPLAY_SUCCESS
VERIFICATION PASSED
```

The replay uses the same Lean kernel as the build. The correspondence with [the original question](problem.md) and the attribution of earlier results require mathematical and bibliographic review.

## Manuscript

The [PDF](../paper/paper.pdf) can be rebuilt with a LaTeX installation including Latin Modern, microtype, booktabs and enumitem. From `paper/` run `pdflatex -halt-on-error paper.tex` twice and repeat if cross-references change.
