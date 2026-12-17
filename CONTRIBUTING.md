# Contributing

Start with the [problem statement and attribution](docs/problem.md) and the [proof guide](docs/proof-overview.md). A change to the motion class, the connectivity condition, the boundary assumptions or the order of the quantifiers changes the mathematical claim. Describe such changes explicitly.

- Run `python scripts/verify.py --cache` on a fresh checkout or `python scripts/verify.py` with dependencies already built.
- Keep the theorem checks and kernel replay in sync with the public declarations. Do not introduce placeholders, new axioms or native decision procedures.
- Preserve third-party notices and record any porting edits in [provenance](docs/provenance.md).
- Update both READMEs when the scope or citations change. For a prior result, include a stable source and the exact hypotheses it covers.
- For paper edits, rebuild the PDF from its LaTeX source and check links and page breaks.

Original code and documentation contributions use [Apache-2.0](LICENSE). Manuscript contributions use [CC BY 4.0](paper/PAPER_LICENSE.md).
