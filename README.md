# weight-one-lean-check

GitHub Actions check of `WeightOneCoreSupersymmetry.lean` against
[lsernau/grh-lean](https://github.com/lsernau/grh-lean), `grh-compact/`, commit
`72fead102f663d5c7a407964a13dc0cf9d977207` (Lean v4.35.0, Mathlib `56a00585`).

The workflow builds `grh-compact`, runs `scripts/PrintAxioms.lean`, then compiles
two copies of the file:

- `WeightOneCoreSupersymmetry.lean`: the original, unmodified.
- `WeightOneCoreSupersymmetry_patched.lean`: identical except that the binder `λ` in
  `paired_mode_norm_sq` is renamed to `l` (and `hλ` to `hl`), because `λ` is a Lean 4
  keyword.

Per its own header, the file is an untested starter of finite algebraic checks; it imports
the published arithmetic theorem and does not formalize the explicit formula, the Hilbert
completion, or the physical brane material.

Logs (`build.log`, `print_axioms.log`, `original.log`, `patched.log`) are uploaded as the
`logs` artifact. If `lake build` hits its 300-minute step timeout, re-run the workflow from
the Actions tab (workflow_dispatch); the project build cache resumes the build.
