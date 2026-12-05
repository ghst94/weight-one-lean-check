# weight-one-lean-check

GitHub Actions check of `WeightOneCoreSupersymmetry.lean` against
[lsernau/grh-lean](https://github.com/lsernau/grh-lean), `grh-compact/`, commit
`72fead102f663d5c7a407964a13dc0cf9d977207` (Lean v4.35.0, Mathlib `56a00585`).

The workflow builds `grh-compact`, runs `scripts/PrintAxioms.lean`, then compiles
`WeightOneCoreSupersymmetry.lean` and prints `#print axioms` for its 11 theorems.
The check fails if Lean reports an error or if any theorem depends on `sorryAx`.

## Fix applied

The first version of the file did not compile: in `paired_mode_norm_sq` the binder
was named `λ`, which is a reserved keyword in Lean 4
(`error: unexpected token 'λ'; expected '_' or identifier`). It is now named `l`
(and `hλ` is now `hl`). Nothing else in the file changed.

## Result (run 47447767196, lake build 2 h 21 min)

- `grh-compact`: `Build completed successfully (9843 jobs)`. The five main theorems
  (`riemannHypothesis`, `riemannZeta_eq_zero_re`, `LFunction_ne_zero_of_half_lt_re`,
  `LFunction_eq_zero_re`, `LFunction_eq_zero_re_of_isPrimitive`) depend only on
  `[propext, Classical.choice, Quot.sound]`.
- `WeightOneCoreSupersymmetry.lean` (fixed): compiles, exit 0. `multiplet_count` and
  `iia_multiplet_count` use no axioms; the other nine use only
  `[propext, Classical.choice, Quot.sound]`. No `sorryAx`.

## Verification certificate

`.github/workflows/certificate.yml` (manual dispatch) rebuilds `grh-compact` from
source with no project cache, re-runs the axiom reports, and runs
`scripts/make_certificate.py`, which refuses to write a certificate if the file
contains `axiom`, `sorry`, `admit`, `native_decide`, `implemented_by`/`extern`,
`unsafe` or `debug.skipKernelTC`, or if any declaration uses a non-standard axiom.
On success it publishes `CERTIFICATE.md` plus the logs as a GitHub release
(see the Releases page).

## Scope

Per its own header, the file is a set of finite algebraic checks. It imports the
published arithmetic theorem and does not formalize the explicit formula, the Hilbert
completion, or the physical brane material.

Logs (`build.log`, `print_axioms.log`, `weight_one.log`) are uploaded as the `logs`
artifact. If `lake build` hits its 300-minute step timeout, re-run the workflow from
the Actions tab (workflow_dispatch); the project build cache resumes the build.
