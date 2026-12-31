# Feige's inequality for every δ > 0, and Samuels' conjecture, including sharpness

This repository contains the sharpness/attainment extension of the Feige/Samuels development. The underlying development is Ming-Chih Kao's formalisation of Zhi Ling's proof. It is derived from [koolkao/left-to-solve-palomar](https://github.com/koolkao/left-to-solve-palomar) at commit `d14852e`, subdirectory `palomar/feige-general-delta`.

A Lean project for the lower bounds and the sharpness and attainment results, proved by following Zhi Ling, *On Samuels' Conjecture*
([arXiv:2608.18392](https://arxiv.org/abs/2608.18392)).

From Kao's upstream development ([koolkao/left-to-solve-palomar](https://github.com/koolkao/left-to-solve-palomar) at `d14852e`):

- `FeigeSamuels.feige_general_delta`: for independent, nonnegative, integrable X₁, …, Xₙ with E[Xᵢ] ≤ μ
  (μ > 0) and every δ > 0, P(∑ Xᵢ − E[∑ Xᵢ] < δμ) ≥ min(δ/(1+δ), e⁻¹) (Feige's conjecture, SIAM J. Comput.
  35 (2006); Feige proved it with 1/13 in place of e⁻¹).
- `FeigeSamuels.samuels_lower`: for 0 ≤ m₁ ≤ … ≤ mₙ, λ > ∑ mᵢ and independent nonnegative Xᵢ with E[Xᵢ] = mᵢ,
  P(∑ Xᵢ < λ) ≥ minᵢ ∏_{j ≥ i} (1 − mⱼ/(λ − ∑_{k<i} mₖ)) (the lower-bound half of Ling's Theorem 1.1).

New in this repository (sharpness and attainment):

- `FeigeSamuels.samuels_sharp`: the infimum in Theorem 1.1 equals minᵢ qᵢ, so the bound is a minimum.
- `FeigeSamuels.samuels_qi_attained`: each qᵢ is attained by Ling's §2.3 family.
- `FeigeSamuels.samuels_min_attained`: some admissible family realises minᵢ qᵢ.
- `FeigeSamuels.feige_finite_n_sharp`: for `n ≥ 1` and `δ > 0`,
  `inf P(S < E S + δ) = min(δ/(1+δ), (1 − 1/(n+δ))ⁿ)`.
- `FeigeSamuels.feige_finite_n_attained`: the finite-n bound is attained.
- `FeigeSamuels.feige_dimfree_sInf`: `inf_{n ≥ 1} c_{n,δ} = min(δ/(1+δ), e⁻¹)`. Each fixed `n` attains
  its own constant. The infimum over `n` is attained at `n = 1` when `δ/(1+δ) ≤ e⁻¹`; when
  `e⁻¹ < δ/(1+δ)` the identity is only an infimum over `n`.

The Lean development was first published in [koolkao/feige-lean](https://github.com/koolkao/feige-lean)
(v1.1.0, commit `7da24abf1619706bf4f705bb24aa4d00bc63b49f`, Zenodo doi:10.5281/zenodo.24573988).

## Changes relative to upstream

Compared with [koolkao/left-to-solve-palomar](https://github.com/koolkao/left-to-solve-palomar) at commit `d14852e`, project path `palomar/feige-general-delta`:

- New: `Feige/Samuels/Sharpness.lean` and `Feige/Samuels/FiniteN.lean` (the sharpness and attainment proofs), `VERIFICATION.md`, `verification/` (`lake-build.log`, `leanchecker.log`, `print-axioms.log`, `comparator.log`), `LICENSE`, `NOTICE`, `.gitignore`.
- Changed: `Challenge.lean` and `Solution.lean` (new statements and their proofs), `Feige.lean` (imports the two new modules), `comparator.json` (the new theorem names; `definition_names` remains empty), `README.md`, `formalization.yaml`.
- Unchanged: every other file under `Feige/`, including `Feige/Vendor/LeanPool/`, and `lakefile.toml`, `lean-toolchain`, and `lake-manifest.json`.

Kao's port of the upstream `Feige/` tree into the module system is otherwise unchanged: `module` headers, public imports, public sections, and one explicit-argument fix in `Feige/Calculus/Prop51.lean`, marked `Port`. That sentence describes Kao's port, not the additions in this repository.

- `Challenge.lean`: the statements in Mathlib vocabulary, with the bound qᵢ written out. It imports only
  Mathlib; each `sorry` is deliberate.
- `Solution.lean`: proves the same declarations from the proof development in `Feige/`.
- `Feige/`: Kao's port of the source repository's `Feige/` tree into the module system. `Feige/MainUniv.lean` is part of that port: `main` with Ω in any universe.
- `Feige/Samuels/Sharpness.lean`, `Feige/Samuels/FiniteN.lean`: the sharpness and attainment proofs added in this repository.
- `Feige/Vendor/LeanPool/`: thirteen files vendored from [LeanPool/lean-pool](https://github.com/LeanPool/lean-pool)
  (`LeanPool/Feige/`, commit `9decab6341e6b0fd82bd7f9763a5dd7a9ce8778d`; Zhengqing Zhou and contributors,
  Apache-2.0, see the `LICENSE` in that folder and each file's header): the two-point mixture decomposition.
- `VERIFICATION.md`, `verification/`: the recorded clean rebuild, Comparator run, leanchecker replay, and axiom output.
- `comparator.json`, `formalization.yaml`: Palomar metadata.

Lean `v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (the `v4.36.0` tag).

## Check

```text
lake exe cache get
lake build
lake comparator --config comparator.json
```

Comparator needs `bwrap` (Linux). The Palomar starter template's script is
[scripts/verify-comparator.sh](https://github.com/PalomarRegistry/PalomarTemplate/blob/main/scripts/verify-comparator.sh);
that script is not in this repository. On 31 Dec 2026, `lake comparator --config comparator.json` accepted
`Solution` against `Challenge` on Linux with the `bwrap` sandbox on. The recorded clean rebuild, Comparator
run, leanchecker replay, and axiom output are in `VERIFICATION.md` and `verification/`.

Licence: Apache-2.0 (the repository's root `LICENSE`), with the attributions in its `NOTICE`.

This repository has not been submitted to Palomar. A submission would use this repository,
[mhigasi-design/feige-samuels-sharpness](https://github.com/mhigasi-design/feige-samuels-sharpness),
at a full commit SHA, with the project at the repository root and Comparator path `comparator.json`.
The underlying entry remains [koolkao/left-to-solve-palomar](https://github.com/koolkao/left-to-solve-palomar)
at commit `d14852e`, project path `palomar/feige-general-delta`.

The sharpness and attainment proofs were added later, with Grok Bot, on top of Ming-Chih Kao's
development. The extension was reviewed by Gemini Neon and Claude Opus 5.6 at Marcelo Higasi's request
(see formalization.yaml). Kao remains the author of that underlying formalisation. This later extension has not
been reviewed by Palomar, and Kao has not been recorded as approving it.
