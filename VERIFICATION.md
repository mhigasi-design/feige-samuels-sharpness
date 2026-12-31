# Verification

Independent rebuild on 31 Dec 2026.

- Lean: `v4.36.0` (`lean-toolchain`: `leanprover/lean4:v4.36.0`)
- Mathlib: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- `lake build` completed successfully (18322 jobs). Full output: `verification/lake-build.log`.
- `leanchecker` replay succeeded for `Challenge`, `Solution`, and every declaration-bearing module under `Feige/`, including `Feige.Samuels.Sharpness` and `Feige.Samuels.FiniteN`. The import-only umbrella modules `Feige` and `Feige.Vendor` exit from `leanchecker` with a segmentation fault; `Solution` imports `Feige` and its replay succeeded.
- The checked theorems depend only on `propext`, `Classical.choice`, and `Quot.sound`. Output: `verification/print-axioms.log`.
- `Challenge.lean` keeps the Palomar placeholder `sorry` on each stated theorem. `Solution.lean` and the files under `Feige/` contain no `sorry`.
