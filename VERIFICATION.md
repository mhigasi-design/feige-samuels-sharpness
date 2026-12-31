# Verification

Clean rebuild and Comparator check on 31 Dec 2026.

- Lean: `v4.36.0` (`lean-toolchain`: `leanprover/lean4:v4.36.0`)
- Mathlib: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- `lake exe cache get` installed the downloaded Mathlib cache. This package's own build outputs were then deleted, and `lake build` recompiled the project modules. Mathlib was not compiled from source. The build completed successfully (18322 jobs). `Feige.*`, `Challenge`, and `Solution` were reported as `Built`, not `Replayed`. Full output: `verification/lake-build.log`. Lake's dependency remote-URL notices are included with the local credential redacted.
- `lake comparator --config comparator.json` was run on Linux with the `bwrap` sandbox on. It accepted `Solution` against `Challenge` and printed `Your solution is okay!`. The recorded command, commit, date, sandbox status, full output, and exit code are in `verification/comparator.log`.
- `leanchecker` replay succeeded for `Challenge`, `Solution`, and every declaration-bearing module under `Feige/`, including `Feige.Samuels.Sharpness` and `Feige.Samuels.FiniteN`. The import-only umbrella modules `Feige` and `Feige.Vendor` exit from `leanchecker` with a segmentation fault; `Solution` imports `Feige` and its replay succeeded. Output: `verification/leanchecker.log`.
- The eight checked theorems depend only on `propext`, `Classical.choice`, and `Quot.sound`. Output: `verification/print-axioms.log`.
- `Challenge.lean` keeps the Palomar placeholder `sorry` on each stated theorem. `Solution.lean` and the files under `Feige/` contain no `sorry`.
