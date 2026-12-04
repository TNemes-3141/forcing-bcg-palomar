# Validation on 4 December 2026

- Lean 4.36.0 and the pinned Mathlib revision build successfully.
- `lake build` builds all seven submitted Lean modules. The only warning is the
  deliberate `sorry` in `Challenge.lean`. The proved development has no warnings.
- `BCG.counterexamples` and the original `BCG.counterexample` depend only on
  `propext`, `Classical.choice`, and `Quot.sound`.
- Comparator compares `BCGSubmission.counterexamples` in Challenge and Solution
  and reports **“Your solution is okay!”**
- The bundled default Lean kernel, NanoDa, and con-ron all accept the Solution.
  con-ron reports 6,998 declarations accepted.
- `scripts/check_package.py` passes the static checks for source headers and
  sizes, permitted configuration fields, pinned Git dependencies, and absence of
  proof holes in the proved modules.
- `formalization.yaml` validates against the formalization.yaml v0.4 JSON schema.

The Comparator run was local on Windows with
`--inadvisably-no-sandbox`, because bubblewrap requires Linux. It used the
unmodified bundled checkers; the two external kernel paths were supplied in a
temporary configuration. Comparator explicitly warns that this mode does not
provide its isolation guarantee. It is **not** a completed Palomar verification
run. Run `bash scripts/verify-comparator.sh` on Linux for the standard isolated
check; that script registers both bundled external kernels.

The submitted source folder has no dependency on local caches. The local test
reused the pinned Mathlib cache through an ignored `.lake` junction. `.lake`,
compiled artifacts, and local audit tools are excluded from the accompanying
ZIP archive and must not be committed to the standalone submission repository.

These are mechanical and AI-assisted checks. Neither author has completed a
fully understanding human review. No repository was created or pushed and no
Palomar submission was sent during this audit.
