# Counterexamples to Brualdi–Cao–Goldwasser Conjecture 3.1

For every `k ≥ 5` and `n ≥ k+2`, there is a fully indecomposable `n × n`
Boolean matrix with nonzero permanent that forces every supported permutation
to have an increasing subsequence of length `k`. Its number of zeros is

```text
z(n,k) = (k-2)n - floor((k-1)^2/4) - k + 4
       = g(n,k) - floor((k-3)/2),
g(n,k) = n(k-2) - floor((k²-8)/4).
```

Thus the family disproves Conjecture 3.1 of Richard A. Brualdi, Lei Cao and
John L. Goldwasser, *Permutation forcing (0,1)-matrices*, Australasian Journal
of Combinatorics **95**(2) (2026), 201–213,
[p. 212](https://ajc.maths.uq.edu.au/pdf/95/ajc_v95_p201.pdf).
The smallest member has order 7 and 16 zeros, whereas `g(7,5)=17`.
The deficit is unbounded as `k` grows. This result does not disprove their
Conjecture 1.2, whose lower bound is smaller.

`Challenge.lean` is the independent mathematical statement. It imports only
Mathlib and uses ordinary finite sets, permutations, Boolean matrices and
strictly increasing functions. Its single deliberate `sorry` is the statement
hole required for comparison. `Solution.lean` proves the same statement using
the complete proof development in `LeanBcg/`; the solution has no proof holes,
custom axioms or `native_decide` dependency.

The construction has two top rows, a chain of staircase columns in the middle,
and bottom rows supported on two adjacent columns. The bottom rows and staircase
columns give two increasing sequences. A counting argument forces one top-row
entry to precede both. For any potential zero rectangle, the rows or columns
on its boundary have at least one extra neighbor, proving full
indecomposability. Column counts give the exact number of zeros.

The submitted result is **only the infinite counterexample family**, Theorem 1
of the accompanying manuscript. The paper's lower bounds, computational table,
reduction, near-diagonal theorem, and `n=k+1` theorem are outside this formalization.
The Lean construction chooses one canonical set of staircase intervals; the
broader interval variations discussed in the manuscript are not formalized.

Authors and maintainers: Andreas Haberl (`andreas-haberl@gmx.de`) and
Tamás Nemes (`ta.nemes@proton.me`). The work was developed with Claude and audited
and revised with Codex. **No human has yet completed a fully understanding
review of the mathematical proofs.** See `formalization.yaml` for provenance.

## Build and compare

Lean and Mathlib are pinned to version 4.36.0, with exact dependency revisions in
`lake-manifest.json`.

```sh
lake exe cache get
lake build
python3 scripts/check_package.py
bash scripts/verify-comparator.sh
```

The last command uses the toolchain's Lean kernel, NanoDa and con-ron and needs
Linux with `bwrap` (bubblewrap). The Challenge's deliberate `sorry` warning is
expected; the proved development must compile without errors or warnings.
See `VALIDATION.md` for the checks actually completed during this audit.

## Preparing the repository snapshot

This is a **standalone repository folder**. Copy its contents, excluding `.lake`,
into a public GitHub repository, commit and push the final version, then submit
that repository and its full 40-character commit SHA. The project, Comparator
and metadata paths can use their conventional defaults.

Do not submit the enclosing research repository unchanged. Its existing tracked
dependency gitlinks and older Lean files do not meet Palomar's repository-wide
requirements. This folder contains the entire substantive proof and has no
local-path dependency on the enclosing repository.

The Apache-2.0 license covers this standalone package; cited works and external
dependencies retain their own licenses. No submission has been sent.
Requirements checked against [Palomar's submission guide](https://palomar-registry.org/how-to-submit)
and [submission standard](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md)
on 4 December 2026.
