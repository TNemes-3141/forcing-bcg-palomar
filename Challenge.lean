module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Monotone.Defs

/-!
# Counterexamples to Brualdi--Cao--Goldwasser, Conjecture 3.1

For every k >= 5 and n >= k+2, there is an n by n (0,1)-matrix A:
* a supported permutation certifies that its permanent is nonzero;
* every nonempty row set X and column set Y with |X|+|Y|=n contains a one;
  this is full indecomposability in the source's definition;
* every supported permutation has a strictly increasing subsequence of length k;
* the number Z of zero entries is
  (k-2)n - floor((k-1)^2/4) - k + 4
  = g(n,k) - floor((k-3)/2), strictly below g(n,k).
Here g(n,k)=n(k-2)-floor((k^2-8)/4). Additive equalities avoid truncated
subtraction in the first formula. A Boolean entry true means 1 and false means 0.

This disproves Conjecture 3.1 of R. A. Brualdi, L. Cao, J. L. Goldwasser,
Permutation forcing (0,1)-matrices, Australas. J. Combin. 95(2) (2026),
201--213, p. 212. The smallest parameter pair is n=7, k=5, with 16 zeros
instead of g(7,5)=17. The claimed deficit grows without bound as k grows.

This submission covers the infinite counterexample family only. It does not
formalize the accompanying paper's lower bounds, exact-value table, reduction,
or the case n=k+1. No human has completed a fully understanding review.
-/

public section

/-- The infinite counterexample family, with every claimed property explicit. -/
theorem BCGSubmission.counterexamples (n k : ℕ) (hk : 5 ≤ k) (hn : k + 2 ≤ n) :
    ∃ A : Fin n → Fin n → Bool,
      (∃ σ : Equiv.Perm (Fin n), ∀ i, A i (σ i) = true) ∧
      (∀ X Y : Finset (Fin n), X.Nonempty → Y.Nonempty → X.card + Y.card = n →
        ∃ i ∈ X, ∃ j ∈ Y, A i j = true) ∧
      (∀ σ : Equiv.Perm (Fin n), (∀ i, A i (σ i) = true) →
        ∃ p : Fin k → Fin n, StrictMono p ∧ StrictMono (σ ∘ p)) ∧
      let Z := ((Finset.univ : Finset (Fin n × Fin n)).filter
        (fun p => A p.1 p.2 = false)).card
      Z + (k - 1) ^ 2 / 4 + k = n * (k - 2) + 4 ∧
      Z + (k - 3) / 2 = n * (k - 2) - (k * k - 8) / 4 ∧
      Z < n * (k - 2) - (k * k - 8) / 4 := by
  sorry
