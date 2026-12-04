module

public import LeanBcg.Result

/-! Proved version of the independent Challenge statement. -/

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
      Z < n * (k - 2) - (k * k - 8) / 4 := BCG.counterexamples n k hk hn
