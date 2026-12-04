module

public import LeanBcg.Main
public import Mathlib.Order.Fin.Basic
public import Mathlib.Data.Fintype.EquivFin

/-!
# The counterexample theorem in the paper's parameters

The statement below uses a Boolean matrix, actual permutations, and strictly
increasing subsequences. The zero count is written additively to avoid truncated
natural-number subtraction. Only the counterexample family is formalized here;
the paper's lower bounds and the case `n = k + 1` are separate results.
-/

@[expose] public section

namespace BCG

private theorem balanced_arithmetic (k : ℕ) (hk : 5 ≤ k) :
    let s := (k - 1) / 2
    let b := k - 1 - s
    s * b = (k - 1) ^ 2 / 4 ∧
    s * b + k = (k * k - 8) / 4 + (k - 3) / 2 + 4 := by
  dsimp
  rcases Nat.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
  · obtain ⟨t, rfl⟩ : ∃ t, j = t + 3 := ⟨j - 3, by omega⟩
    subst k
    have hs : (t + 3 + (t + 3) - 1) / 2 = t + 2 := by omega
    have hb : t + 3 + (t + 3) - 1 - (t + 2) = t + 3 := by omega
    rw [hs, hb]
    have hsub : t + 3 + (t + 3) - 1 = 2 * t + 5 := by omega
    rw [hsub]
    have hsq : (2 * t + 5) ^ 2 = 4 * ((t + 2) * (t + 3)) + 1 := by ring
    have hsq' : (t + 3 + (t + 3)) * (t + 3 + (t + 3)) =
        4 * (t * t + 6 * t + 7) + 8 := by ring
    rw [hsq, hsq']
    have hprod : (t + 2) * (t + 3) = t * t + 5 * t + 6 := by ring
    constructor <;> omega
  · obtain ⟨t, rfl⟩ : ∃ t, j = t + 2 := ⟨j - 2, by omega⟩
    subst k
    have hs : (2 * (t + 2) + 1 - 1) / 2 = t + 2 := by omega
    have hb : 2 * (t + 2) + 1 - 1 - (t + 2) = t + 2 := by omega
    rw [hs, hb]
    have hsub : 2 * (t + 2) + 1 - 1 = 2 * (t + 2) := by omega
    rw [hsub]
    have hsq : (2 * (t + 2)) ^ 2 = 4 * ((t + 2) * (t + 2)) := by ring
    have hsq' : (2 * (t + 2) + 1) * (2 * (t + 2) + 1) =
        4 * (t * t + 5 * t + 4) + 8 + 1 := by ring
    rw [hsq, hsq']
    have hprod : (t + 2) * (t + 2) = t * t + 4 * t + 4 := by ring
    constructor <;> omega

/-- For every `k ≥ 5` and `n ≥ k + 2`, a fully indecomposable Boolean matrix
has nonzero permanent, forces an increasing subsequence of length `k`, and has
exactly `g(n,k) - floor((k-3)/2)` zeros. This is Theorem 1 of the paper. -/
theorem counterexamples (n k : ℕ) (hk : 5 ≤ k) (hn : k + 2 ≤ n) :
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
  obtain ⟨L, hL, rfl⟩ : ∃ L, 2 ≤ L ∧ n = L + k := ⟨n - k, by omega, by omega⟩
  let s := (k - 1) / 2
  let b := k - 1 - s
  have hs : 1 ≤ s := by dsimp [s]; omega
  have hb : 1 ≤ b := by dsimp [b, s]; omega
  have hk' : s + b + 1 = k := by dsimp [b, s]; omega
  have hn' : L + k = L + s + b + 1 := by omega
  rw [hn']
  let A : Fin (L + s + b + 1) → Fin (L + s + b + 1) → Bool :=
    fun i j => decide (M L s b i.val j.val)
  refine ⟨A, ?_, ?_, ?_, ?_⟩
  · obtain ⟨f, hf, hM⟩ := per_pos (b := b) hL hs
    exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf, rfl⟩),
      fun i => by simpa [A] using hM i⟩
  · intro X Y hX hY hXY
    simpa [A] using fully_indecomposable hL hs hb X Y hX hY hXY
  · intro σ hσ
    obtain ⟨p, hp⟩ := forcing hL hs hb σ (by simpa [A] using hσ)
    have hp₁ : StrictMono p := Fin.strictMono_iff_lt_succ.2 (fun q => (hp q).1)
    have hp₂ : StrictMono (σ ∘ p) := Fin.strictMono_iff_lt_succ.2 (fun q => (hp q).2)
    exact hk' ▸ ⟨p, hp₁, hp₂⟩
  · have hz := zeros (b := b) hL hs hb
    have ha := balanced_arithmetic k hk
    change s * b = (k - 1) ^ 2 / 4 ∧
      s * b + k = (k * k - 8) / 4 + (k - 3) / 2 + 4 at ha
    dsimp only
    simp only [A, decide_eq_false_iff_not]
    have he : s + b - 1 = k - 2 := by omega
    rw [he, hk', Nat.mul_comm (k - 2)] at hz
    omega

end BCG
