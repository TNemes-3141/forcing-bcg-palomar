module

public import LeanBcg.Family
public import LeanBcg.ZeroCount

/-!
# Main theorem: Conjecture 3.1 of Brualdi–Cao–Goldwasser is false for every k ≥ 5 and n ≥ k + 2

R. A. Brualdi, L. Cao, J. L. Goldwasser, *Permutation forcing (0,1)-matrices*, Australas. J. Combin. 95(2)
(2026) 201–213, Conjecture 3.1: "If 4 < k ≤ n and A is an n × n 12⋯k-permutation forcing (0,1)-matrix
with fewer than g(n,k) 0's, then A is partly decomposable", g(n,k) = n(k-2) - ⌊(k²-8)/4⌋.

For `k ≥ 5` and `n = L + k` with `L ≥ 2`, put `s = ⌊(k-1)/2⌋`, `b = k - 1 - s`; then `n = L + s + b + 1`
and the matrix `M L s b` of `LeanBcg.Family` is a counterexample:
* it has a permutation below it (nonzero permanent),
* it is fully indecomposable,
* every permutation below it contains `12⋯k`,
* it has fewer than `g(n,k)` zeros.
-/

@[expose] public section

namespace BCG

variable {L s b : ℕ}

/-- An explicit permutation below `M` (so the permanent is nonzero). -/
def permRow (L s : ℕ) (i : ℕ) : ℕ :=
  if i ≤ 1 then i else if i ≤ s + 1 then L + i - 2 else if i < L + s then i - s else i

theorem per_pos (hL : 2 ≤ L) (hs : 1 ≤ s) :
    ∃ f : Fin (L + s + b + 1) → Fin (L + s + b + 1),
      Function.Injective f ∧ ∀ i, M L s b i.val (f i).val := by
  have hlt : ∀ i : Fin (L + s + b + 1), permRow L s i.val < L + s + b + 1 := by
    intro i; have := i.isLt; unfold permRow; split_ifs <;> omega
  refine ⟨fun i => ⟨permRow L s i.val, hlt i⟩, ?_, ?_⟩
  · intro i1 i2 h
    have h' := congrArg Fin.val h
    simp only at h'
    apply Fin.ext
    unfold permRow at h'
    split_ifs at h' <;> omega
  · intro i
    have := i.isLt
    simp only
    unfold permRow M
    split_ifs <;> simp_all <;> omega

/-- The parameters: `s = ⌊(k-1)/2⌋`, `b = k - 1 - s`. -/
theorem counterexample (L k : ℕ) (hL : 2 ≤ L) (hk : 5 ≤ k) :
    let s := (k - 1) / 2
    let b := k - 1 - s
    let n := L + s + b + 1
    -- n = L + k
    n = L + k ∧
    -- nonzero permanent
    (∃ f : Fin n → Fin n, Function.Injective f ∧ ∀ i, M L s b i.val (f i).val) ∧
    -- fully indecomposable
    (∀ X Y : Finset (Fin n), X.Nonempty → Y.Nonempty → X.card + Y.card = n →
      ∃ i ∈ X, ∃ j ∈ Y, M L s b i.val j.val) ∧
    -- 12⋯k-permutation forcing
    (∀ σ : Equiv.Perm (Fin n), (∀ i, M L s b i.val (σ i).val) →
      ∃ p : Fin (s + b + 1) → Fin n,
        ∀ q : Fin (s + b), p q.castSucc < p q.succ ∧ σ (p q.castSucc) < σ (p q.succ)) ∧
    s + b + 1 = k ∧
    -- fewer than g(n,k) zeros
    ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => ¬ M L s b p.1.val p.2.val)).card
      < n * (k - 2) - (k * k - 8) / 4 := by
  intro s b n
  have hs : 1 ≤ s := by simp only [s]; omega
  have hb : 1 ≤ b := by simp only [b, s]; omega
  have hk' : s + b + 1 = k := by simp only [b, s]; omega
  refine ⟨by simp only [n]; omega, per_pos hL hs, fun X Y hX hY h => fully_indecomposable hL hs hb X Y hX hY h,
    fun σ hσ => forcing hL hs hb σ hσ, hk', ?_⟩
  have hz := zeros (b := b) hL hs hb
  -- arithmetic: (k*k - 8)/4 + 4 < s*b + k
  have key : (k * k - 8) / 4 + 4 < s * b + k := by
    have h4 : (k * k - 8) / 4 < s * b + k - 4 := by
      rw [Nat.div_lt_iff_lt_mul (by norm_num)]
      rcases Nat.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
      · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 3 := ⟨j - 3, by omega⟩
        have hsj : s = j' + 2 := by simp only [s]; omega
        have hbj : b = j' + 3 := by simp only [b, s]; omega
        rw [hsj, hbj, hj]
        have e : (j' + 2) * (j' + 3) + (j' + 3 + (j' + 3)) - 4 = (j' + 2) * (j' + 3) + 2 * j' + 2 := by
          omega
        rw [e]
        have : (j' + 3 + (j' + 3)) * (j' + 3 + (j' + 3)) < ((j' + 2) * (j' + 3) + 2 * j' + 2) * 4 + 8 := by
          nlinarith
        omega
      · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 2 := ⟨j - 2, by omega⟩
        have hsj : s = j' + 2 := by simp only [s]; omega
        have hbj : b = j' + 2 := by simp only [b, s]; omega
        rw [hsj, hbj, hj]
        have e : (j' + 2) * (j' + 2) + (2 * (j' + 2) + 1) - 4 = (j' + 2) * (j' + 2) + 2 * j' + 1 := by
          omega
        rw [e]
        have : (2 * (j' + 2) + 1) * (2 * (j' + 2) + 1) < ((j' + 2) * (j' + 2) + 2 * j' + 1) * 4 + 8 := by
          nlinarith
        omega
    omega
  have hkn : s + b - 1 = k - 2 := by omega
  rw [hkn] at hz
  have e1 : (k - 2) * (L + s + b + 1) = n * (k - 2) := Nat.mul_comm _ _
  rw [e1, hk'] at hz
  show ((Finset.univ : Finset (Fin (L + s + b + 1) × Fin (L + s + b + 1))).filter
      (fun p => ¬ M L s b p.1.val p.2.val)).card < n * (k - 2) - (k * k - 8) / 4
  generalize ((Finset.univ : Finset (Fin (L + s + b + 1) × Fin (L + s + b + 1))).filter
      (fun p => ¬ M L s b p.1.val p.2.val)).card = Z at hz ⊢
  generalize n * (k - 2) = P at hz ⊢
  generalize k * k = Q at key ⊢
  generalize s * b = R at hz key
  omega

end BCG
