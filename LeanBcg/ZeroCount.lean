module

public import LeanBcg.Family

/-!
# Number of zeros of `M(N; s, b)`

Column by column: a column of block `L` has `b` zeros, staircase column `L + c` has `N - |S_c|` zeros,
and the `b + 1` columns of block `R` have `b(b-1)` zeros together.
-/

@[expose] public section

namespace BCG

variable {L s b : ℕ}

/-- Counting over `Fin N` with a predicate on values is counting over `range N`. -/
lemma card_fin_filter (N : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.univ : Finset (Fin N)).filter (fun j => P j.val)).card = ((Finset.range N).filter P).card := by
  rw [← Finset.card_map Fin.valEmbedding]
  congr 1
  ext x
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range,
    Fin.valEmbedding_apply]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨j.isLt, hj⟩
  · rintro ⟨hx, hP⟩; exact ⟨⟨x, hx⟩, hP, rfl⟩

/-- Zeros in column `j` (as a subset of `range N`). -/
def colZeros (L s b j : ℕ) : Finset ℕ := (Finset.range (L + s + b + 1)).filter (fun i => ¬ M L s b i j)

lemma colZeros_L (_hL : 2 ≤ L) (j : ℕ) (hj : j < L) : (colZeros L s b j).card = b := by
  have : colZeros L s b j = Finset.Ico (L + s + 1) (L + s + b + 1) := by
    ext i
    rw [colZeros, Finset.mem_filter]
    simp only [Finset.mem_range, Finset.mem_Ico]
    unfold M
    split_ifs <;> simp only [not_true_eq_false, and_false, false_iff, not_or, not_and] at * <;> omega
  rw [this, Nat.card_Ico]; omega

lemma colZeros_C (hL : 2 ≤ L) (j : ℕ) (hj1 : L ≤ j) (hj2 : j + 1 < L + s) :
    (colZeros L s b j).card = L + s + b + 1 - 2 := by
  have : colZeros L s b j = (Finset.range (L + s + b + 1)) \ {j - L + 2, j - L + 3} := by
    ext i
    rw [colZeros, Finset.mem_filter]
    simp only [Finset.mem_range, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    unfold M
    split_ifs <;> simp only [not_true_eq_false, and_false, false_iff, not_or, not_and] at * <;> omega
  rw [this, Finset.card_sdiff_of_subset]
  · rw [Finset.card_range, Finset.card_pair (by omega)]
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_range]
    omega

lemma colZeros_Clast (hL : 2 ≤ L) (hs : 1 ≤ s) :
    (colZeros L s b (L + s - 1)).card = L + s + b + 1 - L := by
  have : colZeros L s b (L + s - 1) = (Finset.range (L + s + b + 1)) \ Finset.Icc (s + 1) (L + s) := by
    ext i
    rw [colZeros, Finset.mem_filter]
    simp only [Finset.mem_range, Finset.mem_sdiff, Finset.mem_Icc]
    unfold M
    split_ifs <;> simp only [not_true_eq_false, and_false, false_iff, not_or, not_and] at * <;> omega
  rw [this, Finset.card_sdiff_of_subset]
  · rw [Finset.card_range, Nat.card_Icc]; omega
  · intro x hx
    simp only [Finset.mem_Icc] at hx
    simp only [Finset.mem_range]
    omega

lemma colZeros_R (j : ℕ) (hj1 : L + s ≤ j) :
    colZeros L s b j = (Finset.Ico (L + s + 1) (L + s + b + 1)) \ {j, j + 1} := by
  ext i
  rw [colZeros, Finset.mem_filter]
  simp only [Finset.mem_range, Finset.mem_sdiff, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]
  unfold M
  split_ifs <;> simp only [not_true_eq_false, and_false, false_iff, not_or, not_and] at * <;> omega

lemma colZeros_R_card (_hL : 2 ≤ L) (j : ℕ) (hj1 : L + s ≤ j) (hj2 : j < L + s + b + 1) :
    (colZeros L s b j).card + (if L + s + 1 ≤ j then 1 else 0) + (if j + 1 < L + s + b + 1 then 1 else 0)
      = b := by
  rw [colZeros_R j hj1]
  have h := Finset.card_sdiff_add_card_inter (Finset.Ico (L + s + 1) (L + s + b + 1)) {j, j + 1}
  rw [Nat.card_Ico] at h
  have hi : (Finset.Ico (L + s + 1) (L + s + b + 1) ∩ {j, j + 1}).card
      = (if L + s + 1 ≤ j then 1 else 0) + (if j + 1 < L + s + b + 1 then 1 else 0) := by
    by_cases h1 : L + s + 1 ≤ j <;> by_cases h2 : j + 1 < L + s + b + 1
    · rw [ite_eq_left h1, ite_eq_left h2]
      have : Finset.Ico (L + s + 1) (L + s + b + 1) ∩ {j, j + 1} = {j, j + 1} := by
        ext x; simp only [Finset.mem_inter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; omega
      rw [this, Finset.card_pair (by omega)]
    · rw [ite_eq_left h1, ite_eq_right h2]
      have : Finset.Ico (L + s + 1) (L + s + b + 1) ∩ {j, j + 1} = {j} := by
        ext x; simp only [Finset.mem_inter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; omega
      rw [this, Finset.card_singleton]
    · rw [ite_eq_right h1, ite_eq_left h2]
      have : Finset.Ico (L + s + 1) (L + s + b + 1) ∩ {j, j + 1} = {j + 1} := by
        ext x; simp only [Finset.mem_inter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; omega
      rw [this, Finset.card_singleton]
    · rw [ite_eq_right h1, ite_eq_right h2]
      have : Finset.Ico (L + s + 1) (L + s + b + 1) ∩ {j, j + 1} = ∅ := by
        ext x; simp only [Finset.mem_inter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton,
          Finset.notMem_empty, iff_false]; omega
      rw [this, Finset.card_empty]
  omega

lemma sum_R (hL : 2 ≤ L) :
    ∑ j ∈ Finset.Ico (L + s) (L + s + b + 1), (colZeros L s b j).card + b + b = (b + 1) * b := by
  have key : ∑ j ∈ Finset.Ico (L + s) (L + s + b + 1),
      ((colZeros L s b j).card + (if L + s + 1 ≤ j then 1 else 0) + (if j + 1 < L + s + b + 1 then 1 else 0))
      = ∑ j ∈ Finset.Ico (L + s) (L + s + b + 1), b := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_Ico] at hj
    exact colZeros_R_card hL j hj.1 hj.2
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, smul_eq_mul] at key
  have e1 : ∑ j ∈ Finset.Ico (L + s) (L + s + b + 1), (if L + s + 1 ≤ j then 1 else 0) = b := by
    rw [Finset.sum_boole]
    have : (Finset.Ico (L + s) (L + s + b + 1)).filter (fun j => L + s + 1 ≤ j)
        = Finset.Ico (L + s + 1) (L + s + b + 1) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
    rw [this, Nat.card_Ico]; push_cast; omega
  have e2 : ∑ j ∈ Finset.Ico (L + s) (L + s + b + 1), (if j + 1 < L + s + b + 1 then 1 else 0) = b := by
    rw [Finset.sum_boole]
    have : (Finset.Ico (L + s) (L + s + b + 1)).filter (fun j => j + 1 < L + s + b + 1)
        = Finset.Ico (L + s) (L + s + b) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
    rw [this, Nat.card_Ico]; push_cast; omega
  rw [e1, e2] at key
  rw [key]
  have : L + s + b + 1 - (L + s) = b + 1 := by omega
  rw [this]

/-- Sum of the zero counts of all columns. -/
lemma sum_all (hL : 2 ≤ L) (hs : 1 ≤ s) :
    ∑ j ∈ Finset.range (L + s + b + 1), (colZeros L s b j).card + b + b
      = L * b + (s - 1) * (L + s + b + 1 - 2) + (L + s + b + 1 - L) + (b + 1) * b := by
  have hsplit : Finset.range (L + s + b + 1) = Finset.Ico 0 (L + s + b + 1) := Finset.range_eq_Ico _
  rw [hsplit, ← Finset.sum_Ico_consecutive _ (show 0 ≤ L by omega) (show L ≤ L + s + b + 1 by omega),
    ← Finset.sum_Ico_consecutive _ (show L ≤ L + s - 1 by omega) (show L + s - 1 ≤ L + s + b + 1 by omega),
    ← Finset.sum_Ico_consecutive _ (show L + s - 1 ≤ L + s by omega) (show L + s ≤ L + s + b + 1 by omega)]
  have hA : ∑ j ∈ Finset.Ico 0 L, (colZeros L s b j).card = L * b := by
    rw [Finset.sum_congr rfl (fun j hj => colZeros_L (b := b) (s := s) hL j (Finset.mem_Ico.mp hj).2),
      Finset.sum_const, Nat.card_Ico, smul_eq_mul, Nat.sub_zero]
  have hB : ∑ j ∈ Finset.Ico L (L + s - 1), (colZeros L s b j).card = (s - 1) * (L + s + b + 1 - 2) := by
    rw [Finset.sum_congr rfl (fun j hj => colZeros_C (b := b) hL j (Finset.mem_Ico.mp hj).1
      (by have := (Finset.mem_Ico.mp hj).2; omega)), Finset.sum_const, Nat.card_Ico, smul_eq_mul]
    congr 1; omega
  have hC : ∑ j ∈ Finset.Ico (L + s - 1) (L + s), (colZeros L s b j).card = L + s + b + 1 - L := by
    have : Finset.Ico (L + s - 1) (L + s) = {L + s - 1} := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
    rw [this, Finset.sum_singleton, colZeros_Clast hL hs]
  have hD := sum_R (b := b) (s := s) hL
  omega

/-- **Number of zeros** of `M(N; s, b)`, `N = L + s + b + 1`, `k = s + b + 1`:
`#0 = (k - 2) N - s b - k + 4`, written without subtraction. -/
theorem zeros (hL : 2 ≤ L) (hs : 1 ≤ s) (hb : 1 ≤ b) :
    ((Finset.univ : Finset (Fin (L + s + b + 1) × Fin (L + s + b + 1))).filter
        (fun p => ¬ M L s b p.1.val p.2.val)).card + s * b + (s + b + 1)
      = (s + b - 1) * (L + s + b + 1) + 4 := by
  have hcol : ((Finset.univ : Finset (Fin (L + s + b + 1) × Fin (L + s + b + 1))).filter
        (fun p => ¬ M L s b p.1.val p.2.val)).card
      = ∑ j ∈ Finset.range (L + s + b + 1), (colZeros L s b j).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type_right]
    rw [← Fin.sum_univ_eq_sum_range (fun j => (colZeros L s b j).card)]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.card_filter]
    exact card_fin_filter _ (fun i => ¬ M L s b i j.val)
  have hsum := sum_all (b := b) hL hs
  rw [hcol]
  have h2 : L + s + b + 1 - 2 = L + s + b - 1 := by omega
  have h3 : L + s + b + 1 - L = s + b + 1 := by omega
  rw [h2, h3] at hsum
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  obtain ⟨L', rfl⟩ : ∃ L', L = L' + 2 := ⟨L - 2, by omega⟩
  simp only [Nat.add_sub_cancel] at hsum ⊢
  have e : L' + 2 + (s' + 1) + (b' + 1) - 1 = L' + s' + b' + 3 := by omega
  rw [e] at hsum
  have e' : s' + 1 + (b' + 1) - 1 = s' + b' + 1 := by omega
  rw [e']
  nlinarith [hsum]

end BCG
