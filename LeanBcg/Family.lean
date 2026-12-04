module

public import Mathlib.Tactic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Fintype.Card

/-!
# The family M(n; s, b) of counterexamples to Conjecture 3.1 of Brualdi–Cao–Goldwasser

Rows and columns are numbered `0, …, N-1` with `N = L + s + b + 1` (so `L = n - k` with `k = s + b + 1`).

* columns `0 … L-1` form the block `L`, columns `L … L+s-1` the staircase block `C`,
  columns `L+s … N-1` the block `R` (`b + 1` columns);
* rows `0, 1` are the top rows, rows `2 … L+s` the middle rows, rows `L+s+1 … N-1` the `b` bottom rows;
* staircase column `L + c` has its ones exactly in the rows of the interval
  `S_c = {c+2, c+3}` (if `c + 1 < s`) resp. `S_{s-1} = {s+1, …, L+s}`;
* bottom row `i` has its ones exactly in the columns `i - 1` and `i`;
* all other entries in the top and middle rows are ones.
-/

@[expose] public section

namespace BCG

/-- The entry `M(i, j)` of the matrix `M(N; s, b)`, `N = L + s + b + 1`. -/
def M (L s _b : ℕ) (i j : ℕ) : Prop :=
  if L ≤ j ∧ j < L + s then
    (if j + 1 < L + s then (i = j - L + 2 ∨ i = j - L + 3) else (s + 1 ≤ i ∧ i ≤ L + s))
  else if i < L + s + 1 then True else (j + 1 = i ∨ j = i)

instance (L s b i j : ℕ) : Decidable (M L s b i j) := by unfold M; infer_instance

section forcing

variable {L s b : ℕ}

/-- Ones in a bottom row. -/
lemma bottom_cols (hL : 2 ≤ L) (i j : ℕ) (hi : L + s + 1 ≤ i) (h : M L s b i j) :
    j + 1 = i ∨ j = i := by
  unfold M at h
  split_ifs at h with h1 h2 h3 <;> omega

/-- Ones in the two top rows avoid the staircase block. -/
lemma top_cols (_hL : 2 ≤ L) (i j : ℕ) (hi : i ≤ 1) (h : M L s b i j) : j < L ∨ L + s ≤ j := by
  unfold M at h
  split_ifs at h with h1 h2 <;> omega

/-- The row of a one in staircase column `L + c`. -/
lemma stair_rows (hL : 2 ≤ L) (c i : ℕ) (hc : c < s) (h : M L s b i (L + c)) :
    (c + 1 < s ∧ (i = c + 2 ∨ i = c + 3)) ∨ (c + 1 = s ∧ s + 1 ≤ i ∧ i ≤ L + s) := by
  unfold M at h
  split_ifs at h with h1 h2 <;> omega

/-- **Forcing.** Every permutation `σ` with all positions `(i, σ i)` among the ones of `M` has `s + b + 1`
positions `(p_0, σ p_0), …, (p_{s+b}, σ p_{s+b})` that increase in both coordinates, i.e. it contains
the pattern `12⋯k` with `k = s + b + 1`. -/
theorem forcing (hL : 2 ≤ L) (hs : 1 ≤ s) (hb : 1 ≤ b)
    (σ : Equiv.Perm (Fin (L + s + b + 1))) (hσ : ∀ i, M L s b i.val (σ i).val) :
    ∃ p : Fin (s + b + 1) → Fin (L + s + b + 1),
      ∀ q : Fin (s + b), p q.castSucc < p q.succ ∧ σ (p q.castSucc) < σ (p q.succ) := by
  -- (i) bottom rows
  have hbot : ∀ t : ℕ, t < b → ∀ (h : L + s + 1 + t < L + s + b + 1),
      (σ ⟨L + s + 1 + t, h⟩).val + 1 = L + s + 1 + t ∨ (σ ⟨L + s + 1 + t, h⟩).val = L + s + 1 + t :=
    fun t _ h => bottom_cols hL _ _ (by omega) (hσ ⟨L + s + 1 + t, h⟩)
  -- (iii) one of the two top rows goes into block L
  have htop : ∃ i0 : Fin (L + s + b + 1), i0.val ≤ 1 ∧ (σ i0).val < L := by
    by_contra hcon
    push Not at hcon
    -- rows 0, 1 and the b bottom rows are mapped injectively into the b + 1 columns of R
    let row : Fin (b + 2) → Fin (L + s + b + 1) := fun q =>
      if q.val ≤ 1 then ⟨q.val, by omega⟩ else ⟨L + s + 1 + (q.val - 2), by omega⟩
    have hrow_inj : Function.Injective row := by
      intro q1 q2 h
      simp only [row] at h
      split_ifs at h <;> simp [Fin.ext_iff] at h <;> exact Fin.ext (by omega)
    have hmaps : ∀ q, L + s ≤ (σ (row q)).val := by
      intro q
      simp only [row]
      split_ifs with hq
      · have h1 := hcon ⟨q.val, by omega⟩ (by simp; omega)
        have h2 := top_cols hL q.val _ hq (hσ ⟨q.val, by omega⟩)
        omega
      · have := hbot (q.val - 2) (by omega) (by omega)
        omega
    let img := (Finset.univ : Finset (Fin (b + 2))).image (fun q => (σ (row q)).val)
    have hcard : img.card = b + 2 := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro q1 q2 h
        apply hrow_inj
        exact σ.injective (Fin.ext h)
    have hsub : img ⊆ Finset.Ico (L + s) (L + s + b + 1) := by
      intro v hv
      simp only [img, Finset.mem_image, Finset.mem_univ, true_and] at hv
      obtain ⟨q, rfl⟩ := hv
      simp only [Finset.mem_Ico]
      exact ⟨hmaps q, (σ (row q)).isLt⟩
    have := Finset.card_le_card hsub
    simp only [Nat.card_Ico] at this
    omega
  obtain ⟨i0, hi0, hσi0⟩ := htop
  -- a total way to name positions
  let toFin : ℕ → Fin (L + s + b + 1) := fun v => ⟨v % (L + s + b + 1), Nat.mod_lt _ (by omega)⟩
  have toFin_val : ∀ v, v < L + s + b + 1 → (toFin v).val = v := fun v hv => Nat.mod_eq_of_lt hv
  have hbot' : ∀ v, L + s + 1 ≤ v → v < L + s + b + 1 →
      (σ (toFin v)).val + 1 = v ∨ (σ (toFin v)).val = v := by
    intro v h1 h2
    have := bottom_cols (b := b) hL (toFin v).val (σ (toFin v)).val (by rw [toFin_val v h2]; omega)
      (hσ (toFin v))
    rwa [toFin_val v h2] at this
  have hst' : ∀ c, c < s →
      (σ (σ.symm (toFin (L + c)))).val = L + c ∧
      ((c + 1 < s ∧ ((σ.symm (toFin (L + c))).val = c + 2 ∨ (σ.symm (toFin (L + c))).val = c + 3)) ∨
       (c + 1 = s ∧ s + 1 ≤ (σ.symm (toFin (L + c))).val ∧ (σ.symm (toFin (L + c))).val ≤ L + s)) := by
    intro c hc
    have hv := toFin_val (L + c) (by omega)
    refine ⟨by rw [Equiv.apply_symm_apply, hv], ?_⟩
    have := hσ (σ.symm (toFin (L + c)))
    rw [Equiv.apply_symm_apply, hv] at this
    exact stair_rows hL c _ hc this
  let pN : ℕ → Fin (L + s + b + 1) := fun v =>
    if v = 0 then i0 else if v ≤ s then σ.symm (toFin (L + (v - 1))) else toFin (L + v)
  refine ⟨fun q => pN q.val, fun q => ?_⟩
  have hq := q.isLt
  show pN q.val < pN (q.val + 1) ∧ σ (pN q.val) < σ (pN (q.val + 1))
  simp only [Fin.lt_def]
  by_cases h0 : q.val = 0
  · -- top row → first staircase column
    have hA := hst' (q.val + 1 - 1) (by omega)
    dsimp only [pN]
    rw [ite_eq_left h0, ite_eq_right (show ¬ (q.val + 1 = 0) by omega), ite_eq_left (show q.val + 1 ≤ s by omega)]
    constructor <;> omega
  · by_cases h1 : q.val + 1 ≤ s
    · -- staircase column → next staircase column
      have hA := hst' (q.val - 1) (by omega)
      have hB := hst' (q.val + 1 - 1) (by omega)
      have hne : (σ.symm (toFin (L + (q.val - 1)))).val ≠ (σ.symm (toFin (L + (q.val + 1 - 1)))).val := by
        intro h
        have h' : (σ (σ.symm (toFin (L + (q.val - 1))))).val
            = (σ (σ.symm (toFin (L + (q.val + 1 - 1))))).val := by rw [Fin.ext h]
        omega
      dsimp only [pN]
      rw [ite_eq_right h0, ite_eq_left (show q.val ≤ s by omega), ite_eq_right (show ¬ (q.val + 1 = 0) by omega), ite_eq_left h1]
      constructor <;> omega
    · by_cases h2 : q.val = s
      · -- last staircase column → first bottom row
        have hA := hst' (q.val - 1) (by omega)
        have hB := hbot' (L + (q.val + 1)) (by omega) (by omega)
        have hv := toFin_val (L + (q.val + 1)) (by omega)
        dsimp only [pN]
        rw [ite_eq_right h0, ite_eq_left (show q.val ≤ s by omega), ite_eq_right (show ¬ (q.val + 1 = 0) by omega), ite_eq_right h1]
        constructor <;> omega
      · -- bottom row → next bottom row
        have hA := hbot' (L + q.val) (by omega) (by omega)
        have hB := hbot' (L + (q.val + 1)) (by omega) (by omega)
        have hv1 := toFin_val (L + q.val) (by omega)
        have hv2 := toFin_val (L + (q.val + 1)) (by omega)
        have hne : (σ (toFin (L + q.val))).val ≠ (σ (toFin (L + (q.val + 1)))).val := by
          intro h
          have h' := congrArg Fin.val (σ.injective (Fin.ext h))
          omega
        dsimp only [pN]
        rw [ite_eq_right h0, ite_eq_right (show ¬ (q.val ≤ s) by omega), ite_eq_right (show ¬ (q.val + 1 = 0) by omega), ite_eq_right h1]
        constructor <;> omega

end forcing

section fi

variable {L s b : ℕ}

/-- **Full indecomposability.** `M` has no zero submatrix `X × Y` with `X, Y ≠ ∅` and
`|X| + |Y| = N`. -/
theorem fully_indecomposable (hL : 2 ≤ L) (hs : 1 ≤ s) (hb : 1 ≤ b)
    (X Y : Finset (Fin (L + s + b + 1))) (hX : X.Nonempty) (hY : Y.Nonempty)
    (hXY : X.card + Y.card = L + s + b + 1) :
    ∃ i ∈ X, ∃ j ∈ Y, M L s b i.val j.val := by
  by_contra hcon
  push Not at hcon
  by_cases hYC : ∃ j ∈ Y, ¬ (L ≤ j.val ∧ j.val < L + s)
  · obtain ⟨j, hjY, hjC⟩ := hYC
    -- every row of X is a bottom row
    have hXb : ∀ i ∈ X, L + s + 1 ≤ i.val := by
      intro i hi
      by_contra h
      apply hcon i hi j hjY
      unfold M
      rw [ite_eq_right hjC, ite_eq_left (by omega)]
      trivial
    have hmX : X.min' hX ∈ X := X.min'_mem hX
    have hm_le : ∀ i ∈ X, X.min' hX ≤ i := fun i hi => X.min'_le i hi
    have hmb := hXb _ hmX
    let m' : Fin (L + s + b + 1) := ⟨(X.min' hX).val - 1, by omega⟩
    have hm'X : m' ∉ X := by
      intro h
      have := hm_le m' h
      rw [Fin.le_def] at this
      simp only [m'] at this
      omega
    have hdisj : Disjoint (insert m' X) Y := by
      rw [Finset.disjoint_left]
      intro a ha haY
      rcases Finset.mem_insert.mp ha with rfl | haX
      · apply hcon _ hmX _ haY
        have hm'C : ¬ (L ≤ (X.min' hX).val - 1 ∧ (X.min' hX).val - 1 < L + s) := by omega
        unfold M
        simp only [m']
        rw [ite_eq_right hm'C, ite_eq_right (by omega)]
        left
        omega
      · apply hcon a haX a haY
        have hab := hXb a haX
        have haC : ¬ (L ≤ a.val ∧ a.val < L + s) := by omega
        unfold M
        rw [ite_eq_right haC, ite_eq_right (by omega)]
        right
        rfl
    have hu := Finset.card_union_of_disjoint hdisj
    have hle := Finset.card_le_univ (insert m' X ∪ Y)
    rw [Finset.card_insert_of_notMem hm'X] at hu
    simp only [Fintype.card_fin] at hle
    omega
  · push Not at hYC
    have hmxY : Y.max' hY ∈ Y := Y.max'_mem hY
    have hle_mx : ∀ j ∈ Y, j ≤ Y.max' hY := fun j hj => Y.le_max' j hj
    have hmxC := hYC _ hmxY
    let row2 : Fin (L + s + b + 1) → Fin (L + s + b + 1) :=
      fun j => ⟨(j.val - L + 2) % (L + s + b + 1), Nat.mod_lt _ (by omega)⟩
    have hrow2 : ∀ j ∈ Y, (row2 j).val = j.val - L + 2 := by
      intro j hj
      have := hYC j hj
      simp only [row2]
      exact Nat.mod_eq_of_lt (by omega)
    let top : Fin (L + s + b + 1) := ⟨(Y.max' hY).val - L + 3, by omega⟩
    have hW : Disjoint (insert top (Y.image row2)) X := by
      rw [Finset.disjoint_left]
      intro a ha haX
      rcases Finset.mem_insert.mp ha with rfl | ha'
      · apply hcon _ haX _ hmxY
        unfold M
        rw [ite_eq_left hmxC]
        simp only [top]
        split_ifs with h
        · simp
        · constructor <;> omega
      · obtain ⟨j, hjY, rfl⟩ := Finset.mem_image.mp ha'
        apply hcon (row2 j) haX j hjY
        have hjC := hYC j hjY
        unfold M
        rw [ite_eq_left hjC, hrow2 j hjY]
        split_ifs with h
        · left; rfl
        · constructor <;> omega
    have htopnot : top ∉ Y.image row2 := by
      intro h
      obtain ⟨j, hjY, hj⟩ := Finset.mem_image.mp h
      have h1 := hrow2 j hjY
      have h2 := hle_mx j hjY
      rw [hj] at h1
      simp only [top] at h1
      rw [Fin.le_def] at h2
      have := hYC j hjY
      omega
    have hinj : Set.InjOn row2 Y := by
      intro j1 hj1 j2 hj2 h
      have e1 := hrow2 j1 hj1
      have e2 := hrow2 j2 hj2
      have c1 := hYC j1 hj1
      have c2 := hYC j2 hj2
      rw [h] at e1
      exact Fin.ext (by omega)
    have hcardimg := Finset.card_image_of_injOn hinj
    have hu := Finset.card_union_of_disjoint hW
    rw [Finset.card_insert_of_notMem htopnot, hcardimg] at hu
    have hle := Finset.card_le_univ (insert top (Y.image row2) ∪ X)
    simp only [Fintype.card_fin] at hle
    omega

end fi

end BCG
