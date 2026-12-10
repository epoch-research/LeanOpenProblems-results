import Submission.FlowDefs

namespace DSSCounter.Flow

open Matrix

private theorem path_header (n : ℕ) (w : Leaf n → ℤ) : haar n w (root n) = w := by
  cases n with
  | zero => rfl
  | succ n => exact updateRow_self (M := _) (i := Sum.inl (root n)) (b := w)

private theorem sum_children (n : ℕ) (c : Leaf (n + 1) → ℤ) :
    (∑ j, c j) = (∑ j : Leaf n, c (Sum.inl j)) + ∑ j : Leaf n, c (Sum.inr j) :=
  Fintype.sum_sum_type _

private theorem mulVec_children (n : ℕ) (w c : Leaf n ⊕ Leaf n → ℤ) :
    (haar (n + 1) w *ᵥ c : Leaf n ⊕ Leaf n → ℤ) =
      Function.update (Function.update (Sum.elim (haar n 1 *ᵥ (c ∘ Sum.inl))
        (haar n 1 *ᵥ (c ∘ Sum.inr))) (Sum.inr (root n))
          ((∑ j, c (Sum.inl j)) - ∑ j, c (Sum.inr j))) (Sum.inl (root n)) (w ⬝ᵥ c) := by
  let A := haar n 1
  let s : Leaf n ⊕ Leaf n → ℤ := Sum.elim (fun _ => 1) (fun _ => -1)
  change ((fromBlocks A 0 0 A).updateRow (Sum.inr (root n)) s).updateRow
    (Sum.inl (root n)) w *ᵥ c = _
  rw [updateRow_mulVec, updateRow_mulVec, fromBlocks_mulVec]
  simp only [zero_mulVec, add_zero, zero_add]
  have hs : s ⬝ᵥ c = (∑ j, c (Sum.inl j)) - ∑ j, c (Sum.inr j) := by
    rw [dotProduct, Fintype.sum_sum_type]
    simp only [s, Sum.elim_inl, Sum.elim_inr, one_mul, neg_one_mul,
      Finset.sum_neg_distrib, sub_eq_add_neg]
  rw [hs]

private theorem path_split (n : ℕ) (w c : Leaf (n + 1) → ℤ) :
    (haar (n + 1) w *ᵥ c) (Sum.inr (root n)) =
      (∑ j : Leaf n, c (Sum.inl j)) - ∑ j : Leaf n, c (Sum.inr j) := by
  have h := congrFun (mulVec_children n w c) (Sum.inr (root n))
  simp only [Function.update_of_ne Sum.inr_ne_inl, Function.update_self] at h
  exact h

private theorem path_left (n : ℕ) (w c : Leaf (n + 1) → ℤ) (i : Leaf n) (hi : i ≠ root n) :
    (haar (n + 1) w *ᵥ c) (Sum.inl i) = (haar n 1 *ᵥ (fun j => c (Sum.inl j))) i := by
  have h := congrFun (mulVec_children n w c) (Sum.inl i)
  rw [Function.update_of_ne ((Sum.inl_injective (β := Leaf n)).ne hi),
    Function.update_of_ne Sum.inl_ne_inr] at h
  exact h

private theorem path_right (n : ℕ) (w c : Leaf (n + 1) → ℤ) (i : Leaf n) (hi : i ≠ root n) :
    (haar (n + 1) w *ᵥ c) (Sum.inr i) = (haar n 1 *ᵥ (fun j => c (Sum.inr j))) i := by
  have h := congrFun (mulVec_children n w c) (Sum.inr i)
  rw [Function.update_of_ne Sum.inr_ne_inl,
    Function.update_of_ne ((Sum.inr_injective (α := Leaf n)).ne hi)] at h
  exact h

/-- A nonnegative total and a split of magnitude at most one imply that both
integer child totals are nonnegative. Iteration reaches every leaf. -/
private theorem nonneg_leaves (n : ℕ) (w c : Leaf n → ℤ)
    (hs : ∀ i, i ≠ root n → |(haar n w *ᵥ c) i| ≤ 1) (ht : 0 ≤ ∑ j, c j) :
    ∀ j, 0 ≤ c j := by
  induction n with
  | zero =>
    have he : (∑ j, c j) = c () := Fintype.sum_unique (ι := Unit) c
    rw [he] at ht
    intro j
    cases j
    exact ht
  | succ n ih =>
    rw [sum_children] at ht
    have hd := hs (Sum.inr (root n)) Sum.inr_ne_inl
    rw [path_split, abs_le] at hd
    have hl := ih 1 (fun j => c (Sum.inl j)) (fun i hi => by
      rw [← path_left n w c i hi]
      exact hs _ (Sum.inl_injective.ne hi)) (by omega)
    have hr := ih 1 (fun j => c (Sum.inr j)) (fun i hi => by
      rw [← path_right n w c i hi]
      exact hs _ Sum.inr_ne_inl) (by omega)
    intro j
    cases j with
    | inl i => exact hl i
    | inr i => exact hr i

/-- With positive costs, a nonnegative integer flow fitting in one unit of
header budget is either zero or a unit flow at a leaf of cost one. -/
private theorem single_of_budget {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w c : ι → ℤ) (hw : ∀ i, 1 ≤ w i) (hc : ∀ i, 0 ≤ c i) (hh : w ⬝ᵥ c ≤ 1) :
    c = 0 ∨ ∃ j, c = Pi.single j 1 ∧ w j = 1 := by
  have ht : ∑ i, c i ≤ 1 := le_trans (Finset.sum_le_sum (g := fun i => w i * c i)
    fun i _ => by simpa using mul_le_mul_of_nonneg_right (hw i) (hc i)) hh
  by_cases hz : ∀ i, c i = 0
  · exact Or.inl (funext hz)
  push Not at hz
  obtain ⟨j, hj⟩ := hz
  have hle : ∀ i ∈ Finset.univ, (Pi.single j 1 : ι → ℤ) i ≤ c i := by
    intro i _
    by_cases h : i = j
    · subst i
      rw [Pi.single_eq_same]
      have := hc j
      omega
    · simpa [Pi.single_eq_of_ne h] using hc i
  have hu : (∑ i, (Pi.single j 1 : ι → ℤ) i) = 1 := by simp [Pi.single_apply]
  have heq := (Finset.sum_eq_sum_iff_of_le hle).mp
    (le_antisymm (Finset.sum_le_sum hle) (by rwa [hu]))
  have hcj : c = Pi.single j 1 := funext fun i => (heq i (Finset.mem_univ i)).symm
  rw [hcj, dotProduct_single_one] at hh
  exact Or.inr ⟨j, hcj, le_antisymm hh (hw j)⟩

private theorem sum_column_update {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι κ ℤ) (k : ι) (r : κ → ℤ) (j : κ) :
    (∑ i, (A.updateRow k r) i j) = (∑ i, A i j) - A k j + r j := by
  calc
    _ = ∑ i, (A i j + if i = k then r j - A k j else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : i = k <;> simp [updateRow_apply, h]
    _ = _ := by rw [Finset.sum_add_distrib]; simp; ring

/-- A unit leaf flow contributes its cost at the header and its signed path
increments at the split rows (left `+1`, right `-1`). -/
theorem haar_column_sum (n : ℕ) (w : Leaf n → ℤ) (j : Leaf n) :
    (∑ i, haar n w i j) = w j + score n j := by
  induction n with
  | zero =>
    have h : (∑ i, haar 0 w i j) = w j := Fintype.sum_unique (ι := Unit) (fun _ => w j)
    exact h.trans (add_zero _).symm
  | succ n ih =>
    let A := haar n 1
    let B := fromBlocks A 0 0 A
    let s : Leaf n ⊕ Leaf n → ℤ := Sum.elim (fun _ => 1) (fun _ => -1)
    revert w j
    change ∀ (w : Leaf n ⊕ Leaf n → ℤ) (j : Leaf n ⊕ Leaf n),
      (∑ i : Leaf n ⊕ Leaf n, ((B.updateRow (Sum.inr (root n)) s).updateRow
        (Sum.inl (root n)) w) i j) = w j +
          Sum.elim (fun k => score n k + 1) (fun k => score n k - 1) j
    intro w j
    rw [sum_column_update, sum_column_update, updateRow_ne Sum.inl_ne_inr, Fintype.sum_sum_type]
    cases j <;> simp [B, A, s, path_header, ih] <;> ring

private theorem clearance_of_nonneg_total (D : ℤ) (n : ℕ) (c w : Leaf n → ℤ)
    (hw : ∀ i, w i = if D ≤ |1 + score n i| then 1 else 2)
    (hx : ∀ i, |(haar n w *ᵥ c) i| ≤ 1) (ht : 0 ≤ ∑ i, c i) :
    (haar n w *ᵥ c) = 0 ∨ D ≤ |∑ i, (haar n w *ᵥ c) i| := by
  have hc := nonneg_leaves n w c (fun i _ => hx i) ht
  have hwpos (i) : 1 ≤ w i := by rw [hw]; split <;> decide
  have hh := (abs_le.mp (hx (root n))).2
  change haar n w (root n) ⬝ᵥ c ≤ 1 at hh
  rw [path_header] at hh
  rcases single_of_budget w c hwpos hc hh with h | ⟨j, h, hj⟩
  · left
    simp [h]
  · right
    rw [h, mulVec_single_one]
    change D ≤ |∑ i, haar n w i j|
    rw [haar_column_sum, hj]
    by_contra hn
    simpa [hn, hj] using hw j

/-- A ternary Haar image is zero or its coordinate sum has magnitude at least `D`. -/
theorem haar_clearance (D : ℤ) (n : ℕ) (c : Leaf n → ℤ) (w : Leaf n → ℤ)
    (hw : ∀ i, w i = if D ≤ |1 + score n i| then 1 else 2)
    (hx : ∀ i, |((haar n w).mulVec c) i| ≤ 1) :
    ((haar n w).mulVec c) = 0 ∨ D ≤ |∑ i, ((haar n w).mulVec c) i| := by
  rcases le_total 0 (∑ i, c i) with ht | ht
  · exact clearance_of_nonneg_total D n c w hw hx ht
  · have hx' : ∀ i, |(haar n w *ᵥ (-c)) i| ≤ 1 := by simpa [mulVec_neg] using hx
    have ht' : 0 ≤ ∑ i, (-c) i := by simpa [Finset.sum_neg_distrib] using ht
    simpa [mulVec_neg, Finset.sum_neg_distrib] using clearance_of_nonneg_total D n (-c) w hw hx' ht'

end DSSCounter.Flow
