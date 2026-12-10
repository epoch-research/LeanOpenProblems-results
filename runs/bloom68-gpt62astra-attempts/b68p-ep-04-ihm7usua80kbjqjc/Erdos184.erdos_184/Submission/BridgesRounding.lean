import Submission.BridgesEdges

/-! Simultaneous thinning of incidence rows. We sign columns by squared
Euclidean discrepancy, then keep the larger side of each of three splits. -/

namespace EG.BridgeConstruction
open Finset
variable {I V : Type*}

private noncomputable def row (w : I → V → ℝ) (i : I) (A : Finset V) := ∑ v ∈ A, w i v

private noncomputable def energy (Q : Finset I) (w : I → V → ℝ) (A B : Finset V) :=
  ∑ i ∈ Q, (row w i A - row w i B)^2

open Classical in
private theorem signing (Q : Finset I) (w : I → V → ℝ) (X : Finset V) :
    ∃ A B : Finset V, Disjoint A B ∧ A ∪ B = X ∧
      energy Q w A B ≤ ∑ v ∈ X, ∑ i ∈ Q, (w i v)^2 := by
  classical
  induction X using Finset.induction_on with
  | empty => exact ⟨∅, ∅, by simp, by simp, by simp [energy, row]⟩
  | insert a X hax ih =>
    obtain ⟨A, B, hd, hu, he⟩ := ih
    have ha : a ∉ A := fun h => hax (hu ▸ mem_union_left B h)
    have hb : a ∉ B := fun h => hax (hu ▸ mem_union_right A h)
    have avg : energy Q w (insert a A) B + energy Q w A (insert a B) =
        2 * (energy Q w A B + ∑ i ∈ Q, (w i a)^2) := by
      unfold energy
      rw [← sum_add_distrib, ← sum_add_distrib, mul_sum]
      apply sum_congr rfl
      intro i _
      simp only [row, sum_insert ha, sum_insert hb]; ring
    rw [sum_insert hax]
    by_cases h : energy Q w (insert a A) B ≤ (∑ i ∈ Q, (w i a)^2) + ∑ v ∈ X, ∑ i ∈ Q, (w i v)^2
    · exact ⟨insert a A, B, disjoint_insert_left.mpr ⟨hb, hd⟩, by rw [insert_union, hu], h⟩
    · exact ⟨A, insert a B, disjoint_insert_right.mpr ⟨ha, hd⟩,
        by rw [union_insert, hu], by linarith only [avg, he, not_le.mp h]⟩

private theorem keep_half (Q : Finset I) (w : I → V → ℝ) (X : Finset V)
    (hbudget : (∑ v ∈ X, ∑ i ∈ Q, (w i v)^2) ≤ (1/4 : ℝ)^2) :
    ∃ A ⊆ X, X.card ≤ 2*A.card ∧ ∀ i ∈ Q, 2 * row w i A ≤ row w i X + 1/4 := by
  classical
  obtain ⟨A, B, hd, hu, he⟩ := signing Q w X
  have diff (i : I) (hi : i ∈ Q) : -(1/4) ≤ row w i A - row w i B ∧
      row w i A - row w i B ≤ 1/4 := by
    apply abs_le_of_sq_le_sq' _ (by norm_num)
    exact (single_le_sum (fun j (_ : j ∈ Q) => sq_nonneg (row w j A - row w j B)) hi).trans (he.trans hbudget)
  have total (i : I) : row w i X = row w i A + row w i B := by rw [← hu]; exact sum_union hd
  have hc : X.card = A.card + B.card := by rw [← hu, card_union_of_disjoint hd]
  by_cases h : B.card ≤ A.card
  · exact ⟨A, hu ▸ subset_union_left, by omega, fun i hi => by linarith only [(diff i hi).2, total i]⟩
  · exact ⟨B, hu ▸ subset_union_right, by omega, fun i hi => by linarith only [(diff i hi).1, total i]⟩

private theorem keep_eighth (Q : Finset I) (w : I → V → ℝ) (X : Finset V)
    (hbudget : (∑ v ∈ X, ∑ i ∈ Q, (w i v)^2) ≤ (1/4 : ℝ)^2)
    (hrows : ∀ i ∈ Q, row w i X ≤ 2) :
    ∃ A ⊆ X, X.card ≤ 8*A.card ∧ ∀ i ∈ Q, row w i A ≤ 1/2 := by
  have small (Y : Finset V) (hY : Y ⊆ X) : (∑ v ∈ Y, ∑ i ∈ Q, (w i v)^2) ≤ (1/4 : ℝ)^2 :=
    (sum_le_sum_of_subset_of_nonneg hY (fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _)).trans hbudget
  obtain ⟨A, hA, hcA, hrA⟩ := keep_half Q w X hbudget
  obtain ⟨B, hB, hcB, hrB⟩ := keep_half Q w A (small A hA)
  obtain ⟨C, hC, hcC, hrC⟩ := keep_half Q w B (small B (hB.trans hA))
  exact ⟨C, (hC.trans hB).trans hA, by omega, fun i hi => by
    linarith only [hrA i hi, hrB i hi, hrC i hi, hrows i hi]⟩

/-- After normalizing row `i` by its own edge count, its mass is at most 2
and its largest entry is at most `L/D`. The squared column budget therefore
fits all the rows simultaneously. -/
theorem thin_rows (Q : Finset I) (H : I → Finset (Sym2 V)) (X : Finset V) {L D : ℕ}
    (hD : 0 < D) (hbudget : 32*Q.card*L ≤ D) (hlarge : ∀ i ∈ Q, D ≤ (H i).card)
    (hdeg : ∀ i ∈ Q, ∀ v, inc (H i) v ≤ L) :
    ∃ A ⊆ X, X.card ≤ 8*A.card ∧ ∀ i ∈ Q, 2 * (∑ v ∈ A, inc (H i) v) ≤ (H i).card := by
  let w (i : I) (v : V) : ℝ := (inc (H i) v : ℝ) / (H i).card
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hm (i : I) (hi : i ∈ Q) : (0 : ℝ) < (H i).card := by exact_mod_cast hD.trans_le (hlarge i hi)
  have roweq (i : I) (Y : Finset V) : row w i Y = ((∑ v ∈ Y, inc (H i) v : ℕ) : ℝ) / (H i).card := by
    simp only [row, w, Nat.cast_sum, sum_div]
  have hrows (i : I) (hi : i ∈ Q) : row w i X ≤ 2 := by
    rw [roweq]; apply (div_le_iff₀ (hm i hi)).mpr; exact_mod_cast sum_inc_le (H i) X
  have hrow (i : I) (hi : i ∈ Q) : (∑ v ∈ X, (w i v)^2) ≤ 2*((L : ℝ)/D) := calc
    _ ≤ ∑ v ∈ X, w i v * ((L : ℝ)/D) := by
      apply sum_le_sum
      intro v _
      rw [pow_two]; apply mul_le_mul_of_nonneg_left _ (by dsimp [w]; positivity)
      exact div_le_div₀ (by positivity) (by exact_mod_cast hdeg i hi v) hD' (by exact_mod_cast hlarge i hi)
    _ = row w i X * ((L : ℝ)/D) := (sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (hrows i hi) (by positivity)
  have hs : (∑ v ∈ X, ∑ i ∈ Q, (w i v)^2) ≤ (1/4 : ℝ)^2 := calc
    _ = ∑ i ∈ Q, ∑ v ∈ X, (w i v)^2 := sum_comm
    _ ≤ ∑ _i ∈ Q, 2*((L : ℝ)/D) := sum_le_sum hrow
    _ = ((Q.card : ℝ)*2*L)/D := by rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ _ := by
      apply (div_le_iff₀ hD').mpr
      have hn : 32*(Q.card : ℝ)*L ≤ D := by exact_mod_cast hbudget
      linarith only [hn]
  obtain ⟨A, ha, hc, hr⟩ := keep_eighth Q w X hs hrows
  refine ⟨A, ha, hc, fun i hi => ?_⟩
  have h := hr i hi
  rw [roweq, div_le_iff₀ (hm i hi)] at h
  exact_mod_cast (show 2 * ((∑ v ∈ A, inc (H i) v : ℕ) : ℝ) ≤ (H i).card by linarith only [h])

end EG.BridgeConstruction
