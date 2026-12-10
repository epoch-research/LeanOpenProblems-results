import Submission.Proof.BrunDefs
import Mathlib.NumberTheory.Harmonic.Bounds

/-! # Budgets for a single Bonferroni cut

The errors have two different costs: a constant per *distinct denominator*,
and a harmonic cost for the relative errors. The gap in the model is an
elementary symmetric sum at a *single degree*.
-/

namespace Erdos970.Research.Brun.Edge
open Finset
noncomputable section

/-- A family of prime products up to `Q` costs at most `Q` absolute terms and
at most `harmonic Q` inverse-denominator mass, including the empty product. -/
theorem denom_budget {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) {F : Finset (Finset ℕ)}
    {Q : ℕ} (hsub : ∀ A ∈ F, A ⊆ s) (hQ : ∀ A ∈ F, denom A ≤ Q) :
    F.card ≤ Q ∧ (∑ A ∈ F, (denom A : ℝ)⁻¹) ≤ harmonic Q := by
  have hrec {A : Finset ℕ} (hA : A ∈ F) : (denom A).primeFactors = A :=
    Nat.primeFactors_prod fun p hp => hs p (hsub A hA hp)
  have hinj : Set.InjOn denom (↑F) := fun _ hA _ hB he =>
    (hrec hA).symm.trans ((congrArg Nat.primeFactors he).trans (hrec hB))
  have hI : F.image denom ⊆ Icc 1 Q := by
    intro n hn
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hn
    exact mem_Icc.mpr ⟨prod_pos fun p hp => (hs p (hsub A hA hp)).pos, hQ A hA⟩
  constructor
  · simpa [card_image_of_injOn hinj] using card_le_card hI
  · calc
      _ = ∑ n ∈ F.image denom, (n : ℝ)⁻¹ := (sum_image hinj).symm
      _ ≤ ∑ n ∈ Icc 1 Q, (n : ℝ)⁻¹ := sum_le_sum_of_subset_of_nonneg hI fun _ _ _ => by positivity
      _ = _ := by simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]

private def elem {α : Type*} (w : α → ℝ) (s : Finset α) (k : ℕ) : ℝ :=
  ∑ A ∈ s.powersetCard k, ∏ p ∈ A, w p

private theorem elem_insert {α : Type*} [DecidableEq α] (w : α → ℝ) {s : Finset α} {p : α}
    (hp : p ∉ s) (k : ℕ) : elem w (insert p s) (k+1) = elem w s (k+1) + w p * elem w s k := by
  have hmiss {n : ℕ} {A : Finset α} (hA : A ∈ s.powersetCard n) : p ∉ A :=
    fun h => hp ((mem_powersetCard.mp hA).1 h)
  have hd : Disjoint (s.powersetCard (k+1)) ((s.powersetCard k).image (insert p)) := by
    refine disjoint_left.mpr fun A hA hB => ?_
    obtain ⟨B, _, rfl⟩ := mem_image.mp hB
    exact hmiss hA (mem_insert_self ..)
  have hinj : Set.InjOn (fun A : Finset α => insert p A) ↑(s.powersetCard k) := by
    intro A hA B hB h
    simpa [hmiss hA, hmiss hB] using congrArg (fun C : Finset α => C.erase p) h
  simp only [elem, powersetCard_succ_insert hp, sum_union hd, sum_image hinj, mul_sum]
  exact congrArg (_ + ·) (sum_congr rfl fun A hA => prod_insert (hmiss hA))

/-- In the `k`th power of the first moment each squarefree monomial occurs
`k!` times. Induct on the variables using the first two terms of the binomial
lower bound; all the weights are nonnegative. -/
private theorem factorial_mul_elem_le {α : Type*} (w : α → ℝ) (s : Finset α) (k : ℕ)
    (hw : ∀ p ∈ s, 0 ≤ w p) :
    (k.factorial : ℝ) * elem w s k ≤ (∑ p ∈ s, w p) ^ k := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero => simp [elem]
    | succ k => simp [elem, show (∅ : Finset α).powersetCard (k+1) = ∅ by simp]
  | @insert p s hp ih =>
    have hw' : ∀ q ∈ s, 0 ≤ w q := fun q hq => hw q (mem_insert_of_mem hq)
    have hp₀ := hw p (mem_insert_self ..)
    have hS := sum_nonneg hw'
    cases k with
    | zero => simp [elem]
    | succ k =>
      rw [elem_insert w hp, sum_insert hp]
      calc
        _ = ((k+1).factorial : ℝ) * elem w s (k+1) +
            (((k+1 : ℕ) : ℝ) * w p) * ((k.factorial : ℝ) * elem w s k) := by
          rw [Nat.factorial_succ]; push_cast; ring
        _ ≤ (∑ q ∈ s, w q) ^ (k+1) + (((k+1 : ℕ) : ℝ) * w p) * (∑ q ∈ s, w q) ^ k :=
          add_le_add (ih (k+1) hw') (mul_le_mul_of_nonneg_left (ih k hw') (by positivity))
        _ ≤ _ := by
          simpa only [Nat.add_sub_cancel, add_comm (w p), mul_right_comm _ (w p)] using
            pow_add_mul_le_add_pow hS (show 0 ≤ 2 * (∑ q ∈ s, w q) + w p by positivity) (k+1)

/-- Single-degree reciprocal budget. No sum over omitted higher degrees and no
augmented Euler product enter this bound. -/
theorem degree_reciprocal_le (s : Finset ℕ) (k : ℕ) :
    (∑ A ∈ s.powersetCard k, (denom A : ℝ)⁻¹) ≤ (∑ p ∈ s, (p : ℝ)⁻¹) ^ k / k.factorial := by
  apply (le_div_iff₀ (Nat.cast_pos.mpr k.factorial_pos)).2
  simpa only [elem, denom, Nat.cast_prod, prod_inv_distrib, mul_comm (k.factorial : ℝ)] using
    factorial_mul_elem_le (fun p : ℕ => (p : ℝ)⁻¹) s k (fun _ _ => by positivity)

end
end Erdos970.Research.Brun.Edge
