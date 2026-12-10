import Submission.Proof.CyclicLibrary
import Submission.Proof.IntervalRows

/-! # Entropy bound for a family of binary masks -/

namespace Erdos138.FiberTransfer

open Finset Filter

/-- Encode a mask by its one-set for the finite Sauer--Shelah lemma. -/
def ones {k : ℕ} (m : Fin k → Fin 2) : Finset (Fin k) := univ.filter fun j ↦ m j = 1

private theorem ones_injective {k : ℕ} : Function.Injective (@ones k) := by
  intro m n h
  funext j
  have he : m j = 1 ↔ n j = 1 := by simpa [ones] using (congrArg (j ∈ ·) h).to_iff
  generalize hm : m j = a at he ⊢
  generalize hn : n j = b at he ⊢
  fin_cases a <;> fin_cases b <;> simp_all

/-- Binary entropy upper bound for a finite mask class of small VC dimension. -/
theorem mask_count {k : ℕ} {L : Finset (Fin k → Fin 2)} {α : ℝ}
    (hα : 0 < α) (hα' : α < 1/2) (hVC : ((L.image ones).vcDim : ℝ) ≤ α*k) :
    (L.card:ℝ) ≤ (Real.exp (Real.binEntropy α))^k := by
  let V := (L.image ones).vcDim
  let x := α/(1-α)
  have hx : 0 < x := div_pos hα (by linarith)
  have hx1 : x ≤ 1 := (div_le_one (by linarith : (0:ℝ)<1-α)).mpr (by linarith)
  have hVk : V ≤ k := by
    have := hVC.trans (mul_le_of_le_one_left (Nat.cast_nonneg k) (by linarith : α≤1))
    exact_mod_cast this
  have hS : L.card ≤ ∑ i ∈ Iic V, k.choose i := calc
    _ = (L.image ones).card := (card_image_of_injective _ ones_injective).symm
    _ ≤ ((L.image ones).shatterer).card := card_le_card_shatterer _
    _ ≤ _ := by simpa only [Fintype.card_fin] using (card_shatterer_le_sum_vcDim (𝒜:=L.image ones))
  have hC : (L.card:ℝ) ≤ ∑ i ∈ Iic V, (k.choose i : ℝ) := by exact_mod_cast hS
  have hs : x^(α*(k:ℝ))*(L.card:ℝ) ≤ (x+1)^k := calc
    _ ≤ x^(α*(k:ℝ))*(∑ i ∈ Iic V, (k.choose i : ℝ)) := mul_le_mul_of_nonneg_left hC (by positivity)
    _ = ∑ i ∈ Iic V, x^(α*(k:ℝ))*(k.choose i : ℝ) := mul_sum ..
    _ ≤ ∑ i ∈ Iic V, x^i*(k.choose i : ℝ) := by
      apply sum_le_sum; intro i hi
      have hile : (i:ℝ) ≤ (V:ℝ) := by exact_mod_cast mem_Iic.mp hi
      exact mul_le_mul_of_nonneg_right
        ((Real.rpow_le_rpow_of_exponent_ge hx hx1 (hile.trans hVC)).trans_eq (Real.rpow_natCast x i))
        (Nat.cast_nonneg _)
    _ ≤ ∑ i ∈ range (k+1), x^i*(k.choose i : ℝ) := sum_le_sum_of_subset_of_nonneg
      (fun _ hi ↦ mem_range.mpr (Nat.lt_succ_of_le ((mem_Iic.mp hi).trans hVk))) (fun _ _ _ ↦ by positivity)
    _ = _ := by rw [add_pow]; simp
  have hlog : Real.log ((x+1)/x^α) = Real.binEntropy α := by
    have hxadd : x+1 = (1-α)⁻¹ := by dsimp [x]; field_simp [show (1:ℝ)-α ≠ 0 by linarith]; ring
    rw [Real.log_div (by positivity) (by positivity),hxadd,Real.log_rpow hx]
    dsimp [x, Real.binEntropy]
    rw [Real.log_div hα.ne' (by linarith : (1:ℝ)-α ≠ 0),Real.log_inv, Real.log_inv]
    ring
  have heq := congrArg Real.exp hlog
  rw [Real.exp_log (by positivity)] at heq
  rw [← heq, div_pow, le_div_iff₀ (by positivity)]
  rw [Real.rpow_mul hx.le, Real.rpow_natCast, mul_comm] at hs; exact hs


end Erdos138.FiberTransfer
