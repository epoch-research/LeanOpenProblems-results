import Submission.Levels
import Submission.PSDSingle
import Submission.LogCutoff
/-! Logarithmic off-diagonal budget. -/
namespace Erdos126
theorem prime_mass_budget (B : Finset ℕ) {p M : ℕ} (hp : p.Prime) (hM : 0 < M)
    (hB : ∀ a ∈ B, 0 < a) (hbound : ∀ a ∈ B, ∀ b ∈ B, nsum a b ≤ M) :
    -(B.card : ℝ) * Real.log M ≤ ∑ i ∈ B.offDiag, kern p i.1 i.2 := by
  let K (j : ℕ) (i : ℕ × ℕ) : ℝ :=
    (if levelKey p (j+1) i.1 = levelKey p (j+1) i.2 then 1 else 0) -
    (if levelKey p (j+1) i.1 = levelFlip p (j+1) (levelKey p (j+1) i.2) then 1 else 0)
  let T := Finset.range (Nat.log p M)
  have hver (j : ℕ) : -(B.card : ℝ) ≤ ∑ i ∈ B.offDiag, K j i :=
    single_level_deficit B (levelKey p (j+1)) (levelFlip p (j+1)) (levelFlip_involutive p (j+1))
  have hlevels : (T.card : ℝ) * -(B.card : ℝ) ≤ ∑ j ∈ T, ∑ i ∈ B.offDiag, K j i := by
    simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum (fun j (_ : j ∈ T) => hver j)
  have hcut := cutoff_weight_le hp hM
  have hcard : T.card = Nat.log p M := Finset.card_range _
  calc
    -(B.card : ℝ) * Real.log M ≤ -(B.card : ℝ) * ((T.card : ℝ) * Real.log p) := by
      rw [hcard]; exact mul_le_mul_of_nonpos_left hcut (neg_nonpos.mpr (Nat.cast_nonneg _))
    _ = (T.card * -(B.card : ℝ)) * Real.log p := by ring
    _ ≤ (∑ j ∈ T, ∑ i ∈ B.offDiag, K j i) * Real.log p :=
      mul_le_mul_of_nonneg_right hlevels (Real.log_nonneg (by exact_mod_cast hp.one_le))
    _ = ∑ i ∈ B.offDiag, kern p i.1 i.2 := by
      rw [Finset.sum_comm, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      obtain ⟨ha, hb, hab⟩ := Finset.mem_offDiag.mp hi
      exact (kern_eq_levels hp (hB _ ha) (hB _ hb) hab (hbound _ ha _ hb)).symm
end Erdos126
