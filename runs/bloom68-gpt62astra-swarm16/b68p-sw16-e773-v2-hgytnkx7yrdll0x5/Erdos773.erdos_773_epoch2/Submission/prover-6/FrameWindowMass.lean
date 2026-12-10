import Submission.FrameWindow

/-! # Passing the shifted estimate through the outer row law

All weights are the original subprobabilities. A negligible zero-lag contribution
is discarded without renormalizing the law on the other lags.
-/
noncomputable section
namespace Erdos773.FrameWindow
open Finset

/-- Domination of the diagonal atom needs merely an upper bound on its count,
not a fourth moment of any word. This lemma includes the rectangular Cauchy
in the **short** row after the same-row shift Cauchy. -/
theorem lower_nonzero {ι : Type*} (U : Finset ι) (p : ι → ℝ) (test : ι → ℂ)
    (flat : ι → ℤ → ℂ) {H : ℕ} (hH : 0<H) {B Z δ : ℝ} (hB : 0<B) (hZ : 0 ≤ Z) (hδ : 0 ≤ δ)
    (hp : ∀ u ∈ U, 0 ≤ p u) (hsub : ∑ u ∈ U, p u ≤ 1)
    (hhit : δ ≤ ∑ u ∈ U, p u * ‖test u‖)
    (hrow : ∀ u ∈ U, ‖test u‖^2 ≤ B * ∑ h ∈ lags H, lagWeight H h * ‖flat u h‖)
    (hzero : ∀ u ∈ U, ‖flat u 0‖ ≤ Z) :
    δ^2 / B - Z/H ≤ ∑ u ∈ U, p u * ∑ h ∈ (lags H).erase 0, lagWeight H h * ‖flat u h‖ := by
  classical
  have hcs := sum_sq_le_sum_mul_sum_of_sq_le_mul U (r := fun u ↦ p u * ‖test u‖) hp
    (g := fun u ↦ p u * ‖test u‖^2) (fun u hu ↦ mul_nonneg (hp u hu) (sq_nonneg _))
    (fun _ _ ↦ le_of_eq (by ring))
  have hid : δ^2 ≤ ∑ u ∈ U, p u * ‖test u‖^2 := calc
    _ ≤ (∑ u ∈ U, p u * ‖test u‖)^2 := by gcongr
    _ ≤ _ := hcs.trans (mul_le_of_le_one_left (sum_nonneg fun u hu ↦ mul_nonneg (hp u hu) (sq_nonneg _)) hsub)
  have hr (u) (hu : u∈U) : ‖test u‖^2 ≤
      B * ((∑ h ∈ (lags H).erase 0, lagWeight H h * ‖flat u h‖) + Z/H) := by
    apply (hrow u hu).trans; gcongr
    rw [← (lags H).sum_erase_add (fun h ↦ lagWeight H h * ‖flat u h‖) (zero_mem_lags H)]
    gcongr; calc
      _ ≤ (1/(H:ℝ))*Z := mul_le_mul (lagWeight_le hH _) (hzero u hu) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hl : δ^2 ≤ B *((∑ u ∈ U, p u * ∑ h ∈ (lags H).erase 0, lagWeight H h * ‖flat u h‖) + Z/H) := by
    apply hid.trans; calc
      _ ≤ ∑ u ∈ U, p u * (B * ((∑ h ∈ (lags H).erase 0, lagWeight H h * ‖flat u h‖) + Z/H)) := by
        exact sum_le_sum fun u hu ↦ mul_le_mul_of_nonneg_left (hr u hu) (hp u hu)
      _ = B * ((∑ u ∈ U, p u * ∑ h ∈ (lags H).erase 0, lagWeight H h * ‖flat u h‖) +
          (∑ u ∈ U,p u) * (Z/H)) := by simp only [mul_add,mul_sum,sum_mul]; rw [← sum_add_distrib]; congr 1; ext1; ring
      _ ≤ _ := by gcongr; exact mul_le_of_le_one_left (by positivity) hsub
  linarith [(div_le_iff₀ hB).mpr (mul_comm B _ ▸ hl)]

/-- Subprobability of the nonzero lag law. -/
theorem lagWeight_nonzero_total {H : ℕ} (hH : 0 < H) : ∑ h ∈ (lags H).erase 0, lagWeight H h ≤ 1 := by
  rw [sum_erase_eq_sub (zero_mem_lags H),lagWeight_total hH]; linarith [lagWeight_nonneg H 0]

/-- `lower_nonzero` in the explicit two-coordinate original row measure. -/
theorem sum_mul_erase_eq {ι : Type*} (U : Finset ι) (p : ι → ℝ) (H : ℕ) (f : ι → ℤ → ℝ) :
    (∑ u ∈ U, p u * ∑ h ∈ (lags H).erase 0, lagWeight H h * f u h) =
    ∑ x ∈ U ×ˢ (lags H).erase 0, (p x.1 * lagWeight H x.2) * f x.1 x.2 := by
  rw [sum_product]; simp_rw [mul_sum, mul_assoc]

end Erdos773.FrameWindow
