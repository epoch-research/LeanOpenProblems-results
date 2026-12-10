import Submission.TriCRTEnergy

/-! Finite row-mass selection (on the original, possibly subprobability law), and
one good row's exact quantitative bin and top replacement. -/
namespace Erdos773.TriCRT
open Finset
open scoped BigOperators
noncomputable section

/-- Weighted large-row estimate before removing target or tail exceptions. -/
theorem mass_large {I : Type*} (S : Finset I) (p : I → ℝ) (T : I → ℂ) {ρ A : ℝ}
    (hp : ∀ i ∈ S, 0 ≤ p i) (hsub : ∑ i ∈ S, p i ≤ 1) (hρ : 0 ≤ ρ) (hA : 0 < A)
    (hT : ρ ≤ ∑ i ∈ S, p i * ‖T i‖) (hT₂ : ∑ i ∈ S, p i * ‖T i‖^2 ≤ A) :
    ρ^2/(4*A) ≤ ∑ i ∈ S with ρ/2 ≤ ‖T i‖, p i := by
  let E := S.filter (fun i => ρ/2 ≤ ‖T i‖)
  let V := S.filter (fun i => ¬ ρ/2 ≤ ‖T i‖)
  have hV : ∑ i ∈ V, p i*‖T i‖ ≤ ρ/2 := by
    calc
      _ ≤ ∑ i ∈ V, p i*(ρ/2) := sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
        (le_of_lt (lt_of_not_ge (mem_filter.mp hi).2)) (hp i (mem_filter.mp hi).1)
      _ = _ := (sum_mul ..).symm
      _ ≤ ρ/2 := mul_le_of_le_one_left (by positivity) ((sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun i hi _ => hp i hi)).trans hsub)
  have hE : ρ/2 ≤ ∑ i ∈ E, p i*‖T i‖ := by
    have H : ∑ i ∈ E, p i*‖T i‖ + ∑ i ∈ V, p i*‖T i‖ = ∑ i ∈ S, p i*‖T i‖ := sum_filter_add_sum_filter_not ..
    linarith
  have hc := E.sum_sq_le_sum_mul_sum_of_sq_le_mul (f := p) (g := fun i => p i*‖T i‖^2)
    (r := fun i => p i*‖T i‖) (fun i hi => hp i (mem_filter.mp hi).1)
    (fun i hi => mul_nonneg (hp i (mem_filter.mp hi).1) (sq_nonneg _)) (fun i _ => by ring_nf; rfl)
  have hU : ∑ i ∈ E, p i*‖T i‖^2 ≤ A := (sum_le_sum_of_subset_of_nonneg (filter_subset ..)
    (fun i hi _ => mul_nonneg (hp i hi) (sq_nonneg _))).trans hT₂
  have h := (pow_le_pow_left₀ (by positivity) hE 2).trans (hc.trans
    (mul_le_mul_of_nonneg_left hU (sum_nonneg fun i hi => hp i (mem_filter.mp hi).1)))
  apply (div_le_iff₀ (by positivity)).mpr; change _ ≤ (∑ i ∈ E, p i)*(4*A); linarith

/-- Remove an energy exception using an unconditional expectation. Iterate for the
target energy and each of the selected table tails; no reweighted tail theorem is needed. -/
theorem keep_mass {I : Type*} (S G : Finset I) (hG : G ⊆ S) (p E : I → ℝ) (hp : ∀ i ∈ S, 0 ≤ p i)
    (hE : ∀ i ∈ S, 0 ≤ E i) {u : ℝ} (hu : 0 < u) :
    (∑ i ∈ G, p i) - (∑ i ∈ S, p i*E i)/u ≤ ∑ i ∈ G with E i ≤ u, p i := by
  let V := G.filter fun i => ¬ E i ≤ u
  have h : (∑ i ∈ V,p i) * u ≤ ∑ i ∈ S, p i*E i := by
    rw [sum_mul]
    calc
      _ ≤ ∑ i ∈ V, p i*E i := sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
        (le_of_lt (lt_of_not_ge (mem_filter.mp hi).2)) (hp i (hG (mem_filter.mp hi).1))
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg ((filter_subset ..).trans hG) (fun i hi _ => mul_nonneg (hp i hi) (hE i hi))
  have ht := (le_div_iff₀ hu).mpr h
  have hh : (∑ i ∈ G with E i ≤ u, p i) + ∑ i ∈ V, p i = ∑ i ∈ G, p i := sum_filter_add_sum_filter_not ..
  linarith

/-- Literal selection powers from line 80. Here E₁,E₂,E₃ are the table amplitudes;
`select_grid` supplies the normalized trilinear bound on actual tables. -/
theorem exists_large_bin {I : Type*} [Fintype I] (C : I → ℂ) (a b c : I → ℝ)
    {R : ℝ} (hR : 2 ≤ R) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hc : ∀ i, 0 ≤ c i)
    (H : ∀ i, ‖C i‖ ≤ a i*b i*c i) (hC : 1/R ≤ ∑ i, ‖C i‖)
    (h₁ : (∑ i, (a i)^2) ≤ R^10) (h₂ : (∑ i, (b i)^2) ≤ R^10) (h₃ : (∑ i, (c i)^2) ≤ R^10) :
    ∃ i, 1/R^39 < ‖C i‖ := by
  have hp : 0 < R := by linarith
  have hR₂ : 3 < R^2 := by nlinarith [mul_self_le_mul_self (by norm_num : 0 ≤ (2:ℝ)) hR]
  rw [show 1/R^39 = (1/R^13)^3 by ring]
  apply exists_bin C a b c ha hb hc H _ (by positivity)
  simp only [sum_add_distrib]; apply lt_of_lt_of_le _ hC
  calc
    _ ≤ 1/R^13 * (3*R^10) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ < _ := by field_simp; nlinarith [mul_lt_mul_of_pos_left hR₂ (pow_pos hp 11)]

/-- Once the selected raw triangle has size at least R⁻⁴⁰, small tails yield the
nonzero all-head hypothesis used by `Row.common_peaks` and `PrimitiveFrame.radian_peaks`. -/
theorem Row.quant_top (W : Row) (A : ZMod W.s₁ → ℂ) (B : ZMod W.s₂ → ℂ) (C : ZMod W.s₃ → ℂ)
    {R τ : ℝ} (hR : 2 ≤ R) (hT : 1/R^40 ≤ ‖W.triangle A B C‖)
    (hA : l2 A ≤ R^5) (hB : l2 B ≤ R^5) (hC : l2 C ≤ R^5)
    (h₁ : l2 (A-top W.e₁ A τ) ≤ 1/R^53) (h₂ : l2 (B-top W.e₂ B τ) ≤ 1/R^53)
    (h₃ : l2 (C-top W.e₃ C τ) ≤ 1/R^53) : W.triangle (top W.e₁ A τ) (top W.e₂ B τ) (top W.e₃ C τ) ≠ 0 := by
  have hp : 0 < R := by linarith
  apply W.top_ne_of_tails
  calc
    _ ≤ 1/R^53*R^5*R^5 + R^5*(1/R^53)*R^5 + R^5*R^5*(1/R^53) := by
      gcongr <;> exact Real.sqrt_nonneg _
    _ < 1/R^40 := by
      have h : 3 < R^3 := by nlinarith [pow_le_pow_left₀ (by norm_num : 0 ≤ (2:ℝ)) hR 3]
      field_simp; nlinarith [mul_lt_mul_of_pos_left h (pow_pos hp 50)]
    _ ≤ _ := hT

end
end Erdos773.TriCRT
