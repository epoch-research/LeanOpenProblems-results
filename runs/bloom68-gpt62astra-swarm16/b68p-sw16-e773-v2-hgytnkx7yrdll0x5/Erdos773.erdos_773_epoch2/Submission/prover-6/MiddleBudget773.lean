import Submission.MiddleInput773

/-! # One integer budget for the two-projection selector
A numerical handoff only: no pigeonhole, energy estimate, or BSG step. -/
namespace Erdos773.MiddleInput
noncomputable section

/-- Sufficient common budget. At atom cap `C = K₀²/N`, `μ = r⁻³`, `τ = r⁻¹⁶⁰`,
the non-divisor terms are just the ceilings of `K₀² r³` and `r¹⁶⁰`, and 1. -/
def graphBudget (N : ℕ) (μ C τ : ℝ) : ℕ :=
  max (4*(FrameLag.maxTau (2*N))^2) (max ⌈(N:ℝ)*C/μ⌉₊ (max 1 ⌈1/τ⌉₊))

theorem graphBudget_spec (N : ℕ) {μ C τ : ℝ} (hμ : 0 < μ) (hτ : 0 < τ) :
    let K := graphBudget N μ C τ
    0 < K ∧ 4*(FrameLag.maxTau (2*N))^2 ≤ K ∧ (N:ℝ)*C ≤ K*μ ∧ 1/(K:ℝ) ≤ τ := by
  let K := graphBudget N μ C τ
  have hcard : ⌈(N:ℝ)*C/μ⌉₊ ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
  have hlast : max 1 ⌈1/τ⌉₊ ≤ K := le_trans (le_max_right _ _) (le_max_right _ _)
  have hk : 0 < K := (le_max_left _ _).trans hlast
  have hkR : (0:ℝ) < K := by exact_mod_cast hk
  have ht : 1/τ ≤ (K:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hlast)
  refine ⟨hk,le_max_left _ _,(div_le_iff₀ hμ).mp ?_,(div_le_iff₀ hkR).mpr ?_⟩
  · exact (Nat.le_ceil _).trans (by exact_mod_cast hcard)
  · simpa only [mul_comm τ] using (div_le_iff₀ hτ).mp ht

/-- Exact evaluation in the f253 retained-mass/peak scales. -/
theorem graphBudget_f118 {N : ℕ} (hn : 0 < N) (K₀ r : ℝ) :
    graphBudget N (1/r^3) (K₀^2/N) (1/r^160) =
      max (4*(FrameLag.maxTau (2*N))^2) (max ⌈K₀^2*r^3⌉₊ (max 1 ⌈r^160⌉₊)) := by
  have hnR : (N:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have he : (N:ℝ)*(K₀^2/N)/(1/r^3) = K₀^2*r^3 := by rw [div_div_eq_mul_div, div_one]; field_simp
  rw [graphBudget,he]; simp

/-- For a previously chosen `K`, the only numerical conditions are the actual
mass-to-size, divisor and threshold inequalities. There is no loss of rows. -/
theorem graph_inputs_of_budget {R : Finset Triple} {N K : ℕ} {μ C τ : ℝ} {g h : ℤ → ℂ}
    {t : Triple → ℝ} (hC : 0 < C) (hs : (N:ℝ)*C ≤ K*μ) (hf : 4*(FrameLag.maxTau (2*N))^2 ≤ K)
    (ht : 1/(K:ℝ) ≤ τ) (hc : μ/C ≤ (R.card:ℝ))
    (h₁ : FiberCap R lagMinus (4*(FrameLag.maxTau (2*N))^2))
    (h₂ : FiberCap R lagPlus (4*(FrameLag.maxTau (2*N))^2)) (hits : Matched R N g h τ t) :
    N ≤ K*R.card ∧ FiberCap R lagMinus K ∧ FiberCap R lagPlus K ∧ Matched R N g h (1/(K:ℝ)) t := by
  refine ⟨?_,fun k => (h₁ k).trans hf,fun k => (h₂ k).trans hf,
    fun x hx => ⟨ht.trans (hits x hx).1,ht.trans (hits x hx).2⟩⟩
  have hle : (N:ℝ)*C ≤ ((K:ℝ)*R.card)*C := by
    rw [mul_assoc]; exact hs.trans (mul_le_mul_of_nonneg_left ((div_le_iff₀ hC).mp hc) (Nat.cast_nonneg K))
  exact_mod_cast (le_of_mul_le_mul_right hle hC)

theorem prepare_graph {R : Finset Triple} {N : ℕ} {g h : ℤ → ℂ} {τ μ C : ℝ} {freq : Triple → ℝ}
    (p : Triple → ℝ) (hn : 0 < N) (hμ : 0 < μ) (hτ : 0 < τ) (hC : 0 < C)
    (hrow : ∀ x ∈ R, Good x ∧ a x ≠ 0) (hg : ∀ x ∉ Bias.box N, g x = 0)
    (hh : ∀ x ∉ Bias.box N, h x = 0) (hm : μ ≤ ∑ x ∈ R, p x) (hc : ∀ x ∈ R, p x ≤ C)
    (hraw : Raw R N N g h τ freq) : let K := graphBudget N μ C τ
    0 < K ∧ N ≤ K*R.card ∧ FiberCap R lagMinus K ∧ FiberCap R lagPlus K ∧
      Matched R N g h (1/(K:ℝ)) (fun x => -freq x) := by
  obtain ⟨hk,hf,hs,ht⟩ := graphBudget_spec (C := C) N hμ hτ
  obtain ⟨hc',h₁,h₂,hits⟩ := prepare p hn hτ hC hrow hg hh hm hc hraw
  exact ⟨hk,graph_inputs_of_budget hC hs hf ht hc' h₁ h₂ hits⟩

end
end Erdos773.MiddleInput
