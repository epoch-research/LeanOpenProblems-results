import Submission.GoodReduction

/-! Change of homogeneous representative under a restricted projective lattice tuple. -/

namespace E101GoodReduction
open E101ArithmeticCut Finset
noncomputable section
variable {K Γ P ι V U : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    [Fintype ι] [Nonempty ι] [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]

def chartVal (w : Valuation K Γ) (B : Module.Basis ι K V) (x : V) : Γ :=
  capacity w (B.repr x)

theorem chartVal_attains (w : Valuation K Γ) (B : Module.Basis ι K V) (x : V) :
    ∃ i, chartVal w B x = w (B.repr x i) := by
  obtain ⟨i,_,hi⟩ := exists_mem_eq_sup' (s:=(Finset.univ : Finset ι)) univ_nonempty (fun i ↦ w (B.repr x i))
  exact ⟨i,hi⟩

theorem coord_le_chartVal (w : Valuation K Γ) (B : Module.Basis ι K V) (x : V) (i : ι) :
    w (B.repr x i) ≤ chartVal w B x := le_sup' (fun j ↦ w (B.repr x j)) (mem_univ i)

theorem chartVal_smul (w : Valuation K Γ) (B : Module.Basis ι K V) (x : V) (a : K) :
    chartVal w B (a • x) = w a * chartVal w B x := by
  obtain ⟨i,hi⟩ := chartVal_attains w B x
  obtain ⟨j,hj⟩ := chartVal_attains w B (a • x)
  apply le_antisymm
  · rw [hj]; simpa only [map_smul,Finsupp.smul_apply,smul_eq_mul,map_mul] using
      mul_le_mul_of_nonneg_left (coord_le_chartVal w B x j) (show 0 ≤ w a from zero_le)
  · rw [hi]; simpa only [map_smul,Finsupp.smul_apply,smul_eq_mul,map_mul] using
      coord_le_chartVal w B (a • x) i

@[simp] theorem chartVal_zero (w : Valuation K Γ) (B : Module.Basis ι K V) :
    chartVal w B 0 = 0 := by simp only [chartVal,map_zero,Finsupp.coe_zero,capacity,Pi.zero_apply,sup'_const]

theorem chartVal_ne_zero (w : Valuation K Γ) (B : Module.Basis ι K V) {x : V} (hx : x ≠ 0) :
    chartVal w B x ≠ 0 := by
  intro h
  apply hx; apply B.repr.injective; ext i
  simpa [h] using coord_le_chartVal w B x i

theorem chartVal_le_one_iff (w : Valuation K Γ) (B : Module.Basis ι K V) (x : V) :
    chartVal w B x ≤ 1 ↔ InLattice w B x := by
  refine ⟨fun h i ↦ (coord_le_chartVal w B x i).trans h,fun h ↦ ?_⟩
  obtain ⟨i,hi⟩ := chartVal_attains w B x
  exact hi ▸ h i

private theorem chartVal_le_of_test (w : Valuation K Γ) {B : Module.Basis ι K V} {C : Module.Basis ι K U}
    {x : V} {y : U} (hy : y ≠ 0)
    (h : ∀ s : K, InLattice w C (s • y) → InLattice w B (s • x)) :
    chartVal w B x ≤ chartVal w C y := by
  obtain ⟨i,hi⟩ := chartVal_attains w C y
  have n := chartVal_ne_zero w C hy
  have hn : w (C.repr y i) ≠ 0 := hi ▸ n
  have H := (chartVal_le_one_iff w B _).mpr (h ((C.repr y i)⁻¹) ((chartVal_le_one_iff w C _).mp (by
    rw [chartVal_smul,hi,map_inv₀,inv_mul_cancel₀ hn])))
  rw [chartVal_smul,map_inv₀] at H
  have := mul_le_mul_of_nonneg_left H (show 0 ≤ w (C.repr y i) from zero_le)
  simpa only [hi,←mul_assoc,mul_inv_cancel₀ hn,one_mul,mul_one] using this

theorem same_norm {w : Valuation K Γ} {B C : Module.Basis ι K V} (h : Same w B C) :
    ∃ u : Kˣ, ∀ x, chartVal w C ((u:K) • x) = chartVal w B x := by
  obtain ⟨u,hu⟩ := h
  use u; intro x
  by_cases hx : x = 0
  · simp [hx]
  have hn : (u:K) • x ≠ 0 := smul_ne_zero u.ne_zero hx
  have hcomm (s : K) : (u:K) • (s • x) = s • ((u:K) • x) := smul_comm _ _ _
  apply le_antisymm
  · apply chartVal_le_of_test w hx
    intro s hs; rw [←hcomm]; exact (hu _).mp hs
  · apply chartVal_le_of_test w hn
    intro s hs; rw [←hcomm] at hs; exact (hu _).mpr hs

end
end E101GoodReduction
