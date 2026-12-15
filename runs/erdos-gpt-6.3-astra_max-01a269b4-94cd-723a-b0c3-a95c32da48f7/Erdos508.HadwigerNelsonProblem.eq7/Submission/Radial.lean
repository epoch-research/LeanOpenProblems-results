import Submission.Boundary
import Submission.Correlation

/-! # Compact space of radial states, and its extreme boundary -/

namespace Erdos508.Average.Radial
open Set Filter Topology Finset
noncomputable section

variable {c : ℂ → ℝ}

lemma even (h : Radial c) (x : ℂ) : c (-x) = c x := by
  simpa using h.rot (-1) x

lemma abs_le (h : Radial c) (x : ℂ) : |c x| ≤ 1 := by
  have m (a : ℝ) := h.pd (fun b : Bool => if b then 0 else x)
    (fun b => if b then 1 else a)
  have m1 := m 1
  have m2 := m (-1)
  simp [h.one,h.even] at m1 m2
  exact _root_.abs_le.mpr ⟨by linarith,by linarith⟩

def states := {c : ℂ → ℝ | Radial c}

theorem closed : IsClosed states := by
  have d : states = {c : ℂ → ℝ | c 0 = 1 ∧ (∀ (u : Circle) (x : ℂ), c (u * x) = c x) ∧
      ∀ (β : Type) (_ : Fintype β) (x : β → ℂ) (a : β → ℝ),
      0 ≤ ∑ i, ∑ j, a i * a j * c (x j - x i)} := by
    ext f
    exact ⟨fun h => ⟨h.one,h.rot,fun β inst => h.pd⟩,fun h => ⟨h.1,h.2.1,@h.2.2⟩⟩
  rw [d,ofPred_and,ofPred_and]
  refine IsClosed.inter (isClosed_eq (continuous_apply _) continuous_const) (IsClosed.inter ?_ ?_)
  · simp only [ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply _) (continuous_apply _)
  · simp only [ofPred_forall]
    refine isClosed_iInter fun β => isClosed_iInter fun inst => isClosed_iInter fun x =>
      isClosed_iInter fun a => isClosed_le continuous_const ?_
    fun_prop

theorem compact : IsCompact states := by
  refine (isCompact_pi_infinite (s := fun _ : ℂ => Icc (-1:ℝ) 1) (fun _ => isCompact_Icc)).of_isClosed_subset closed ?_
  intro f hf x
  exact _root_.abs_le.mp (hf.abs_le x)

theorem convex : Convex ℝ states := by
  intro f hf g hg a b ha hb e
  change Radial f at hf
  change Radial g at hg
  constructor
  · simpa [hf.one,hg.one]
  · intro u x
    simp only [Pi.add_apply,Pi.smul_apply,hf.rot,hg.rot]
  · intro β inst x s
    have u := add_nonneg (mul_nonneg ha (hf.pd x s)) (mul_nonneg hb (hg.pd x s))
    apply le_of_le_of_eq u
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- Pointwise regularity transfers from the extreme radial states. -/
theorem continuousAt_of_extremes {z : ℂ}
    (he : ∀ f ∈ extremePoints ℝ states, ContinuousAt f z) (h : Radial c) :
    ContinuousAt c z := by
  apply tendsto_iff_seq_tendsto.mpr
  intro x hx
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let g (n : ℕ) (f : ℂ → ℝ) := ‖f (x n) - f z‖
  apply Boundary.tendsto_zero (B := 2) compact h g
  · intro n
    unfold g
    fun_prop
  · intro n f _ u _ a b ha hb _ _
    simp only [g,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rw [add_sub_add_comm,← mul_sub,← mul_sub]
    simpa only [norm_mul,Real.norm_of_nonneg ha.le,Real.norm_of_nonneg hb.le] using
      norm_add_le (a * (f (x n) - f z)) (b * (u (x n) - u z))
  · intro n f hf
    change Radial f at hf
    refine ⟨norm_nonneg _,le_trans (norm_sub_le _ _) ?_⟩
    simp only [Real.norm_eq_abs]
    linarith [hf.abs_le (x n), hf.abs_le z]
  · intro f hf
    exact tendsto_iff_norm_sub_tendsto_zero.mp ((he f hf).tendsto.comp hx)

end
end Erdos508.Average.Radial
