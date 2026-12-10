import Submission.E101.Topology.RadialTransport
import Submission.E101.Process.CoreMoment
import Submission.E101.Stationary.StableMeasurable

/-! # A compactly supported test of a whole wire's scalar evaluation

Compactify the *one-dimensional* space of representatives. For evaluation
coefficient zero the test is identically zero, even at both infinities.
For nonzero coefficient use the homeomorphic radial change of scale. -/
namespace E101.Model.Normalize
open Process Stationary Radial MeasureTheory Set Filter
open scoped Classical ENNReal
noncomputable section

private def clip (y : ℝ) := min 1 (max 0 y)
private theorem clip_mem (y : ℝ) : clip y ∈ Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left ..),min_le_left ..⟩
private theorem clip_one {y : ℝ} (h : 1 ≤ y) : clip y = 1 := min_eq_left (h.trans (le_max_right ..))

/-- Flat on the requested annulus; zero on neighborhoods of both ends of
that annulus in the radial chart. -/
def bump (M : ℕ) (x : Fiber ℝ) : ℝ := min (clip (2*(M+1)*|x.val|-1)) (clip (2*(M+1)*height x-1))

theorem continuous_bump (M : ℕ) : Continuous (bump M) := by unfold bump clip; fun_prop

theorem bump_mem (M : ℕ) (x : Fiber ℝ) : bump M x ∈ Icc (0:ℝ) 1 :=
  ⟨le_min (clip_mem _).1 (clip_mem _).1,(min_le_left ..).trans (clip_mem _).2⟩

@[simp] theorem bump_origin (M : ℕ) : bump M (finite (0:ℝ)) = 0 := by simp [bump,clip,height]
@[simp] theorem bump_boundary (M : ℕ) (e : Direction ℝ) : bump M (boundary e) = 0 := by
  simp only [bump,height_boundary,mul_zero,zero_sub,clip,max_eq_left (by norm_num : (-1:ℝ) ≤ 0),min_eq_right zero_le_one]
  exact min_eq_right (clip_mem _).1

theorem bump_one {M : ℕ} {t : ℝ} (h : |t| ∈ Icc (1/(M:ℝ)) M) (hm : 0 < M) : bump M (finite t) = 1 := by
  have hpos : 0 < (M:ℝ) := by exact_mod_cast hm
  have hlo := (div_le_iff₀ hpos).mp h.1
  have hd : 0 < 1 + |t| := by positivity
  have hval : |(finite t).val| = |t| / (1 + |t|) := by simp [abs_mul,abs_of_pos (inv_pos.mpr hd),div_eq_inv_mul]
  rw [bump,hval,height_finite,Real.norm_eq_abs,clip_one,clip_one,min_self]
  · rw [← div_eq_mul_inv,le_sub_iff_add_le,le_div_iff₀ hd]; linarith [h.2]
  · rw [← mul_div_assoc,le_sub_iff_add_le,le_div_iff₀ hd]; nlinarith

/-- The finite-chart test is genuinely compactly supported away from zero,
not just small at infinity. -/
def psi (M : ℕ) : C(ℝ,ℝ) := ⟨fun t => bump M (finite t), (continuous_bump M).comp continuous_finite⟩

theorem psi_support (M : ℕ) : tsupport (psi M) ⊆ {t : ℝ | |t| ∈ Icc (1/(2*(M+1 : ℝ))) (2*(M+1 : ℝ))} := by
  apply (isClosed_Icc.preimage continuous_abs).closure_subset_iff.mpr
  intro t ht
  let K := 2*(M+1 : ℝ)
  have hk : 0 < K := by dsimp [K]; positivity
  have hd : 0 < 1 + |t| := by positivity
  have hv : |(finite t).val| = |t| / (1 + |t|) := by simp [abs_mul,abs_of_pos (inv_pos.mpr hd),div_eq_inv_mul]
  have nz : bump M (finite t) ≠ 0 := ht
  have p := lt_of_le_of_ne (bump_mem M (finite t)).1 nz.symm
  have cp {a : ℝ} (h : 0 < clip a) : 0 < a := by
    by_contra! ha; simp [clip,max_eq_left ha] at h
  obtain ⟨a,b⟩ := lt_min_iff.mp p
  have lo : 1 < K*(|t|/(1+|t|)) := by simpa only [← hv,sub_pos,K] using cp a
  have hi : 1 < K*(1+|t|)⁻¹ := by simpa only [height_finite,Real.norm_eq_abs,sub_pos,K] using cp b
  rw [← mul_div_assoc,lt_div_iff₀ hd] at lo
  rw [← div_eq_mul_inv,lt_div_iff₀ hd] at hi
  exact ⟨(div_le_iff₀ hk).mpr (by linarith [abs_nonneg t]),by linarith⟩

theorem psi_hasCompactSupport (M : ℕ) : HasCompactSupport (psi M) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(2*(M+1 : ℝ))) (b := 2*(M+1 : ℝ)))
  exact fun t ht => abs_le.mp (psi_support M (subset_closure ht)).2

private def dilate (a : ℝ) (ha : a ≠ 0) : ℝ ≃ₗ[ℝ] ℝ := LinearEquiv.smulOfUnit (Units.mk0 a ha)

/-- Unlike an evaluation compactified in a higher rank fiber this has no
indeterminate directions of escape. No continuity in the base is asserted. -/
def weight (M : ℕ) (a : ℝ) : C(Fiber ℝ, ℝ) := if ha : a = 0 then 0 else
  (⟨bump M,continuous_bump M⟩ : C(Fiber ℝ,ℝ)).comp (transport (dilate a ha))

@[simp] theorem weight_finite (M : ℕ) (a t : ℝ) : weight M a (finite t) = bump M (finite (a*t)) := by
  by_cases ha : a = 0 <;> simp [weight,ha]; rfl

@[simp] theorem weight_boundary (M : ℕ) (a : ℝ) (e : Direction ℝ) : weight M a (boundary e) = 0 := by
  by_cases ha : a = 0 <;> simp [weight,ha]

theorem weight_mem (M : ℕ) (a : ℝ) (x : Fiber ℝ) : weight M a x ∈ Icc (0:ℝ) 1 := by
  rcases finite_or_boundary x with ⟨t,rfl⟩ | ⟨e,rfl⟩
  · rw [weight_finite]; exact bump_mem ..
  · simp

theorem measurable_weight (M : ℕ) (x : Fiber ℝ) : Measurable fun a => weight M a x := by
  rcases finite_or_boundary x with ⟨t,rfl⟩ | ⟨e,rfl⟩
  · simp only [weight_finite]; exact ((continuous_bump M).comp (continuous_finite.comp (continuous_id.mul continuous_const))).measurable
  · simp only [weight_boundary]; exact measurable_const

end
end E101.Model.Normalize
