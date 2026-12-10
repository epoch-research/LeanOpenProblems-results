import Submission.E101.Model.RefitGrid

/-! # Least dyadic majority radius of one frozen coefficient

The set of exponents is bounded below even if the chart is arbitrarily ill
conditioned: in this *finite* crop every transported gauge is closed and the
transport of the outside vector is not in it. Nothing is selected in the base
measure space in this argument.
-/
namespace E101.Model.Refit
open Process Stationary Scenery MeasureTheory Set Filter Metric E101.Bundle
open scoped Topology
noncomputable section
variable {Ω E : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] [AddCommGroup E] [Module ℝ E]
  {r : ℕ} (F : ProfileFrame Ω r) (z : Ω) (u : Coeff r) (J : E →ₗ[ℝ] Coeff r)

def Fits (N : ℕ) (s : ℝ) (B : E) : Prop :=
  3/4 < area.real {q | ‖F.T (root N q) z (u - J B)‖ < s}

structure Choice (N : ℕ) where
  exponent : ℤ
  poly : E
  fits : Fits F z u J N (2 ^ exponent) poly
  least : ∀ k B, Fits F z u J N (2 ^ k) B → exponent ≤ k

/-- Exact existence, not an infimum which might be zero or fail to fit. -/
theorem exists_choice {N : ℕ} (hN : 0 < N) (hu : u ∉ LinearMap.range J) : Nonempty (Choice F z u J N) := by
  let L := Ico (0:ℤ) N ×ˢ Ico (0:ℤ) N
  have fin : L.Finite := (Set.finite_Ico _ _).prod (Set.finite_Ico _ _)
  let V (g : Cell) := LinearMap.range ((F.T g z).toLinearMap.comp J)
  let d (g : Cell) := infDist (F.T g z u) (V g)
  have pos g : 0 < d g := by
    apply ((V g).closed_of_finiteDimensional.notMem_iff_infDist_pos ⟨_,(V g).zero_mem⟩).mp
    rintro ⟨B,h⟩; exact hu ⟨B,(F.T g z).injective h⟩
  have gap g B : d g ≤ ‖F.T g z (u-J B)‖ := by
    simpa only [map_sub,← dist_eq_norm] using
      (infDist_le_dist_of_mem (x := F.T g z u) (show F.T g z (J B) ∈ V g from ⟨B,rfl⟩))
  have small : ∀ᶠ n : ℕ in atTop, ∀ g ∈ L, ((2:ℝ)⁻¹)^n < d g := fin.eventually_all.mpr fun g _ =>
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).eventually_lt_const (pos g)
  obtain ⟨a,ha⟩ := small.exists
  have large : ∀ᶠ n : ℕ in atTop, ∀ g ∈ L, ‖F.T g z u‖ < (2:ℝ)^n := fin.eventually_all.mpr fun g _ =>
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).eventually_gt_atTop _
  obtain ⟨b,hb⟩ := large.exists
  let p (k : ℤ) := ∃ B, Fits F z u J N (2^k) B
  have low : ∀ k, p k → -(a:ℤ) ≤ k := by
    rintro k ⟨B,hB⟩; by_contra! lt
    have ek : (2:ℝ)^k ≤ ((2:ℝ)⁻¹)^a := by simpa using zpow_le_zpow_right₀ (a := (2:ℝ)) (by norm_num) lt.le
    have he : {q | ‖F.T (root N q) z (u-J B)‖ < 2^k} =ᵐ[area] (∅ : Set Plane) := by
      filter_upwards [ae_unit] with q hq
      apply propext; change (_ < _) ↔ False; rw [iff_false,not_lt]
      exact ek.trans ((ha _ (root_bounds hN hq)).le.trans (gap _ _))
    have hz := measureReal_congr he; simp only [measureReal_empty] at hz
    unfold Fits at hB; linarith
  have yes : p b := by
    refine ⟨0,?_⟩; unfold Fits; simp only [map_zero,sub_zero,zpow_natCast]
    have he : {q | ‖F.T (root N q) z u‖ < (2:ℝ)^b} =ᵐ[area] univ := by
      filter_upwards [ae_unit] with q hq; exact propext (iff_true_intro (hb _ (root_bounds hN hq)))
    rw [measureReal_congr he]; norm_num
  obtain ⟨k,⟨B,h⟩,h'⟩ := Int.exists_least_of_bdd (P := p) ⟨_,low⟩ ⟨_,yes⟩
  exact ⟨⟨k,B,h,fun j A hj => h' _ ⟨A,hj⟩⟩⟩

variable {F z u J} {N : ℕ}
namespace Choice

def radius (c : Choice F z u J N) : ℝ := 2^c.exponent

theorem pos (c : Choice F z u J N) : 0 < c.radius := by unfold radius; positivity

theorem not_half (c : Choice F z u J N) (B : E) : ¬ Fits F z u J N (c.radius/2) B := by
  intro h
  have hh := c.least (c.exponent-1) B (by simpa [radius,zpow_sub₀] using h)
  omega

/-- Seed the actual-crossing sampler with this coefficient (not one choice per cell). -/
def coeff (c : Choice F z u J N) : Coeff r := c.radius⁻¹ • (u - J c.poly)

theorem majority (c : Choice F z u J N) : 3/4 < area.real {q | ‖F.T (root N q) z c.coeff‖ < 1} := by
  simp only [coeff,map_smul,norm_smul,Real.norm_of_nonneg (inv_pos.mpr c.pos).le,inv_mul_lt_iff₀ c.pos,mul_one]
  exact c.fits

/-- Undoing normalization uses one scalar and one polynomial for the entire crop. -/
theorem residual (c : Choice F z u J N) (A : E) (g : Cell) :
    F.T g z (u-J (c.poly+c.radius • A)) = c.radius • (F.T g z c.coeff - F.T g z (J A)) := by
  rw [← map_sub,← map_smul,smul_sub,coeff,smul_smul,mul_inv_cancel₀ c.pos.ne',one_smul,map_add,map_smul]; abel_nf

end Choice
end
end E101.Model.Refit
