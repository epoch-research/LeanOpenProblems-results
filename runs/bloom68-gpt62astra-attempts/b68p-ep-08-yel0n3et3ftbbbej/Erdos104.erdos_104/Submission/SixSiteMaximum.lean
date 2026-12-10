import Submission.SixSites
import Submission.ShadowMaximum

/-! # The six-site part of the cubic triangle count -/

open scoped EuclideanGeometry
open Filter

namespace Erdos104

/-- Maximum number of six-site-supported base triples on inputs of size at most `n`. -/
noncomputable def sixSiteMaximum (n : ℕ) : ℕ :=
  sSup {m | ∃ P : Finset ℝ², P.card ≤ n ∧ sixSiteCount P = m}

theorem sixSiteMaximum_le_shadowMaximum (n : ℕ) : sixSiteMaximum n ≤ shadowMaximum n := by
  apply csSup_le'
  rintro m ⟨P, hP, rfl⟩
  exact (sixSiteCount_le_shadow P).trans (shadowTriangleCount_le_max hP)

theorem sixSiteCount_le_max {P : Finset ℝ²} {n : ℕ} (h : P.card ≤ n) :
    sixSiteCount P ≤ sixSiteMaximum n := by
  unfold sixSiteMaximum
  refine le_csSup ⟨shadowMaximum n, ?_⟩ ⟨P, h, rfl⟩
  rintro m ⟨Q, hQ, rfl⟩
  exact (sixSiteCount_le_shadow Q).trans (shadowTriangleCount_le_max hQ)

theorem shadowMaximum_le_sixSiteMaximum_add (n : ℕ) :
    shadowMaximum n ≤ sixSiteMaximum n + n^2 * 24 := by
  apply csSup_le'
  rintro m ⟨P, h, rfl⟩
  exact (shadow_le_sixSiteCount_add P).trans (Nat.add_le_add (sixSiteCount_le_max h)
    (Nat.mul_le_mul_right _ <| (ordinaryCount_le_square P).trans (Nat.pow_le_pow_left h 2)))

theorem shadow_iff_sixSite :
    ((fun n : ℕ => (shadowMaximum n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ)^3)) ↔
    ((fun n : ℕ => (sixSiteMaximum n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ)^3)) := by
  have hnorm (n : ℕ) : ‖(n : ℝ)^3‖ = (n : ℝ)^3 := Real.norm_of_nonneg (by positivity)
  simp only [Asymptotics.isLittleO_iff, Real.norm_natCast, hnorm]
  constructor
  · intro h ε hε
    filter_upwards [h hε] with n hn
    exact le_trans (by exact_mod_cast sixSiteMaximum_le_shadowMaximum n) hn
  · intro h ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (48 / ε)
    filter_upwards [h (half_pos hε), eventually_ge_atTop N] with n hn hnN
    have hNn : (N : ℝ) ≤ n := by exact_mod_cast hnN
    have h₁ : 48 ≤ ε * n := by linarith [(div_lt_iff₀ hε).mp hN,
      mul_le_mul_of_nonneg_left hNn hε.le]
    have h₂ : (shadowMaximum n : ℝ) ≤ sixSiteMaximum n + (n : ℝ)^2 * 24 := by
      exact_mod_cast shadowMaximum_le_sixSiteMaximum_add n
    nlinarith only [h₂, hn, mul_le_mul_of_nonneg_right h₁ (sq_nonneg (n : ℝ))]

end Erdos104
