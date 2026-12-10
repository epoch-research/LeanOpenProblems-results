import Submission.ShadowLower
import Submission.ShadowUpper

/-! # Asymptotic reduction to the ordinary-circle pair graph -/

open scoped EuclideanGeometry
open Filter

namespace Erdos104

/-- Maximum number of graph triangles in the ordinary-circle shadow on at most `n` sites. -/
noncomputable def shadowMaximum (n : ℕ) : ℕ :=
  sSup {m | ∃ P : Finset ℝ², P.card ≤ n ∧ shadowTriangleCount P = m}

private theorem shadow_upper_bound {n : ℕ} {P : Finset ℝ²} (h : P.card ≤ n) :
    shadowTriangleCount P ≤ 3 * n * ordinaryMaximum n :=
  (shadowTriangleCount_upper P).trans <| Nat.mul_le_mul (Nat.mul_le_mul_left _ h)
    (ordinary_count_le_max h)

theorem shadowMaximum_le (n : ℕ) : shadowMaximum n ≤ 3 * n * ordinaryMaximum n := by
  apply csSup_le'
  rintro k ⟨P, h, rfl⟩
  exact shadow_upper_bound h

theorem shadowTriangleCount_le_max {P : Finset ℝ²} {n : ℕ} (h : P.card ≤ n) :
    shadowTriangleCount P ≤ shadowMaximum n := by
  unfold shadowMaximum
  refine le_csSup ⟨3 * n * ordinaryMaximum n, ?_⟩ ⟨P, h, rfl⟩
  rintro k ⟨Q, hQ, rfl⟩
  exact shadow_upper_bound hQ

theorem ordinaryCount_le_square (P : Finset ℝ²) :
    (ordinaryUnitCircles P).ncard ≤ P.card^2 := by
  have h := richUnitCircles_pair_bound P (k := 3) (by decide)
  have h' := Set.ncard_le_ncard (ordinaryUnitCircles_subset P) (richUnitCircles_finite P (by decide))
  have hm : P.card * (P.card - 1) ≤ P.card ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  norm_num at h
  omega

private theorem ordinaryMaximum_attain (n : ℕ) :
    ∃ P : Finset ℝ², P.card ≤ n ∧ (ordinaryUnitCircles P).ncard = ordinaryMaximum n := by
  apply Nat.sSup_mem (s := {m | ∃ P : Finset ℝ², P.card ≤ n ∧ (ordinaryUnitCircles P).ncard = m})
  · exact ⟨_, ∅, by simp, rfl⟩
  · refine ⟨n ^ 2, ?_⟩
    rintro m ⟨P, h, rfl⟩
    exact (ordinaryCount_le_square P).trans (Nat.pow_le_pow_left h 2)

/-- A subcubic bound is needed for *all* graph triangles. Although every edge of such a triangle
comes from an ordinary circle, the three circles can differ. -/
theorem ordinary_iff_shadow :
    ((fun n : ℕ => (ordinaryMaximum n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ)^2)) ↔
    ((fun n : ℕ => (shadowMaximum n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ)^3)) := by
  have hnorm (n k : ℕ) : ‖(n : ℝ)^k‖ = (n : ℝ)^k := Real.norm_of_nonneg (by positivity)
  simp only [Asymptotics.isLittleO_iff, Real.norm_natCast, hnorm]
  constructor
  · intro h ε hε
    filter_upwards [h (show 0 < ε / 3 by positivity)] with n hn
    calc
      (shadowMaximum n : ℝ) ≤ 3 * n * (ordinaryMaximum n : ℝ) := by
        exact_mod_cast shadowMaximum_le n
      _ ≤ 3 * n * ((ε / 3) * (n : ℝ) ^ 2) := by gcongr
      _ = ε * (n : ℝ) ^ 3 := by ring
  · intro h ε hε
    let r := SimpleGraph.triangleRemovalBound (ε / 2)
    have hr : 0 < r := SimpleGraph.triangleRemovalBound_pos (by positivity)
    filter_upwards [h (show 0 < r * ε ^ 3 / 2 by positivity), eventually_ge_atTop 1] with n hn hn₁
    obtain ⟨P, hP, hM⟩ := ordinaryMaximum_attain n
    have hP' : (P.card : ℝ) ≤ n := by exact_mod_cast hP
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn₁
    by_contra! hbad
    rw [← hM] at hbad
    have hmq : ((ordinaryUnitCircles P).ncard : ℝ) ≤ (P.card : ℝ)^2 := by
      exact_mod_cast ordinaryCount_le_square P
    have he : ε * (n : ℝ) < (P.card : ℝ) := by
      apply lt_of_mul_lt_mul_right (a := (n : ℝ)) _ hn'.le
      calc
        ε * (n : ℝ) * n = ε * (n : ℝ)^2 := by ring
        _ < ((ordinaryUnitCircles P).ncard : ℝ) := hbad
        _ ≤ (P.card : ℝ)^2 := hmq
        _ ≤ P.card * (n : ℝ) := by rw [sq]; gcongr
    have hlarge : 2 * (ε / 2) * (P.card : ℝ)^2 ≤ ((ordinaryUnitCircles P).ncard : ℝ) := by
      calc
        _ = ε * (P.card : ℝ)^2 := by ring
        _ ≤ ε * (n : ℝ)^2 := by gcongr
        _ ≤ _ := hbad.le
    have hc : r * (ε * n)^3 ≤ (shadowMaximum n : ℝ) := by
      calc r * (ε * n)^3 ≤ r * (P.card : ℝ)^3 := by gcongr
           _ ≤ (shadowTriangleCount P : ℝ) := shadowTriangleCount_lower P hlarge
           _ ≤ _ := by exact_mod_cast shadowTriangleCount_le_max hP
    have hpos : 0 < r * ε^3 * (n : ℝ)^3 := by positivity
    nlinarith only [hpos, hc, hn]

end Erdos104
