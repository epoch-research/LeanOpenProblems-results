import Mathlib

/-! # Exact points on intersecting circles and their radial perturbations -/

open Set Function Filter Metric Topology
open scoped Topology

namespace HN.DenseC3
noncomputable section

def hRe (y : ℂ) (r : ℝ) : ℝ := (r ^ 2 + Complex.normSq y - 1) / (2 * Complex.normSq y)
def hSq (y : ℂ) (r : ℝ) : ℝ := r ^ 2 / Complex.normSq y - hRe y r ^ 2
def hit (s : ℝ) (y : ℂ) (r : ℝ) : ℂ := y * (⟨hRe y r, s * Real.sqrt (hSq y r)⟩ : ℂ)

theorem hit_prop {s : ℝ} (hs : s^2 = 1) (y : ℂ) (hy : y ≠ 0) (r : ℝ)
    (hr : 0 ≤ r) (hq : 0 ≤ hSq y r) : ‖hit s y r‖ = r ∧ dist (hit s y r) y = 1 := by
  have hb := (Complex.normSq_pos.mpr hy).ne'
  have hsq := Real.sq_sqrt hq
  let w : ℂ := ⟨hRe y r, s * Real.sqrt (hSq y r)⟩
  have hw : Complex.normSq w = r ^ 2 / Complex.normSq y := by
    change hRe y r * hRe y r + (s * _) * (s * _) = _
    calc
      _ = hRe y r ^ 2 + s^2 * (Real.sqrt (hSq y r))^2 := by ring
      _ = _ := by rw [hs,hsq]; unfold hSq; ring
  have hw' : Complex.normSq (w - 1) = 1 / Complex.normSq y := by
    have hh : Complex.normSq (w - 1) = Complex.normSq w - 2 * hRe y r + 1 := by
      simp [Complex.normSq_apply,w]; ring
    rw [hh,hw]; unfold hRe; field_simp; ring
  constructor
  · change ‖y*w‖=r
    rw [← sq_eq_sq₀ (norm_nonneg _) hr, Complex.sq_norm, map_mul, hw]; field_simp
  · change dist (y*w) y=1
    rw [dist_eq_norm, ← mul_sub_one, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm,
      map_mul,hw']; field_simp

theorem hSq_one_pos (y : ℂ) (hy : y ≠ 0) (hy2 : ‖y‖ < 2) : 0 < hSq y 1 := by
  have hh := Complex.normSq_pos.mpr hy
  have h4 : Complex.normSq y < 4 := by rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg y]
  unfold hSq hRe
  field_simp
  nlinarith

theorem hit_one_ne (y : ℂ) (hy : y ≠ 0) (hy2 : ‖y‖ < 2) : hit 1 y 1 ≠ hit (-1) y 1 := by
  intro h; unfold hit at h
  have hc := mul_left_cancel₀ hy h
  have h' := congrArg Complex.im hc
  have hq := Real.sqrt_pos.mpr (hSq_one_pos y hy hy2)
  simp only [one_mul,neg_one_mul] at h'
  change Real.sqrt _ = - Real.sqrt _ at h'; linarith

theorem hSq_continuousAt {y : ℂ} (hy : y ≠ 0) (r : ℝ) :
    ContinuousAt (hSq y) r := by unfold hSq hRe; fun_prop

theorem hit_continuousAt {y : ℂ} (hy : y ≠ 0) (s r : ℝ) :
    ContinuousAt (hit s y) r := by unfold hit hSq hRe; simp only [Complex.mk_eq_add_mul_I]; fun_prop

theorem hSq_one_continuousAt {y : ℂ} (hy : y ≠ 0) :
    ContinuousAt (fun z => hSq z 1) y := by
  have h0 : Complex.normSq y ≠ 0 := (Complex.normSq_pos.mpr hy).ne'
  unfold hSq hRe; fun_prop (disch := positivity)

theorem hit_one_continuousAt {y : ℂ} (hy : y ≠ 0) (s : ℝ) :
    ContinuousAt (fun z => hit s z 1) y := by
  have h0 : Complex.normSq y ≠ 0 := (Complex.normSq_pos.mpr hy).ne'
  unfold hit hSq hRe; simp only [Complex.mk_eq_add_mul_I]; fun_prop (disch := positivity)

/-- Intersecting unit circles whose centers differ return at most two points. -/
theorem finite_inter_spheres {x y : ℂ} (hxy : x ≠ y) :
    {z : ℂ | dist x z = 1 ∧ dist y z = 1}.Finite := by
  classical
  let C := {z : ℂ | dist x z = 1 ∧ dist y z = 1}
  by_cases hn : C.Nontrivial
  · obtain ⟨p,hp,q,hq,hpq⟩ := hn
    apply (Set.toFinite ({p,q} : Set ℂ)).subset
    intro z hz
    simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using
      EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two Complex.finrank_real_complex
        hxy hpq ((dist_comm _ _).trans hp.1) ((dist_comm _ _).trans hq.1) ((dist_comm _ _).trans hz.1)
        ((dist_comm _ _).trans hp.2) ((dist_comm _ _).trans hq.2) ((dist_comm _ _).trans hz.2)
  · exact (Set.not_nontrivial_iff.mp hn).finite

end
end HN.DenseC3
