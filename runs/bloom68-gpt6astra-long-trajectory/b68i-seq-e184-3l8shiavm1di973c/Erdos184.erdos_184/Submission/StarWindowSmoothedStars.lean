import Submission.StarWindowSchurMask

/-!
# Deterministic smoothed-star estimates

Both estimates needed before concentration are proved by finite sums:
`E(Pf) ≤ E(f)`, and `S_v(Pf) ≤ 2‖f‖₂² + (4/d) E(f)`.
The latter gives `(2/γ + 4/d) E(f)` on a subspace with the specified
Rayleigh lower bound. No concentration assertion or eigenvalue bound is
postulated in a returned structure.
-/

set_option linter.style.openClassical false
set_option linter.unusedSectionVars false

open scoped BigOperators
noncomputable section

namespace StarWindow

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

lemma sum_neighbor_constant (v : V) (a : ℝ) :
    (∑ w, if G.Adj v w then a else 0) = (G.degree v : ℝ) * a := by
  rw [G.degree_eq_sum_if_adj (R := ℝ), Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : G.Adj v w <;> simp [h]

/-- The other elementary normalized Laplacian inequality, `L ≤ 2D`. -/
theorem energy_le_twice_degree (f : V → ℝ) :
    energy G f ≤ 2 * ∑ v, (G.degree v : ℝ) * f v ^ 2 := by
  have hp (v w : V) : edgeEnergy G f v w ≤
      2 * (if G.Adj v w then f v ^ 2 else 0) +
        2 * (if G.Adj v w then f w ^ 2 else 0) := by
    by_cases he : G.Adj v w
    · simp only [edgeEnergy, if_pos he]
      nlinarith [sq_nonneg (f v + f w)]
    · simp [edgeEnergy, he]
  have hright : (∑ v, ∑ w, if G.Adj v w then f w ^ 2 else 0) =
      ∑ v, (G.degree v : ℝ) * f v ^ 2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro w _
    have he : (∑ v, if G.Adj v w then f w ^ 2 else 0) =
        ∑ v, if G.Adj w v then f w ^ 2 else 0 := by
      apply Finset.sum_congr rfl
      intro v _
      simp only [G.adj_comm v w]
    rw [he, sum_neighbor_constant]
  have hs := Finset.sum_le_sum fun v (_ : v ∈ (Finset.univ : Finset V)) =>
    Finset.sum_le_sum fun w (_ : w ∈ (Finset.univ : Finset V)) => hp v w
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_neighbor_constant, hright] at hs
  change (∑ v, starEnergy G f v) ≤ _ at hs
  rw [sum_starEnergy] at hs
  linarith

lemma energy_sub (f g : V → ℝ) :
    energy G (f - g) = energy G f -
      2 * dotProduct g ((G.lapMatrix ℝ).mulVec f) + energy G g := by
  simp only [energy_eq_dotProduct, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct]
  rw [laplacian_bilinear_symm G f g]
  ring

/-- Energy contraction of the NON-lazy reference walk. This does not require regularity. -/
theorem energy_average_le (f : V → ℝ) : energy G (average G f) ≤ energy G f := by
  have hc : dotProduct (residual G f) ((G.lapMatrix ℝ).mulVec f) =
      ∑ v, (G.degree v : ℝ) * residual G f v ^ 2 := by
    unfold dotProduct
    apply Finset.sum_congr rfl
    intro v _
    rw [lapMatrix_mulVec_eq_degree_residual]
    ring
  have he : f - residual G f = average G f := by
    funext v
    simp [residual]
  have h := energy_sub G f (residual G f)
  rw [hc, he] at h
  have hb := energy_le_twice_degree G (residual G f)
  linarith

/-- The unwhitened summed smoothed-star inequality, `∑_v Pᵀ S_v P ≤ 2L`. -/
theorem sum_smoothed_stars_le (f : V → ℝ) :
    (∑ v, starEnergy G (average G f) v) ≤ 2 * energy G f := by
  rw [sum_starEnergy]
  exact mul_le_mul_of_nonneg_left (energy_average_le G f) (by norm_num)

lemma degree_mul_average (f : V → ℝ) (v : V) :
    (G.degree v : ℝ) * average G f v = ∑ w ∈ G.neighborFinset v, f w := by
  by_cases hd : G.degree v = 0
  · have he : G.neighborFinset v = ∅ := Finset.card_eq_zero.mp (by simpa using hd)
    simp [hd, he]
  · have hd' : (G.degree v : ℝ) ≠ 0 := by exact_mod_cast hd
    unfold average
    field_simp

/-- Exact least-squares identity for the distinct neighbors of one simple-graph vertex. -/
lemma neighbor_average_sq_identity (f : V → ℝ) (v : V) :
    (∑ w ∈ G.neighborFinset v, (average G f v - f w) ^ 2) =
      (∑ w ∈ G.neighborFinset v, f w ^ 2) - (G.degree v : ℝ) * average G f v ^ 2 := by
  calc
    (∑ w ∈ G.neighborFinset v, (average G f v - f w) ^ 2) =
        ∑ w ∈ G.neighborFinset v,
          (f w ^ 2 - 2 * average G f v * f w + average G f v ^ 2) := by
      apply Finset.sum_congr rfl
      intro w _
      ring
    _ = (∑ w ∈ G.neighborFinset v, f w ^ 2) -
        2 * average G f v * (∑ w ∈ G.neighborFinset v, f w) +
          (G.degree v : ℝ) * average G f v ^ 2 := by
      simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = _ := by rw [← degree_mul_average G f v]; ring

lemma neighbor_average_sq_le (f : V → ℝ) (v : V) :
    (∑ w ∈ G.neighborFinset v, (average G f v - f w) ^ 2) ≤ ∑ w, f w ^ 2 := by
  rw [neighbor_average_sq_identity]
  exact (sub_le_self _ (mul_nonneg (by positivity) (sq_nonneg _))).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _))

/-- Individual smoothed star, before substituting an absolute spectral gap. -/
theorem smoothed_star_le (f : V → ℝ) (v : V) {d : ℝ} (hd : 0 < d)
    (hdegree : ∀ w, d ≤ (G.degree w : ℝ)) :
    starEnergy G (average G f) v ≤ 2 * (∑ w, f w ^ 2) + (4 / d) * energy G f := by
  have hp (w : V) : (average G f v - average G f w) ^ 2 ≤
      2 * (average G f v - f w) ^ 2 + 2 * residual G f w ^ 2 := by
    unfold residual
    nlinarith [sq_nonneg (average G f v - f w - (f w - average G f w))]
  have hs := Finset.sum_le_sum fun w (_ : w ∈ G.neighborFinset v) => hp w
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  have hlocal : (∑ w ∈ G.neighborFinset v, residual G f w ^ 2) ≤
      ∑ w, residual G f w ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  have havg := neighbor_average_sq_le G f v
  have hres := sum_residual_sq_le G f hd hdegree
  rw [starEnergy_eq_sum_neighbors]
  have hfour : (4 / d) * energy G f = 2 * ((2 / d) * energy G f) := by ring
  rw [hfour]
  linarith

/-- The exact risk `2/γ + 4/d`. The Rayleigh premise is local and explicit;
Cheeger/spectral work must supply it on the mean-zero subspace. -/
theorem smoothed_star_le_of_gap (f : V → ℝ) (v : V) {d γ : ℝ}
    (hd : 0 < d) (hγ : 0 < γ) (hdegree : ∀ w, d ≤ (G.degree w : ℝ))
    (hgap : γ * (∑ w, f w ^ 2) ≤ energy G f) :
    starEnergy G (average G f) v ≤ (2 / γ + 4 / d) * energy G f := by
  have hnorm : (∑ w, f w ^ 2) ≤ energy G f / γ := (le_div_iff₀ hγ).mpr (by nlinarith [hgap])
  have h := smoothed_star_le G f v hd hdegree
  have he : (2 / γ + 4 / d) * energy G f =
      2 * (energy G f / γ) + (4 / d) * energy G f := by ring
  rw [he]
  linarith

end StarWindow
