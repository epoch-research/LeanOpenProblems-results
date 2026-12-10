import Submission.StarWindowMixingKernel

/-!
# Absolute-to-normalized gap comparison and exact lazy contraction

The weighted mean is the CURRENT degree mean. The comparison is proved by
minimizing over constants, not by assuming the ordinary and stationary means
agree. Positive-form Cauchy--Schwarz gives the full contraction rate, without
a square-root loss in the exponent and without an assumed spectral estimate.
-/

set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical
noncomputable section
namespace StarWindowMixing
open StarWindow
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (B : SimpleGraph V) [DecidableRel B.Adj]

/-- Squared norm for the unnormalized current-degree inner product. -/
def degreeNorm (f : V → ℝ) : ℝ := ∑ v, degree B v * f v ^ 2

lemma degreeNorm_nonneg (f : V → ℝ) : 0 ≤ degreeNorm B f :=
  Finset.sum_nonneg fun v _ => mul_nonneg (degree_nonneg B v) (sq_nonneg _)

lemma degreeNorm_coordinate (f : V → ℝ) (v : V) :
    degree B v * f v ^ 2 ≤ degreeNorm B f :=
  Finset.single_le_sum (fun u _ => mul_nonneg (degree_nonneg B u) (sq_nonneg _))
    (Finset.mem_univ v)

lemma volume_nonneg : 0 ≤ volume B := Finset.sum_nonneg fun v _ => degree_nonneg B v

lemma degreeNorm_shift (f : V → ℝ) (c : ℝ) :
    degreeNorm B (fun v => f v - c) = degreeNorm B f -
      2 * c * (∑ v, degree B v * f v) + c ^ 2 * volume B := by
  unfold degreeNorm volume
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  ring

lemma degreeNorm_le_shift (f : V → ℝ) (hf : ∑ v, degree B v * f v = 0) (c : ℝ) :
    degreeNorm B f ≤ degreeNorm B (fun v => f v - c) := by
  rw [degreeNorm_shift, hf, mul_zero, sub_zero]
  exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (volume_nonneg B))

/-- The normalized variance is bounded using an ordinary-mean test constant. -/
theorem degreeNorm_le_variance {Δ : ℝ} (hmax : ∀ v, degree B v ≤ Δ)
    (f : V → ℝ) (hf : ∑ v, degree B v * f v = 0) :
    degreeNorm B f ≤ Δ * variance Finset.univ f := by
  refine (degreeNorm_le_shift B f hf (setMean Finset.univ f)).trans ?_
  unfold degreeNorm variance
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (hmax v) (sq_nonneg _)

/-- Absolute Rayleigh gap implies the lazy normalized gap `μ/(2Δ)`. -/
theorem normalized_gap {μ Δ : ℝ} (hμ : 0 ≤ μ) (hΔ : 0 < Δ)
    (hgap : HasGap B μ) (hmax : ∀ v, degree B v ≤ Δ)
    (f : V → ℝ) (hf : ∑ v, degree B v * f v = 0) :
    (μ / (2 * Δ)) * degreeNorm B f ≤ energy B f / 2 := by
  have hn := mul_le_mul_of_nonneg_left (degreeNorm_le_variance B hmax f hf) hμ
  have hg := mul_le_mul_of_nonneg_left (hgap f) hΔ.le
  apply (le_of_mul_le_mul_left (a := 2 * Δ) ?_ (by positivity))
  field_simp
  nlinarith [hn, hg]

/-- The usual absolute-to-normalized comparison before the lazy factor `1/2`. -/
theorem absolute_to_normalized_gap {μ Δ : ℝ} (hμ : 0 ≤ μ) (hΔ : 0 < Δ)
    (hgap : HasGap B μ) (hmax : ∀ v, degree B v ≤ Δ)
    (f : V → ℝ) (hf : ∑ v, degree B v * f v = 0) :
    (μ / Δ) * degreeNorm B f ≤ energy B f := by
  have h := normalized_gap B hμ hΔ hgap hmax f hf
  have he : (μ / Δ) * degreeNorm B f = 2 * ((μ / (2 * Δ)) * degreeNorm B f) := by ring
  rw [he]
  linarith

/-- The actual lazy operator on functions. -/
def lazy (f : V → ℝ) (v : V) : ℝ := (f v + average B f v) / 2

lemma transition_action (f : V → ℝ) (u : V) :
    (∑ v, transition B u v * f v) = lazy B f u := by
  simp only [transition, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
  have ha : (∑ v, (if B.Adj u v then 1 / (2 * degree B u) * f v else 0)) =
      (∑ v ∈ B.neighborFinset u, f v) / (2 * degree B u) := by
    rw [SimpleGraph.neighborFinset_eq_filter, Finset.sum_filter]
    simp only [Finset.sum_div, ite_div, zero_div]
    apply Finset.sum_congr rfl
    intro v _
    split_ifs <;> ring
  rw [ha]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  unfold lazy average
  ring

lemma action_succ_lazy (r : ℕ) (f : V → ℝ) :
    action B (r + 1) f = lazy B (action B r f) := by
  funext v
  rw [action_succ, transition_action]

lemma action_one (f : V → ℝ) : action B 1 f = lazy B f := by
  simpa using action_succ_lazy B 0 f

lemma lazy_mean (hpos : ∀ v, 0 < B.degree v) (f : V → ℝ) :
    (∑ v, degree B v * lazy B f v) = ∑ v, degree B v * f v := by
  rw [← action_one]
  exact action_mean B hpos 1 f

/-- The reversible weighted bilinear form of the lazy transition. -/
def lazyForm : LinearMap.BilinForm ℝ (V → ℝ) :=
  Matrix.toLinearMap₂' ℝ (Matrix.of fun u v => degree B u * transition B u v)

lemma lazyForm_apply (f g : V → ℝ) :
    lazyForm B f g = ∑ v, degree B v * f v * lazy B g v := by
  rw [lazyForm, Matrix.toLinearMap₂'_apply']
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply]
  simp_rw [mul_assoc (degree B _) (transition B _ _) (g _), ← Finset.mul_sum, transition_action]
  apply Finset.sum_congr rfl
  intro v _
  ring

lemma lazyForm_symm (hpos : ∀ v, 0 < B.degree v) (f g : V → ℝ) :
    lazyForm B f g = lazyForm B g f := by
  simp only [lazyForm, Matrix.toLinearMap₂'_apply', dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  rw [degree_balance B hpos v u]
  ring

lemma lazyForm_self (f : V → ℝ) :
    lazyForm B f f = degreeNorm B f - energy B f / 2 := by
  rw [lazyForm_apply, energy_eq_dotProduct]
  simp only [dotProduct, lapMatrix_mulVec_eq_degree_residual, degreeNorm,
    Finset.sum_div, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro v _
  unfold lazy StarWindow.residual
  ring

lemma sum_adj_left (a : V → ℝ) :
    (∑ u, ∑ v, if B.Adj u v then a u else 0) = ∑ u, degree B u * a u := by
  apply Finset.sum_congr rfl
  intro u _
  calc
    (∑ v, if B.Adj u v then a u else 0) =
        (∑ v, if B.Adj u v then (1 : ℝ) else 0) * a u := by
      simp only [Finset.sum_mul, ite_mul, one_mul, zero_mul]
    _ = _ := by rw [← B.degree_eq_sum_if_adj (R := ℝ)]

lemma sum_adj_right (a : V → ℝ) :
    (∑ u, ∑ v, if B.Adj u v then a v else 0) = ∑ u, degree B u * a u := by
  rw [Finset.sum_comm]
  simp_rw [B.adj_comm]
  exact sum_adj_left B a

/-- This is the upper Laplacian bound making the lazy form positive. -/
theorem energy_le_twice_degreeNorm (f : V → ℝ) : energy B f ≤ 2 * degreeNorm B f := by
  have h : (∑ u, ∑ v, edgeEnergy B f u v) ≤
      (∑ u, ∑ v, if B.Adj u v then 2 * f u ^ 2 + 2 * f v ^ 2 else 0) := by
    apply Finset.sum_le_sum
    intro u _
    apply Finset.sum_le_sum
    intro v _
    unfold edgeEnergy
    split_ifs
    · nlinarith [sq_nonneg (f u + f v)]
    · rfl
  have he : (∑ u, ∑ v, if B.Adj u v then 2 * f u ^ 2 + 2 * f v ^ 2 else 0) =
      4 * degreeNorm B f := by
    simp_rw [ite_add_zero, Finset.sum_add_distrib]
    rw [sum_adj_left, sum_adj_right]
    unfold degreeNorm
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u _
    ring
  rw [he] at h
  change (∑ u, ∑ v, edgeEnergy B f u v) / 2 ≤ _
  linarith

lemma lazyForm_nonneg (f : V → ℝ) : 0 ≤ lazyForm B f f := by
  rw [lazyForm_self]
  linarith [energy_le_twice_degreeNorm B f]

lemma lazyForm_cauchy (hpos : ∀ v, 0 < B.degree v) (f g : V → ℝ) :
    (lazyForm B f g) ^ 2 ≤ lazyForm B f f * lazyForm B g g := by
  have h := (lazyForm B).apply_mul_apply_le_of_forall_zero_le (lazyForm_nonneg B) f g
  rwa [← lazyForm_symm B hpos f g, ← sq] at h

lemma lazyForm_le_exp {μ Δ : ℝ} (hμ : 0 ≤ μ) (hΔ : 0 < Δ)
    (hgap : HasGap B μ) (hmax : ∀ v, degree B v ≤ Δ)
    (f : V → ℝ) (hf : ∑ v, degree B v * f v = 0) :
    lazyForm B f f ≤ Real.exp (-μ / (2 * Δ)) * degreeNorm B f := by
  have h := normalized_gap B hμ hΔ hgap hmax f hf
  have he := Real.add_one_le_exp (-μ / (2 * Δ))
  have hn := mul_le_mul_of_nonneg_right he (degreeNorm_nonneg B f)
  rw [lazyForm_self]
  simp only [neg_div] at hn ⊢
  nlinarith

/-- Full-rate squared-norm contraction; no spectral theorem is assumed. -/
theorem lazy_contraction (hpos : ∀ v, 0 < B.degree v) {μ Δ : ℝ}
    (hμ : 0 ≤ μ) (hΔ : 0 < Δ) (hgap : HasGap B μ) (hmax : ∀ v, degree B v ≤ Δ)
    (f : V → ℝ) (hf : ∑ v, degree B v * f v = 0) :
    degreeNorm B (lazy B f) ≤ (Real.exp (-μ / (2 * Δ))) ^ 2 * degreeNorm B f := by
  have hg : (∑ v, degree B v * lazy B f v) = 0 := by rw [lazy_mean B hpos, hf]
  have hc := lazyForm_cauchy B hpos (lazy B f) f
  have he : lazyForm B (lazy B f) f = degreeNorm B (lazy B f) := by
    rw [lazyForm_apply]
    unfold degreeNorm
    apply Finset.sum_congr rfl
    intro v _
    ring
  rw [he] at hc
  have hupper := mul_le_mul
    (lazyForm_le_exp B hμ hΔ hgap hmax (lazy B f) hg)
    (lazyForm_le_exp B hμ hΔ hgap hmax f hf)
    (lazyForm_nonneg B f)
    (mul_nonneg (Real.exp_pos _).le (degreeNorm_nonneg B (lazy B f)))
  have hn := degreeNorm_nonneg B (lazy B f)
  by_cases hz : degreeNorm B (lazy B f) = 0
  · rw [hz]
    exact mul_nonneg (sq_nonneg _) (degreeNorm_nonneg B f)
  · have hp : 0 < degreeNorm B (lazy B f) := lt_of_le_of_ne hn (Ne.symm hz)
    apply (mul_le_mul_iff_right₀ hp).mp
    nlinarith [hc.trans hupper]

/-- Iterated contraction applies to the genuine finite transition powers. -/
theorem action_contraction (hpos : ∀ v, 0 < B.degree v) {μ Δ : ℝ}
    (hμ : 0 ≤ μ) (hΔ : 0 < Δ) (hgap : HasGap B μ) (hmax : ∀ v, degree B v ≤ Δ)
    (f : V → ℝ) (hf : ∑ v, degree B v * f v = 0) (r : ℕ) :
    degreeNorm B (action B r f) ≤ (Real.exp (-μ / (2 * Δ)) ^ r) ^ 2 * degreeNorm B f := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [action_succ_lazy]
    have hm : (∑ v, degree B v * action B r f v) = 0 := by rw [action_mean B hpos, hf]
    calc
      degreeNorm B (lazy B (action B r f)) ≤
          (Real.exp (-μ / (2 * Δ))) ^ 2 * degreeNorm B (action B r f) :=
        lazy_contraction B hpos hμ hΔ hgap hmax _ hm
      _ ≤ (Real.exp (-μ / (2 * Δ))) ^ 2 *
          ((Real.exp (-μ / (2 * Δ)) ^ r) ^ 2 * degreeNorm B f) :=
        mul_le_mul_of_nonneg_left ih (sq_nonneg _)
      _ = _ := by rw [pow_succ]; ring

end StarWindowMixing
