import Submission.GPY.UniformEulerProduct
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Uniform Lipschitz control of normalized local factors

For fixed tuple size, the normalized rational local factor is uniformly
Lipschitz in its three kernel variables on the closed half-unit tridisk,
with the occupancy allowed to range over the appropriate bounded disk.  The
proof uses compactness of that polydisk and the real `C¹` mean-value
principle; no nonvanishing of the local factor itself is assumed.
-/

open Complex Real Finset Filter Set
open scoped Topology
set_option maxHeartbeats 5000000
namespace GPY.FactorLipschitz
open GPY.LocalAnalytic

abbrev Quad := (ℂ × ℂ) × (ℂ × ℂ)

/-- The occupancy and three kernels, bounded in a compact convex polydisk. -/
noncomputable def domain (k : ℕ) : Set Quad :=
  (Metric.closedBall (0 : ℂ) (2 * (k : ℝ)) ×ˢ Metric.closedBall (0 : ℂ) (1 / 2)) ×ˢ
    (Metric.closedBall (0 : ℂ) (1 / 2) ×ˢ Metric.closedBall (0 : ℂ) (1 / 2))

/-- A rational local factor as a function of occupancy and three kernels. -/
noncomputable def factorMap (d : ℕ) (z : Quad) : ℂ :=
  perturbedNumerator d z.1.1 z.1.2 z.2.1 z.2.2 / denominator d z.1.2 z.2.1

theorem domain_compact (k : ℕ) : IsCompact (domain k) := by
  unfold domain
  exact (isCompact_closedBall _ _).prod (isCompact_closedBall _ _) |>.prod
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))

theorem domain_convex (k : ℕ) : Convex ℝ (domain k) := by
  unfold domain
  exact ((convex_closedBall _ _).prod (convex_closedBall _ _)).prod
    ((convex_closedBall _ _).prod (convex_closedBall _ _))

/-- The half-unit bounds put both denominator factors strictly away from
zero throughout the compact domain. -/
theorem denominator_ne_zero_on_domain (k d : ℕ) {z : Quad} (hz : z ∈ domain k) :
    denominator d z.1.2 z.2.1 ≠ 0 := by
  have ha : ‖z.1.2‖ ≤ 1 / 2 := by
    simpa [domain, Metric.mem_closedBall, dist_zero_right] using hz.1.2
  have hb : ‖z.2.1‖ ≤ 1 / 2 := by
    simpa [domain, Metric.mem_closedBall, dist_zero_right] using hz.2.1
  have hA : 1 - z.1.2 ≠ 0 := by
    intro he
    have h := norm_sub_norm_le (1 : ℂ) z.1.2
    rw [he, norm_zero] at h
    simp only [norm_one] at h
    linarith
  have hB : 1 - z.2.1 ≠ 0 := by
    intro he
    have h := norm_sub_norm_le (1 : ℂ) z.2.1
    rw [he, norm_zero] at h
    simp only [norm_one] at h
    linarith
  exact mul_ne_zero (pow_ne_zero d hA) (pow_ne_zero d hB)

/-- The rational factor is real continuously differentiable on that
polydisk. -/
theorem factorMap_contDiffOn (k d : ℕ) : ContDiffOn ℝ 1 (factorMap d) (domain k) := by
  have hnum : ContDiff ℝ 1 (fun z : Quad => perturbedNumerator d z.1.1 z.1.2 z.2.1 z.2.2) := by
    unfold perturbedNumerator
    fun_prop
  have hden : ContDiff ℝ 1 (fun z : Quad => denominator d z.1.2 z.2.1) := by
    unfold denominator
    fun_prop
  have hinv := hden.contDiffOn.inv (fun z hz => denominator_ne_zero_on_domain k d hz)
  unfold factorMap
  simp only [div_eq_mul_inv]
  exact hnum.contDiffOn.mul hinv

/-- For fixed `k,d`, a uniform Lipschitz constant works for every bounded
occupancy and all three kernel variables in the half-unit disk. -/
theorem exists_factor_lipschitz (k d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v a b c a' b' c' : ℂ),
      ‖v‖ ≤ 2 * (k : ℝ) → ‖a‖ ≤ 1 / 2 → ‖b‖ ≤ 1 / 2 → ‖c‖ ≤ 1 / 2 →
      ‖a'‖ ≤ 1 / 2 → ‖b'‖ ≤ 1 / 2 → ‖c'‖ ≤ 1 / 2 →
      ‖perturbedNumerator d v a b c / denominator d a b -
        perturbedNumerator d v a' b' c' / denominator d a' b'‖ ≤
          C * (‖a - a'‖ + ‖b - b'‖ + ‖c - c'‖) := by
  obtain ⟨K, hK⟩ := (factorMap_contDiffOn k d).exists_lipschitzOnWith (by norm_num)
    (domain_convex k) (domain_compact k)
  refine ⟨(K : ℝ), K.coe_nonneg, ?_⟩
  intro v a b c a' b' c' hv ha hb hc ha' hb' hc'
  let x : Quad := ((v, a), (b, c))
  let y : Quad := ((v, a'), (b', c'))
  have hx : x ∈ domain k := by
    change ((v, a), (b, c)) ∈ domain k
    simp only [domain, Set.mem_prod, Metric.mem_closedBall, dist_zero_right]
    exact ⟨⟨hv, ha⟩, ⟨hb, hc⟩⟩
  have hy : y ∈ domain k := by
    change ((v, a'), (b', c')) ∈ domain k
    simp only [domain, Set.mem_prod, Metric.mem_closedBall, dist_zero_right]
    exact ⟨⟨hv, ha'⟩, ⟨hb', hc'⟩⟩
  have hdist : ‖x - y‖ ≤ ‖a - a'‖ + ‖b - b'‖ + ‖c - c'‖ := by
    simp only [x, y, Prod.mk_sub_mk, Prod.norm_def, sub_self, norm_zero]
    have ha0 := norm_nonneg (a - a')
    have hb0 := norm_nonneg (b - b')
    have hc0 := norm_nonneg (c - c')
    apply max_le <;> apply max_le <;> linarith
  have h := hK.norm_sub_le hx hy
  have h' := mul_le_mul_of_nonneg_left hdist K.coe_nonneg
  exact h.trans h'

/-- A single constant works simultaneously for all degrees `d ≤ k`. -/
theorem exists_factor_lipschitz_uniform_degree (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℕ), d ≤ k → ∀ (v a b c a' b' c' : ℂ),
      ‖v‖ ≤ 2 * (k : ℝ) → ‖a‖ ≤ 1 / 2 → ‖b‖ ≤ 1 / 2 → ‖c‖ ≤ 1 / 2 →
      ‖a'‖ ≤ 1 / 2 → ‖b'‖ ≤ 1 / 2 → ‖c'‖ ≤ 1 / 2 →
      ‖perturbedNumerator d v a b c / denominator d a b -
        perturbedNumerator d v a' b' c' / denominator d a' b'‖ ≤
          C * (‖a - a'‖ + ‖b - b'‖ + ‖c - c'‖) := by
  classical
  choose C hC hLip using fun d => exists_factor_lipschitz k d
  let D : ℝ := ∑ d ∈ Finset.range (k + 1), C d
  have hD : 0 ≤ D := Finset.sum_nonneg (fun d hd => hC d)
  refine ⟨D, hD, ?_⟩
  intro d hd v a b c a' b' c' hv ha hb hc ha' hb' hc'
  have hCd : C d ≤ D := Finset.single_le_sum (fun j hj => hC j)
    (Finset.mem_range.mpr (by omega))
  exact (hLip d v a b c a' b' c' hv ha hb hc ha' hb' hc').trans
    (mul_le_mul_of_nonneg_right hCd (by positivity))

#print axioms domain_compact
#print axioms domain_convex
#print axioms denominator_ne_zero_on_domain
#print axioms factorMap_contDiffOn
#print axioms exists_factor_lipschitz
#print axioms exists_factor_lipschitz_uniform_degree
end GPY.FactorLipschitz
