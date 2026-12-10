import Submission.MotionTailCover

/-! # Motion moments at the original population scale

A retained three-dimensional cloud has size between `n / 4` and `n`.
The curve budget is stated using the integer square root of the *original* `n`.
There is no new choice of cloud, frame, or threshold in passing to the moment estimate.
-/
namespace Erdos1083.RetainedMotion

open Filter PhysicalRank MotionMoment3 RankedMotionTail PolynomialPackets

abbrev capBudget (n : ℕ) : ℝ := (2 * 10 ^ 15 : ℝ) * ((n.sqrt : ℝ) + 1)

private abbrev coeff : ℝ := 2 * (2 * 10 ^ 15)

private lemma size_bound {n j : ℕ} (hr : n ≤ 4 * j) : (n : ℝ) ≤ coeff * (j : ℝ) := by
  have h : (n : ℝ) ≤ 4 * (j : ℝ) := by exact_mod_cast hr
  exact h.trans (mul_le_mul_of_nonneg_right (by norm_num [coeff]) (Nat.cast_nonneg _))

private lemma cap_bound {n : ℕ} (hn : 1 ≤ n) : capBudget n ≤ coeff * (n : ℝ) ^ ((1 : ℝ)/2) :=
  budget_of_nat_sqrt hn (by positivity : (0 : ℝ) ≤ 2 * 10 ^ 15)

theorem euclidean (k q : ℕ) (hq : 0 < q) {θ : ℝ} (hθ : 0 < θ)
    (hslice : ∀ D, SliceBound ℂ (Fin 3) D 4) :
    ∀ᶠ n : ℕ in atTop, ∀ Q : Finset (E 3), Q.card ≤ n → n ≤ 4 * Q.card →
      RealCurveCap ℂ (fun x : E 3 => x.ofLp) Q (capBudget n) →
      EuLocalRank Q (Deltas (fun x : E 3 => x.ofLp)) k q →
      FilteredTail (fun g : E 3 ≃ᵃⁱ[ℝ] E 3 => g) Q n θ := by
  filter_upwards [eventually_ge_atTop 1, euclidean_moment ℂ 4 k q hq coeff θ hθ (fun D _ => hslice D)] with n hn h
  exact fun Q hQ hr hc hL => h Q _ hQ (size_bound hr) (cap_bound hn) hc hL

theorem spherical (k q : ℕ) (hq : 0 < q) {θ : ℝ} (hθ : 0 < θ)
    (hslice : ∀ D, SliceBound ℂ (Fin 3) D 4) :
    ∀ᶠ n : ℕ in atTop, ∀ (R : E 4 ≃ₗᵢ[ℝ] E 4) (Q : Finset (E 4)),
      (∀ x ∈ Q, ‖x‖ = 1) → (∀ x ∈ Q, ∀ y ∈ Q, x ≠ -y) → (∀ x ∈ Q, (R x) 0 ≠ 0) →
      Q.card ≤ n → n ≤ 4 * Q.card → RealCurveCap ℂ (gnomonic R) Q (capBudget n) →
      SphLocalRank Q (Deltas (gnomonic R)) k q →
      FilteredTail (fun g : E 4 ≃ₗᵢ[ℝ] E 4 => g) Q n θ := by
  filter_upwards [eventually_ge_atTop 1, spherical_moment ℂ 4 k q hq coeff θ hθ (fun D _ => hslice D)] with n hn h
  exact fun R Q hu ha hR hQ hr hc hL => h R Q _ hu ha hR hQ (size_bound hr) (cap_bound hn) hc hL

end Erdos1083.RetainedMotion
