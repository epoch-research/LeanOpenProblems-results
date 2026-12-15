import Submission.HN.OrbitMidpointAlgebra
import Submission.HN.OrbitMidpointHilbert
import Submission.HN.OrbitPolynomialInterval
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Polynomial cancellation forces the radial coefficient to vanish

This is the Hilbert-space midpoint argument. The scalar average only needs
positivity and normalization on all bounded functions on the unit interval;
polynomial cancellation is a separate hypothesis. The proof uses neither
measurability of the orbit nor a spectral representation.
-/

namespace HN.Orbit.Midpoint

open Finset Polynomial Filter Topology HN.Regularize
open scoped InnerProductSpace

noncomputable section

/-- The closed unit interval in the real subfield, including its endpoints. -/
abbrev UnitInterval (E : Subfield ℝ) := Set.Icc (0 : E) 1

section ScalarAverage

variable {X : Type*} (μ : BoundedFunctions X →ₗ[ℝ] ℝ)
  (hpos : ∀ f : BoundedFunctions X, (∀ t, 0 ≤ f.1 t) → 0 ≤ μ f)
  (h₁ : μ (BoundedFunctions.const 1) = 1)

include h₁ in
private theorem mean_const (c : ℝ) : μ (BoundedFunctions.const c) = c := by
  have heq : (BoundedFunctions.const c : BoundedFunctions X) = c • BoundedFunctions.const 1 := by
    apply BoundedFunctions.ext
    intro t
    change c = c * 1
    rw [mul_one]
  rw [heq, map_smul, h₁, smul_eq_mul, mul_one]

include hpos in
private theorem mean_mono {f g : BoundedFunctions X} (h : ∀ t, f.1 t ≤ g.1 t) : μ f ≤ μ g := by
  have hh := hpos (g - f) (fun t => sub_nonneg.mpr (h t))
  rwa [map_sub, sub_nonneg] at hh

include hpos h₁ in
private theorem mean_sq_le (f : BoundedFunctions X) : (μ f)^2 ≤ μ f.sq := by
  let c := μ f
  have h := hpos (f.sq - (2 * c) • f + BoundedFunctions.const (c^2)) fun t => by
    change 0 ≤ f.1 t ^ 2 - 2 * c * f.1 t + c^2
    nlinarith [sq_nonneg (f.1 t - c)]
  rw [map_add, map_sub, map_smul, smul_eq_mul, mean_const μ h₁] at h
  change 0 ≤ μ f.sq - (2 * c) * c + c^2 at h
  change c^2 ≤ μ f.sq
  linarith

end ScalarAverage

section BoundedCoefficients

variable {X A H : Type*} [AddGroup A] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The coefficient of `w` along an arbitrary displacement map, as a bounded function. -/
def coefficientAlong (ρ : Action A H) (w : H) (z : X → A) : BoundedFunctions X :=
  BoundedFunctions.ofBound (fun t => ⟪ρ.T (z t) w, w⟫_ℝ) (‖w‖^2) fun t => by
    simpa only [(ρ.T (z t)).norm_map, pow_two] using abs_real_inner_le_norm (ρ.T (z t) w) w

@[simp] theorem coefficientAlong_apply (ρ : Action A H) (w : H) (z : X → A) (t : X) :
    (coefficientAlong ρ w z).1 t = ⟪ρ.T (z t) w, w⟫_ℝ := rfl

private def blockNorm (ρ : Action A H) (w : H) (s : Finset (ℕ × ℕ))
    (z : ℕ × ℕ → X → A) : BoundedFunctions X :=
  BoundedFunctions.ofBound (fun t => ‖∑ p ∈ s, ρ.T (z p t) w‖) ((s.card : ℝ) * ‖w‖) fun t => by
    rw [abs_of_nonneg (norm_nonneg _)]
    simpa only [LinearIsometryEquiv.norm_map, sum_const, nsmul_eq_mul] using
      norm_sum_le s (fun p => ρ.T (z p t) w)

@[simp] private theorem blockNorm_apply (ρ : Action A H) (w : H) (s : Finset (ℕ × ℕ))
    (z : ℕ × ℕ → X → A) (t : X) :
    (blockNorm ρ w s z).1 t = ‖∑ p ∈ s, ρ.T (z p t) w‖ := rfl

end BoundedCoefficients

/-- In a block of midpoint pairs, only terms with equal gaps survive in the averaged Gram sum. -/
private theorem mean_block_sq_le {X A H : Type*} [AddCommGroup A] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (ρ : Action A H) (w : H) (M m : ℕ)
    (z : ℕ × ℕ → X → A) (μ : BoundedFunctions X →ₗ[ℝ] ℝ)
    (hnorm : μ (BoundedFunctions.const 1) = 1)
    (heq : ∀ p ∈ pairs M m, ∀ q ∈ pairs M m, gap p = gap q → ∀ t, z p t = z q t)
    (hne : ∀ p ∈ pairs M m, ∀ q ∈ pairs M m, gap p ≠ gap q →
      μ (coefficientAlong ρ w (fun t => z p t - z q t)) = 0) :
    μ (blockNorm ρ w (pairs M m) z).sq ≤ 2 * ((pairs M m).card : ℝ) * ‖w‖^2 := by
  let s := pairs M m
  let F (p q : ℕ × ℕ) := coefficientAlong ρ w (fun t => z p t - z q t)
  have hGram : (blockNorm ρ w s z).sq = ∑ p ∈ s, ∑ q ∈ s, F p q := by
    apply BoundedFunctions.ext
    intro t
    rw [BoundedFunctions.sq_apply, blockNorm_apply, ← real_inner_self_eq_norm_sq, sum_inner]
    simp only [inner_sum, BoundedFunctions.sum_apply, F, coefficientAlong_apply, inner_translate_sub]
  change μ (blockNorm ρ w s z).sq ≤ 2 * (s.card : ℝ) * ‖w‖^2
  rw [hGram, map_sum]
  calc
    _ = ∑ p ∈ s, ∑ q ∈ s, if gap p = gap q then ‖w‖^2 else 0 := by
      refine sum_congr rfl fun p hp => ?_
      rw [map_sum]
      refine sum_congr rfl fun q hq => ?_
      split_ifs with hd
      · have hf : F p q = BoundedFunctions.const (‖w‖^2) := by
          apply BoundedFunctions.ext
          intro t
          simp only [F, coefficientAlong_apply, heq p hp q hq hd t, sub_self, ρ.zero_apply,
            real_inner_self_eq_norm_sq, BoundedFunctions.const_apply]
        rw [hf, mean_const μ hnorm]
      · exact hne p hp q hq hd
    _ ≤ ∑ p ∈ s, 2 * ‖w‖^2 := by
      refine sum_le_sum fun p hp => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_gap_le_two hp) (sq_nonneg _)
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

section Estimate

variable {E : Subfield ℝ} {K G H : Type*} [CommRing K] [Algebra E K] [Group G]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (ρ : Action K H) (w : H) (a : K)
  (U : G →* K) (rotation : UnitInterval E → G)
  (μ : BoundedFunctions (UnitInterval E) →ₗ[ℝ] ℝ)
  (htrace : ∀ t, U (rotation t) + U (rotation t)⁻¹ = algebraMap E K (2 * (t : E)))
  (hrad : ∀ u x, ⟪ρ.T (U u * x) w, w⟫_ℝ = ⟪ρ.T x w, w⟫_ℝ)
  (hpos : ∀ f : BoundedFunctions (UnitInterval E), (∀ t, 0 ≤ f.1 t) → 0 ≤ μ f)
  (hnorm : μ (BoundedFunctions.const 1) = 1)
  (hcancel : ∀ Q : E[X], 0 < Q.natDegree →
    μ (coefficientAlong ρ w (fun t : UnitInterval E => Q.eval (t : E) • a)) = 0)

include htrace hrad hpos hnorm hcancel

/-- At every number `M` of even powers of the parametrized rotation, the squared coefficient
is bounded by `2 ‖w‖⁴ / √M`. No normalization or completeness of the space is needed. -/
theorem coefficient_sq_le_of_polynomialCancellation (M : ℕ) (hM : 0 < M) :
    ⟪ρ.T a w, w⟫_ℝ ^ 2 ≤ 2 * Real.sqrt ((M : ℝ)⁻¹) * ‖w‖^4 := by
  let z (m : ℕ) (p : ℕ × ℕ) (t : UnitInterval E) : K :=
    U (rotation t ^ m) * ((tracePolynomial E (gap p)).eval (t : E) • a)
  let F (m : ℕ) := blockNorm ρ w (pairs M m) (z m)
  have hF (m : ℕ) : (μ (F m))^2 ≤ 2 * ((pairs M m).card : ℝ) * ‖w‖^2 := by
    refine (mean_sq_le μ hpos hnorm (F m)).trans (mean_block_sq_le ρ w M m (z m) μ hnorm ?_ ?_)
    · intro p _ q _ heq t
      simp only [z, heq]
    · intro p _ q _ hne
      let Q := tracePolynomial E (gap p) - tracePolynomial E (gap q)
      have hsub (t : UnitInterval E) : z m p t - z m q t = U (rotation t ^ m) * (Q.eval (t : E) • a) := by
        simp only [z, Q, eval_sub, sub_smul, mul_sub]
      have hcoeff : coefficientAlong ρ w (fun t => z m p t - z m q t) =
          coefficientAlong ρ w (fun t : UnitInterval E => Q.eval (t : E) • a) := by
        exact BoundedFunctions.ext fun t => by simp only [coefficientAlong_apply, hsub, hrad]
      rw [hcoeff]
      exact hcancel Q (tracePolynomial_sub_natDegree_pos hne)
  let c := ⟪ρ.T a w, w⟫_ℝ
  let S := ∑ m ∈ range (2 * M), μ (F m)
  have hpoint (t : UnitInterval E) : ((M : ℝ) * c)^2 ≤
      ‖w‖^3 * ∑ m ∈ range (2 * M), (F m).1 t := by
    let x (j : ℕ) := U (rotation t ^ (2 * j)) * a
    have hpair (m : ℕ) (p : ℕ × ℕ) (hp : p ∈ pairs M m) : x p.1 + x p.2 = z m p t := by
      have hm := (mem_filter.mp hp).2
      have huv : U (rotation t) * U (rotation t)⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel, map_one]
      have hf := pow_add_pow_eq_midpoint huv (htrace t) p
      simp only [x, z, map_pow, Algebra.smul_def]
      rw [← add_mul, hf, hm, mul_assoc]
    have hs : (∑ j ∈ range M, ∑ k ∈ range M, ρ.T (x j + x k) w) =
        ∑ m ∈ range (2 * M), ∑ p ∈ pairs M m, ρ.T (z m p t) w := by
      rw [← sum_pairs M (fun p => ρ.T (x p.1 + x p.2) w)]
      exact sum_congr rfl fun m _ => sum_congr rfl fun p hp => by rw [hpair m p hp]
    have hb := coefficient_sq_le_norm_pair_sum ρ (range M) x w c (fun j _ => hrad _ a)
    rw [card_range, hs] at hb
    refine hb.trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity) |>.trans_eq ?_)
    simp only [F, blockNorm_apply]
  have hav : ((M : ℝ) * c)^2 ≤ ‖w‖^3 * S := by
    have hh := mean_mono μ hpos (f := BoundedFunctions.const (((M : ℝ) * c)^2))
      (g := ‖w‖^3 • ∑ m ∈ range (2 * M), F m) fun t => by
        change ((M : ℝ) * c)^2 ≤ ‖w‖^3 * (∑ m ∈ range (2 * M), F m).1 t
        simpa only [BoundedFunctions.sum_apply] using hpoint t
    rwa [mean_const μ hnorm, map_smul, smul_eq_mul, map_sum] at hh
  let r := Real.sqrt ((M : ℝ)⁻¹)
  have hM₀ : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hr : r^2 = (M : ℝ)⁻¹ := Real.sq_sqrt (by positivity)
  have hcard : ∑ m ∈ range (2 * M), ((pairs M m).card : ℝ) = (M : ℝ)^2 := by
    exact_mod_cast sum_card_pairs M
  have hsum : S ≤ (M : ℝ)^2 * (2 * r * ‖w‖) := by
    have hS₀ : 0 ≤ S := sum_nonneg fun m _ => hpos _ fun t => norm_nonneg _
    apply (sq_le_sq₀ hS₀ (by positivity)).mp
    calc
      _ ≤ (2 * (M : ℝ)) * ∑ m ∈ range (2 * M), (μ (F m))^2 := by
        simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, card_range, Nat.cast_mul,
          Nat.cast_ofNat] using sum_mul_sq_le_sq_mul_sq (range (2 * M)) (fun _ => (1 : ℝ)) (fun m => μ (F m))
      _ ≤ (2 * (M : ℝ)) * ∑ m ∈ range (2 * M), 2 * ((pairs M m).card : ℝ) * ‖w‖^2 :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun m _ => hF m) (by positivity)
      _ = _ := by
        rw [← sum_mul, ← mul_sum, hcard]
        simp only [mul_pow, hr]
        field_simp
  apply le_of_mul_le_mul_left (a := (M : ℝ)^2) _ (by positivity)
  calc
    (M : ℝ)^2 * c^2 = ((M : ℝ) * c)^2 := (mul_pow _ _ _).symm
    _ ≤ ‖w‖^3 * S := hav
    _ ≤ ‖w‖^3 * ((M : ℝ)^2 * (2 * r * ‖w‖)) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by change _ = (M : ℝ)^2 * (2 * r * ‖w‖^4); ring

/-- A radial translation coefficient at `a` vanishes if its scalar average
along `a` times every nonconstant polynomial is zero. The hypothesis is
normally supplied for `a ≠ 0`; the estimate itself does not require this. -/
theorem coefficient_eq_zero_of_polynomialCancellation : ⟪ρ.T a w, w⟫_ℝ = 0 := by
  have hinv : Tendsto (fun M : ℕ => (M : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hinv
  have hlim : Tendsto (fun M : ℕ => 2 * Real.sqrt ((M : ℝ)⁻¹) * ‖w‖^4) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero, mul_zero, zero_mul] using
      ((tendsto_const_nhds (x := (2 : ℝ))).mul hsqrt).mul (tendsto_const_nhds (x := ‖w‖^4))
  have h : ⟪ρ.T a w, w⟫_ℝ ^ 2 ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hlim (eventually_atTop.2 ⟨1, fun M hM =>
      coefficient_sq_le_of_polynomialCancellation ρ w a U rotation μ htrace hrad hpos hnorm hcancel M (by omega)⟩)
  exact sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _))

end Estimate

end

end HN.Orbit.Midpoint
