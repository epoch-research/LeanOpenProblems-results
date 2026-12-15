import Submission.BoseCounting

/-!
# Reduction of the prime-gap input to Chebyshev's theta or psi asymptotic

This file proves implications only: it does NOT prove the prime number theorem.
Mathlib provides the Chebyshev functions and `ψ-θ = O(√x)`, and we isolate the
remaining deep input precisely as `θ ~ id` or `ψ ~ id`.
-/

open Filter Finset Topology Asymptotics
open scoped Asymptotics

namespace BosePrimeGap

/-- If an interval contains no prime, the Chebyshev `θ` function is constant
on its endpoints. -/
lemma theta_eq_of_no_prime {x y : ℝ} (hyx : y ≤ x)
    (hno : ∀ p : ℕ, p.Prime → y < (p : ℝ) → (p : ℝ) ≤ x → False) :
    Chebyshev.theta x = Chebyshev.theta y := by
  rw [Chebyshev.theta_eq_sum_primesLE, Chebyshev.theta_eq_sum_primesLE]
  congr 1
  ext p
  simp only [Nat.mem_primesLE]
  constructor
  · rintro ⟨hpx, hp⟩
    have hpx' : (p : ℝ) ≤ x := (Nat.le_floor_iff' hp.ne_zero).mp hpx
    have hpy' : (p : ℝ) ≤ y := le_of_not_gt (fun h => hno p hp h hpx')
    exact ⟨(Nat.le_floor_iff' hp.ne_zero).mpr hpy', hp⟩
  · rintro ⟨hpy, hp⟩
    exact ⟨hpy.trans (Nat.floor_mono hyx), hp⟩

/-- The `θ(x)/x → 1` form of the prime number theorem implies primes in every
sufficiently large relative interval. -/
theorem relative_prime_gaps_of_theta_ratio
    (hθ : Tendsto (fun x : ℝ => Chebyshev.theta x / x) atTop (𝓝 1)) :
    BoseAsymptotic.RelativePrimeGaps := by
  intro ε hε
  let δ := min ε (1/2 : ℝ)
  have hδ : 0 < δ := lt_min hε (by norm_num)
  have hδhalf : δ ≤ (1/2 : ℝ) := min_le_right _ _
  have hδε : δ ≤ ε := min_le_left _ _
  let c := 1 - δ
  let η := δ / 4
  have hc : 0 < c := by dsimp [c]; linarith
  have hc1 : c ≤ 1 := by dsimp [c]; linarith
  have hη : 0 < η := by dsimp [η]; linarith
  have hcoeff : (1 + η) * c < 1 - η := by
    dsimp [c, η]
    nlinarith [sq_nonneg δ]
  have hcx : Tendsto (fun x : ℝ => c * x) atTop atTop :=
    tendsto_id.const_mul_atTop hc
  have hxlo := hθ.eventually_const_lt (show 1 - η < 1 by linarith)
  have hyhi := hcx.eventually (hθ.eventually_lt_const (show (1 : ℝ) < 1 + η by linarith))
  filter_upwards [hxlo, hyhi, eventually_ge_atTop (1 : ℝ)] with x hxlo hyhi hx
  have hxpos : 0 < x := by linarith
  have hypos : 0 < c*x := mul_pos hc hxpos
  have hlo : (1-η)*x < Chebyshev.theta x := (lt_div_iff₀ hxpos).mp hxlo
  have hhi : Chebyshev.theta (c*x) < (1+η)*(c*x) := (div_lt_iff₀ hypos).mp hyhi
  have hcoeffx := mul_lt_mul_of_pos_right hcoeff hxpos
  have htheta : Chebyshev.theta (c*x) < Chebyshev.theta x := by nlinarith
  have hcx_le : c*x ≤ x := by nlinarith
  have hprime : ∃ p : ℕ, p.Prime ∧ c*x < (p : ℝ) ∧ (p : ℝ) ≤ x := by
    by_contra h
    have hno : ∀ p : ℕ, p.Prime → c*x < (p : ℝ) → (p : ℝ) ≤ x → False := by
      intro p hp hlow hhigh
      exact h ⟨p, hp, hlow, hhigh⟩
    have hEq := theta_eq_of_no_prime hcx_le hno
    linarith
  obtain ⟨p, hp, hlow, hhigh⟩ := hprime
  refine ⟨p, hp, ?_, hhigh⟩
  have hscale : (1 - ε)*x ≤ c*x := by
    apply mul_le_mul_of_nonneg_right _ hxpos.le
    dsimp [c]
    linarith
  exact hscale.trans (le_of_lt hlow)

/-- Equivalent `θ ~ id` form of the reduction. -/
theorem relative_prime_gaps_of_theta_equiv
    (hθ : Chebyshev.theta ~[atTop] (id : ℝ → ℝ)) :
    BoseAsymptotic.RelativePrimeGaps := by
  apply relative_prime_gaps_of_theta_ratio
  have hne : ∀ᶠ x : ℝ in atTop, (id : ℝ → ℝ) x ≠ 0 :=
    (eventually_gt_atTop 0).mono fun _ h => ne_of_gt h
  exact (Asymptotics.isEquivalent_iff_tendsto_one hne).mp hθ

/-- The square root is `o(x)`, used to remove higher prime powers. -/
lemma sqrt_isLittleO_id : Real.sqrt =o[atTop] (id : ℝ → ℝ) := by
  have h := (Asymptotics.isLittleO_pow_pow_atTop_of_lt (𝕜 := ℝ) (p := 1) (q := 2)
    (by norm_num)).comp_tendsto Real.tendsto_sqrt_atTop
  apply h.congr'
  · exact Eventually.of_forall (by intro x; simp)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    simpa only [Function.comp_apply, id_eq] using Real.sq_sqrt hx

/-- `ψ ~ x` implies `θ ~ x` using Mathlib's `ψ-θ = O(√x)`. -/
theorem theta_equiv_of_psi_equiv
    (hψ : Chebyshev.psi ~[atTop] (id : ℝ → ℝ)) :
    Chebyshev.theta ~[atTop] (id : ℝ → ℝ) := by
  have hsmall : (Chebyshev.psi - Chebyshev.theta) =o[atTop] (id : ℝ → ℝ) :=
    Chebyshev.isBigO_psi_sub_theta_sqrt.trans_isLittleO sqrt_isLittleO_id
  have h := hψ.sub_isLittleO hsmall
  simpa only [sub_sub_cancel] using h

/-- The sole remaining analytic hypothesis can be stated as `ψ(x) ~ x`. -/
theorem liminf_ratio_ge_one_of_psi_equiv
    (hψ : Chebyshev.psi ~[atTop] (id : ℝ → ℝ)) {r : ℕ} (hr : 2 ≤ r) :
    (1 : ℝ) ≤ Filter.liminf
      (fun N : ℕ => (Erdos241.f N r : ℝ) / BoseAsymptotic.scale r N) atTop :=
  BoseCounting.liminf_ratio_ge_one_of_prime_gaps
    (relative_prime_gaps_of_theta_equiv (theta_equiv_of_psi_equiv hψ)) hr

#print axioms theta_eq_of_no_prime
#print axioms relative_prime_gaps_of_theta_ratio
#print axioms relative_prime_gaps_of_theta_equiv
#print axioms sqrt_isLittleO_id
#print axioms theta_equiv_of_psi_equiv
#print axioms liminf_ratio_ge_one_of_psi_equiv

end BosePrimeGap
