import Submission.E773.AngularTail

/-! # Integrated high-alias tail on the unit circle

After alias transposition the derivative is independent of the denominator index. Apply
`angularTail_le` at each base frequency and integrate against the unshifted Fourier mass.
Finite Parseval produces the normalized fourth energy of the derivatives. For a unit-bounded
state supported on `[1,N]` this energy is at most one, on *any* finite set of shifts.

All integrals below use ordinary `volume` on `T = AddCircle 1`: at period one this is exactly
Mathlib's probability Haar measure. No quadrature or transposition identity is assumed here.
-/

namespace E773
noncomputable section
open MeasureTheory
open scoped BigOperators ComplexConjugate

/-- For the unit period the standard volume already is probability Haar measure. -/
theorem volume_eq_haar_T : (volume : Measure T) = AddCircle.haarAddCircle := by
  simpa only [ENNReal.ofReal_one, one_smul] using (AddCircle.volume_eq_smul_haarAddCircle (T := 1))

private theorem integral_poly (S : Finset ℤ) (F : CF) :
    (∫ x : T, ‖∑ n ∈ S, F n * e ((-n) • x)‖ ^ 2) = ∑ n ∈ S, ‖F n‖ ^ 2 := by
  let P : C(T, ℂ) := ∑ n ∈ S, F n • fourier (-n)
  have hP (x : T) : P x = ∑ n ∈ S, F n * e ((-n) • x) := by
    simp only [P, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]; rfl
  have hv := (orthonormal_fourier (T := 1)).comp (fun n : ℤ => -n) neg_injective
  have h := hv.inner_sum F F S
  have h' : inner ℂ (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ P)
      (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ P) = ∑ n ∈ S, conj (F n) * F n := by
    simpa only [P, map_sum, map_smul, Function.comp_apply, fourierLp] using h
  rw [ContinuousMap.inner_toLp, ← volume_eq_haar_T] at h'
  simp_rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hP, ← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq] at h'
  rw [integral_complex_ofReal, ← Complex.ofReal_sum] at h'
  exact Complex.ofReal_inj.mp h'

/-- Exact (period-one probability Haar) Parseval for the box-normalized transform. -/
theorem integral_norm_hat_sq (N : ℕ) (F : CF) :
    (∫ x : T, ‖hat N F x‖ ^ 2) = (∑ n ∈ box N, ‖F n‖ ^ 2) / (N : ℝ)^2 := by
  simp only [hat, norm_div, Complex.norm_natCast, div_pow, integral_div, integral_poly]

@[fun_prop] theorem continuous_hat (N : ℕ) (F : CF) : Continuous (hat N F) := by
  change Continuous (fun x : T => (∑ n ∈ box N, F n * fourier (-n) x) / (N : ℂ))
  fun_prop

namespace AliasTail

/-- The real multiplicative derivative viewed as complex Fourier input. -/
def derivative (z : RF) (g : ℤ) : CF := fun n => ((z (n+g) * z n : ℝ) : ℂ)

/-- The normalized squared `ℓ²` mass used by the angular sieve. -/
def mass (N : ℕ) (F : CF) : ℝ := (∑ n ∈ box N, ‖F n‖^2) / (N : ℝ)

theorem W_eq_hat (N : ℕ) (z : RF) (g : ℤ) : W N z g = hat N (derivative z g) := rfl

theorem mass_nonneg (N : ℕ) (F : CF) : 0 ≤ mass N F := by unfold mass; positivity

private theorem derivative_norm_sq (z : RF) (g n : ℤ) :
    ‖derivative z g n‖ ^ 2 = (z (n+g)) ^ 2 * (z n)^2 := by
  simp [derivative, Complex.norm_real, Real.norm_eq_abs, mul_pow]

/-- In the original real-valued notation, `mass` of a derivative is its `l2sq`. -/
theorem mass_derivative_eq_l2sq (N : ℕ) (z : RF) (g : ℤ) :
    mass N (derivative z g) = l2sq N (fun n => z (n+g) * z n) := by
  simp only [mass, derivative_norm_sq, l2sq, mean, mul_pow]

private theorem sum_sq_le_of_supp (S H : Finset ℤ) (z : RF) (hs : supp S z) :
    (∑ n ∈ H, (z n)^2) ≤ ∑ n ∈ S, (z n)^2 := by
  calc
    _ = ∑ n ∈ H.filter (· ∈ S), (z n)^2 := by
      apply (Finset.sum_filter_of_ne _).symm
      intro n _ hn
      by_contra h
      simp [hs n h] at hn
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun _ hn => (Finset.mem_filter.mp hn).2)
      (fun n _ _ => sq_nonneg (z n))

private theorem l2sq_nonneg' (N : ℕ) (z : RF) : 0 ≤ l2sq N z := by unfold l2sq mean; positivity

theorem derivative_mass_le (N : ℕ) (z : RF) (B : ℝ) (hz : ∀ n, |z n| ≤ B) (g : ℤ) :
    mass N (derivative z g) ≤ B^2 * l2sq N z := by
  unfold mass l2sq mean
  rw [← mul_div_assoc, Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine Finset.sum_le_sum fun n _ => ?_
  rw [derivative_norm_sq]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hz (n+g)) 2

/-- Summing the derivative mass over any finite shift set costs at most the square of
the input mass. Translating the shift set injectively is what avoids a box-cardinality loss. -/
theorem sum_derivative_mass_le (N : ℕ) (z : RF) (hs : supp (box N) z) (G : Finset ℤ) :
    (∑ g ∈ G, mass N (derivative z g)) / (N : ℝ) ≤ (l2sq N z)^2 := by
  let S := ∑ n ∈ box N, (z n)^2
  have hshift (n : ℤ) : (∑ g ∈ G, (z (n+g))^2) ≤ S := by
    have h := sum_sq_le_of_supp (box N) (G.image (n + ·)) z hs
    rwa [Finset.sum_image (add_right_injective n).injOn] at h
  have hsum : (∑ g ∈ G, ∑ n ∈ box N, (z (n+g))^2 * (z n)^2) ≤ S^2 := by
    rw [Finset.sum_comm]
    calc
      _ = ∑ n ∈ box N, (∑ g ∈ G, (z (n+g))^2) * (z n)^2 := by simp only [Finset.sum_mul]
      _ ≤ ∑ n ∈ box N, S * (z n)^2 := Finset.sum_le_sum fun n _ =>
        mul_le_mul_of_nonneg_right (hshift n) (sq_nonneg _)
      _ = S^2 := by rw [← Finset.mul_sum, sq]
  calc
    _ = (∑ g ∈ G, ∑ n ∈ box N, (z (n+g))^2 * (z n)^2) / (N : ℝ)^2 := by
      simp only [mass, derivative_norm_sq, ← Finset.sum_div, div_div, ← sq]
    _ ≤ S^2 / (N : ℝ)^2 := div_le_div_of_nonneg_right hsum (sq_nonneg _)
    _ = _ := by simp only [l2sq, mean, S, div_pow]

/-- Normalized fourth moment of the `ℓ²` norms of the multiplicative derivatives. -/
theorem derivative_fourth_energy_le (N : ℕ) (z : RF) (hs : supp (box N) z)
    (B : ℝ) (hz : ∀ n, |z n| ≤ B) (G : Finset ℤ) :
    (∑ g ∈ G, (mass N (derivative z g))^2) / (N : ℝ) ≤ B^2 * (l2sq N z)^3 := by
  calc
    _ ≤ (∑ g ∈ G, (B^2 * l2sq N z) * mass N (derivative z g)) / (N : ℝ) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      refine Finset.sum_le_sum fun g _ => ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_right (derivative_mass_le N z B hz g) (mass_nonneg _ _)
    _ = (B^2 * l2sq N z) * ((∑ g ∈ G, mass N (derivative z g)) / (N : ℝ)) := by
      rw [← Finset.mul_sum, mul_div_assoc]
    _ ≤ (B^2 * l2sq N z) * (l2sq N z)^2 := mul_le_mul_of_nonneg_left
      (sum_derivative_mass_le N z hs G) (mul_nonneg (sq_nonneg _) (l2sq_nonneg' N z))
    _ = _ := by ring

/-- For a unit-bounded input on `[1,N]`, the fourth energy is at most one, with no
restriction at all on which finite set of shifts is used. -/
theorem derivative_fourth_energy_le_one (N : ℕ) (hN : 0 < N) (z : RF) (hs : supp (pos N) z)
    (hz : ∀ n, |z n| ≤ 1) (G : Finset ℤ) :
    (∑ g ∈ G, (mass N (derivative z g))^2) / (N : ℝ) ≤ 1 := by
  have hsub : pos N ⊆ box N := by
    intro n hn
    simp only [pos, box, Finset.mem_Icc] at hn ⊢
    omega
  have hs' : supp (box N) z := fun n hn => hs n fun hp => hn (hsub hp)
  have h₁ : l2sq N z ≤ 1 := by
    apply (div_le_one (by exact_mod_cast hN : 0 < (N : ℝ))).2
    calc
      _ ≤ ∑ n ∈ pos N, (z n)^2 := sum_sq_le_of_supp _ _ z hs
      _ ≤ ∑ _n ∈ pos N, (1 : ℝ) := Finset.sum_le_sum fun n _ => by
        simpa using pow_le_pow_left₀ (abs_nonneg _) (hz n) 2
      _ = _ := by simp [pos, Int.card_Icc]
  exact (derivative_fourth_energy_le N z hs' 1 hz G).trans (by
    simpa using pow_le_pow_left₀ (l2sq_nonneg' N z) h₁ 3)

/-- Exchange the finite angle and shift sums with Haar integration. The grid set `E i`
may depend arbitrarily on `i`; empty angle families use the convention of `E773.avg`. -/
theorem avg_sum_integral_eq {ι κ : Type*} (A : Finset ι) (E : ι → Finset T) (G : Finset κ)
    (N : ℕ) (F : κ → CF) :
    avg A (fun i => ∑ g ∈ G, ∑ v ∈ E i, ∫ x : T,
      ‖hat N (F g) x‖^2 * ‖hat N (F g) (x+v)‖^2) =
      ∑ g ∈ G, ∫ x : T, ‖hat N (F g) x‖^2 * avg A
        (fun i => ∑ v ∈ E i, ‖hat N (F g) (x+v)‖^2) := by
  unfold avg
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp_rw [← mul_div_assoc, Finset.mul_sum, integral_div]
  congr 1
  have hint (v : T) : Integrable (fun x : T => ‖hat N (F g) x‖^2 * ‖hat N (F g) (x+v)‖^2) := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    fun_prop
  rw [integral_finsetSum A (fun i _ => integrable_finsetSum (E i) (fun v _ => hint v))]
  exact Finset.sum_congr rfl fun i _ => (integral_finsetSum (E i) (fun v _ => hint v)).symm

end AliasTail

section Averaging

open AliasTail

variable {ι : Type*} (A : Finset ι) (den : ι → ℕ) (N R Q : ℕ)
    (hN : 0 < N) (hR : R^4 ≤ N) (hden : ∀ i ∈ A, 0 < den i ∧ den i ≤ R)
    (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hcount : ∀ q : ℕ, Q < q → q ≤ R →
      ((A.filter (fun i => q ∣ den i)).card : ℝ) ≤ ρ*A.card)

include hN hR hden hρ hcount

/-- A single fixed Fourier input, independent of the denominator index. Parseval on the
unshifted factor contributes a further `1/N` beyond the squared normalized mass. -/
theorem integral_angularTail_le (F : CF) :
    (∫ x : T, ‖hat N F x‖^2 * avg A (fun i =>
      ∑ v ∈ (torsionGrid (den i)).filter (Q < addOrderOf ·), ‖hat N F (x+v)‖^2)) ≤
      4*ρ*((mass N F)^2 / (N : ℝ)) := by
  calc
    _ ≤ ∫ x : T, ‖hat N F x‖^2 * (ρ*(4*(∑ n ∈ box N, ‖F n‖^2)/(N : ℝ))) := by
      refine integral_mono ?_ ?_ (fun x => mul_le_mul_of_nonneg_left
        (angularTail_le A den N R Q hN hR hden ρ hρ hcount F x) (sq_nonneg _))
      · apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
        unfold avg
        fun_prop
      · apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
        fun_prop
    _ = _ := by
      rw [integral_mul_const, integral_norm_hat_sq]
      unfold mass
      ring

/-- Energy form of the integrated alias tail, for any finite family of complex inputs. -/
theorem sum_integral_angularTail_le {κ : Type*} (G : Finset κ) (F : κ → CF) :
    (∑ g ∈ G, ∫ x : T, ‖hat N (F g) x‖^2 * avg A (fun i =>
      ∑ v ∈ (torsionGrid (den i)).filter (Q < addOrderOf ·), ‖hat N (F g) (x+v)‖^2)) ≤
      4*ρ*((∑ g ∈ G, (mass N (F g))^2)/(N : ℝ)) := by
  calc
    _ ≤ ∑ g ∈ G, 4*ρ*((mass N (F g))^2 / (N : ℝ)) := Finset.sum_le_sum fun g _ =>
      integral_angularTail_le A den N R Q hN hR hden ρ hρ hcount (F g)
    _ = _ := by rw [← Finset.mul_sum, ← Finset.sum_div]

/-- The integrated high-order alias tail of a bounded slot after transposition, for any
finite set `G` of free shifts (in particular `G = box (2*N)`). -/
theorem integratedAliasTail_le (z : RF) (hs : supp (pos N) z) (hz : ∀ n, |z n| ≤ 1)
    (G : Finset ℤ) :
    (∑ g ∈ G, ∫ x : T, ‖W N z g x‖^2 * avg A (fun i =>
      ∑ v ∈ (torsionGrid (den i)).filter (Q < addOrderOf ·), ‖W N z g (x+v)‖^2)) ≤ 4*ρ := by
  simp only [W_eq_hat]
  apply (sum_integral_angularTail_le A den N R Q hN hR hden ρ hρ hcount G (derivative z)).trans
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (derivative_fourth_energy_le_one N hN z hs hz G)
    (by positivity : 0 ≤ 4*ρ)

/-- Same estimate in the order of the transposed formula: average outside the sum of
Haar two-frequency correlations on the high-order torsion grids. -/
theorem avg_integratedAliasTail_le (z : RF) (hs : supp (pos N) z) (hz : ∀ n, |z n| ≤ 1)
    (G : Finset ℤ) :
    avg A (fun i => ∑ g ∈ G, ∑ v ∈ (torsionGrid (den i)).filter (Q < addOrderOf ·),
      ∫ x : T, ‖W N z g x‖^2 * ‖W N z g (x+v)‖^2) ≤ 4*ρ := by
  exact (avg_sum_integral_eq A (fun i => (torsionGrid (den i)).filter (Q < addOrderOf ·))
    G N (derivative z)).le.trans (integratedAliasTail_le A den N R Q hN hR hden ρ hρ hcount z hs hz G)

/-- With the angle average outermost and the alias sum inside the integral, as on the
right side of the transposed inequality. -/
theorem avg_integratedAliasTail_mul_sum_le (z : RF) (hs : supp (pos N) z) (hz : ∀ n, |z n| ≤ 1)
    (G : Finset ℤ) :
    avg A (fun i => ∑ g ∈ G, ∫ x : T, ‖W N z g x‖^2 *
      ∑ v ∈ (torsionGrid (den i)).filter (Q < addOrderOf ·), ‖W N z g (x+v)‖^2) ≤ 4*ρ := by
  apply le_trans (le_of_eq ?_) (avg_integratedAliasTail_le A den N R Q hN hR hden ρ hρ hcount z hs hz G)
  apply congrArg (avg A)
  funext i
  refine Finset.sum_congr rfl fun g _ => ?_
  simp_rw [Finset.mul_sum]
  apply integral_finsetSum
  intro v _
  simp only [W_eq_hat]
  apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
  fun_prop

end Averaging

end
end E773
