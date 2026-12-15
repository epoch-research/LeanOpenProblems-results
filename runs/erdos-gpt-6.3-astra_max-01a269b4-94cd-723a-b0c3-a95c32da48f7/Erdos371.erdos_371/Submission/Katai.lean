import Submission.Setup
import Submission.Primes
import Submission.KTMoment

/-!
# Kátai's criterion for approximate shift eigenfunctions

Choose a fixed prime set with large reciprocal mass. Replacing the mass by the
number of prime hits costs little by the variance bound. In the hit-weighted
sum, stability removes the prime from `f`, leaving the second moment of the
prime dilates of `g`. Only after fixing the primes do we choose the tolerance
for the approximate shift relation.
-/

noncomputable section
namespace ET
open Finset Real Filter
namespace KT

lemma mass_choice (ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℝ, 1 ≤ mass (primes 0 R) ∧ 32 ≤ mass (primes 0 R) * ε^2 := by
  have hlog := (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop
    (max 1 (32/ε^2) + 1)
  obtain ⟨R, hR, h⟩ := ((eventually_ge_atTop (2:ℝ)).and hlog).exists
  have hmass : max 1 (32/ε^2) ≤ mass (primes 0 R) := by
    change max 1 (32/ε^2) + 1 ≤ log (log R) at h
    linarith only [h, EP.mass_lower R hR]
  exact ⟨R, (le_max_left _ _).trans hmass,
    (div_le_iff₀ (by positivity : 0 < ε^2)).mp ((le_max_right _ _).trans hmass)⟩

lemma step_choice (z : ℂ) (s : Finset ℕ) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ᶠ N : ℝ in atTop, 0 ≤ N ∧ 1 ≤ N*τ ∧
      N*τ * totalCost z s ≤ 2*N ∧ 4*(s.card:ℝ)^2 ≤ 2*N := by
  have hD := totalCost_nonneg z s
  let τ := 1 / (1 + totalCost z s)
  have hτ : 0 < τ := by dsimp only [τ]; positivity
  have hc : τ * totalCost z s ≤ 1 := by
    dsimp only [τ]
    rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
    exact le_add_of_nonneg_left zero_le_one
  refine ⟨τ, hτ, ?_⟩
  filter_upwards [eventually_ge_atTop (1/τ), eventually_ge_atTop (2*(s.card:ℝ)^2)]
    with N hNτ hcard
  have hN := (by positivity : 0 ≤ 2*(s.card:ℝ)^2).trans hcard
  refine ⟨hN, (div_le_iff₀ hτ).mp hNτ, ?_, by linarith only [hcard]⟩
  rw [mul_assoc]
  exact (mul_le_of_le_one_right hN hc).trans (by linarith only [hN])

/-- The hit-weighted sum and the error each take at most half the allowed bound. -/
lemma half_bound {N H ε E x : ℝ} (hN : 0 ≤ N) (hε : 0 < ε) (hH : 1 ≤ H)
    (hlarge : 32 ≤ H*ε^2) (hE : E ≤ 2*N) (hx : x^2 ≤ 2*N * (2*N*H + E)) :
    x ≤ H*(ε*N)/2 := by
  have hH₀ := zero_lt_one.trans_le hH
  apply le_of_sq_le_sq _ (by positivity)
  calc
    x^2 ≤ _ := hx
    _ ≤ 2*N * (2*N*H + 2*N*H) := by
      have he := hE.trans (le_mul_of_one_le_right (by positivity) hH)
      gcongr
    _ = 32 * (N^2*H/4) := by ring
    _ ≤ H*ε^2 * (N^2*H/4) := mul_le_mul_of_nonneg_right hlarge (by positivity)
    _ = _ := by ring

end KT

open KT in
/-- A stable one-bounded sequence is orthogonal to approximate eigenfunctions
of the shift with a fixed irrational eigenvalue. -/
theorem katai (z : ℂ) (hz : ‖z‖ = 1) (hirr : ∀ q : ℕ, 0 < q → z^q ≠ 1)
    (ε : ℝ) (hε : 0 < ε) : ∃ (τ R : ℝ), 0 < τ ∧ ∀ᶠ N : ℝ in Filter.atTop,
    ∀ f : ℕ → ℝ, OneBounded f → Stable R f →
    ∀ g : ℕ → ℂ, (∀ n, ‖g n‖ ≤ 1) → (∀ n, ‖g (n+1) - z * g n‖ ≤ τ) →
    ‖∑ n ∈ dyad N, (f n : ℂ) * g n‖ ≤ ε * N := by
  obtain ⟨R, hH, hlarge⟩ := mass_choice ε hε
  let s := primes 0 R
  have hs : ∀ p ∈ s, Nat.Prime p := fun _ hp ↦ prime_of_mem hp
  obtain ⟨τ, hτ, hparam⟩ := step_choice z s
  refine ⟨τ, R, hτ, ?_⟩
  filter_upwards [hparam] with N hparam
  obtain ⟨hN, hNτ, hcost, hcard⟩ := hparam
  intro f hf hstable g hg hstep
  have hfp : ∀ p ∈ s, ∀ m, f (p*m) = f m := fun p hp ↦
    hstable p (hs p hp) ((mem_primes le_rfl).mp hp).1.2
  let u : ℕ → ℂ := fun n ↦ (f n:ℂ) * g n
  have hu (n : ℕ) : ‖u n‖ ≤ 1 := by
    dsimp only [u]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_one₀ (hf n) (norm_nonneg _) (hg n)
  let S := ∑ n ∈ dyad N, u n
  let A := ∑ n ∈ dyad N, (hits s n:ℂ) * u n
  have hA : ‖A‖ ≤ mass s * (ε*N)/2 := half_bound hN hε hH hlarge hcost
    (hit_bound hz hirr hN hτ hNτ hs hf hfp hg hstep)
  have hE : ‖A - (mass s:ℂ) * S‖ ≤ mass s * (ε*N)/2 :=
    half_bound hN hε hH hlarge hcard (hit_error hN hs hu)
  have hm : 0 < mass s := zero_lt_one.trans_le hH
  apply (mul_le_mul_iff_right₀ hm).mp
  calc
    mass s * ‖S‖ = ‖(mass s:ℂ) * S‖ := by rw [norm_mul, Complex.norm_of_nonneg hm.le]
    _ ≤ ‖A‖ + ‖A - (mass s:ℂ) * S‖ := norm_le_norm_add_norm_sub _ _
    _ ≤ _ := (add_le_add hA hE).trans_eq (add_halves _)

end ET
