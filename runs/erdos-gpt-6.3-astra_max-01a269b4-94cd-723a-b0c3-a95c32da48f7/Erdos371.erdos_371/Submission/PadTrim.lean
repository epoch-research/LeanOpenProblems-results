import Submission.Crowding
import Submission.Heavy
import Submission.PadSlots
import Submission.PadResidue

/-!
# Trimming the auxiliary divisor law

For a given mass loss choose `K` large but **fixed**; only then take `v` large.
Thus the total cost of the individual dyadic slots will be bounded uniformly
in `v`, apart from the square root of the prime mass in the walk estimate.
-/
noncomputable section
namespace ET.Pad
open Finset Real Filter

lemma keep_range (v K : ℝ) (x : ℕ) (S : Finset ℕ) :
    0 ≤ keep v K x S ∧ keep v K x S ≤ 1 := by unfold keep; split <;> norm_num

lemma keep_periodic (v K : ℝ) : Function.Periodic (keep v K) (period (pool v)) := by
  intro x
  funext S
  have h := periodic_of_dvd_post (v := v) x
  simp only [keep, crowd, light, post_periodic _ x, h]
  congr
where
  periodic_of_dvd_post {v : ℝ} : Function.Periodic (post (small v)) (period (pool v)) := by
    have h : period (small v) ∣ period (pool v) := period_sub subset_union_left
    obtain ⟨k,hk⟩ := h
    rw [hk, Nat.mul_comm, ← Nat.nsmul_eq_mul]
    exact (post_periodic _).nsmul k

lemma nonneg_crowd (Q : Finset ℕ) (x : ℕ) (S : Finset ℕ) : 0 ≤ crowd Q x S :=
  sum_nonneg fun _ _ ↦ mul_nonneg (post_nonneg ..) (close_nonneg _)

/-- Pointwise Markov inequality for the union of the three bad events. -/
lemma lost_le {v K : ℝ} (hv : 100 ≤ v) (hK : 1 ≤ K) (x : ℕ) {S : Finset ℕ}
    (hS : S ∈ (pool v).powerset) :
    1 - keep v K x S ≤ 1/(K*v^12) * size S + (v^12/K)*crowd (pool v) x S + heavy v x S := by
  classical
  have h₁ : 0 ≤ 1/(K*v^12) * size S :=
    mul_nonneg (by positivity) (size_nonneg ((pool_safe hv).sub (mem_powerset.mp hS)))
  have h₂ := mul_nonneg (by positivity : 0 ≤ v^12/K) (nonneg_crowd (pool v) x S)
  have h₃ : 0 ≤ heavy v x S := by unfold heavy; split <;> norm_num
  unfold keep
  split
  · linarith only [h₁, h₂, h₃]
  next hn =>
    by_cases ha : size S ≤ K*v^12
    · by_cases hb : crowd (pool v) x S ≤ K/v^12
      · have hh : heavy v x S = 1 := if_neg fun h ↦ hn ⟨ha,hb,h⟩
        linarith only [hh, h₁, h₂]
      · have h := mul_le_mul_of_nonneg_left (not_le.mp hb).le (by positivity : 0 ≤ v^12/K)
        rw [div_mul_div_cancel₀ (by positivity : K ≠ 0), div_self (by positivity)] at h
        linarith only [h₁, h₃, h]
    · have h := mul_le_mul_of_nonneg_left (not_le.mp ha).le (by positivity : 0 ≤ 1/(K*v^12))
      rw [div_mul_cancel₀ _ (by positivity)] at h
      linarith only [h, h₂, h₃]

lemma small_loss {δ : ℝ} (hδ : 0 < δ) : ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ v : ℝ in atTop,
    mean (pool v) (fun x S ↦ 1 - keep v K x S) ≤ δ := by
  obtain ⟨C₁, hC₁, hsize⟩ := pool_mean_size
  obtain ⟨C₂, hC₂, hcrowd⟩ := mean_crowd
  let K := max 1 ((C₁+C₂)/(δ/2))
  have hK : 1 ≤ K := le_max_left ..
  have hk : (C₁+C₂)/K ≤ δ/2 := by
    rw [div_le_iff₀' (by positivity)]
    exact (div_le_iff₀ (by positivity : 0 < δ/2)).mp (le_max_right ..)
  refine ⟨K,hK,?_⟩
  filter_upwards [eventually_ge_atTop (100:ℝ), hsize, heavy_rare (half_pos hδ)] with v hv h₁ h₃
  refine (mean_mono (pool_safe hv) (fun x _ hS ↦ lost_le hv hK x hS)).trans ?_
  rw [mean_add, mean_add, mul_mean, mul_mean]
  calc
    _ ≤ 1/(K*v^12) * (C₁ * v^12) + (v^12/K)*(C₂/v^12) + δ/2 :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity))
        (mul_le_mul_of_nonneg_left (hcrowd v hv) (by positivity))) h₃
    _ = (C₁+C₂)/K + δ/2 := by field_simp
    _ ≤ δ := by linarith

lemma cop_shifts {v : ℝ} (hv : 100 ≤ v) : Nat.Coprime (period (pool v)) (period (shifts v)) := by
  have h₁ : 1 ≤ v := by linarith
  refine Nat.Coprime.prod_left fun q hq ↦ Nat.Coprime.prod_right fun p hp ↦ ?_
  apply ((pool_safe hv).prime q hq).coprime_iff_not_dvd.mpr
  rw [Nat.dvd_prime (prime_of_mem hp)]
  refine not_or.mpr ⟨((pool_safe hv).prime q hq).ne_one, ?_⟩
  rcases mem_union.mp hq with hq'|hq'
  · have hqv := ((mem_primes (by have := A_pos; positivity)).mp hq').1.2
    have hpv := ((mem_primes (exp_pos _).le).mp hp).1.1
    exact (Nat.cast_lt.mp ((hqv.trans (exp_le_exp.mpr
      (le_self_pow₀ h₁ (by decide : (2:ℕ) ≠ 0)))).trans_lt hpv)).ne
  · exact ((Nat.coprime_primes (prime_of_mem hp) (prime_of_mem hq')).mp
      ((PR.coprime_large h₁ hp subset_rfl).of_dvd_right (dvd_period hq'))).symm

/-- The trimmed law has all of the properties used by the graph argument. -/
theorem trim_exists {δ : ℝ} (hδ : 0 < δ) : ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ v : ℝ in atTop,
    ∀ L : ℕ, (L:ℝ) ≤ 2*v^24 →
    Trim (shifts v) (pool v) (keep v K) (slots v K) L (K/v^12) δ := by
  obtain ⟨K,hK,h⟩ := small_loss hδ
  refine ⟨K,hK,?_⟩
  filter_upwards [eventually_ge_atTop (100:ℝ), h] with v hv hkeep
  intro L hL
  refine ⟨pool_safe hv, cop_shifts hv, keep_range v K, keep_periodic v K, hkeep,
    keep_slots hv hK, keep_thin hv hK, ?_⟩
  intro s hs x a
  calc
    _ ≤ (2*v^24)*(1/v^50) := mul_le_mul hL (keep_residue hv K s hs x a)
      (sum_nonneg fun _ _ ↦ mul_nonneg (post_nonneg ..) (keep_range ..).1) (by positivity)
    _ ≤ K/v^12 := by
      have h1 : 1 ≤ v := by linarith
      have h2 : 2 ≤ v^14 := (show 2 ≤ v by linarith).trans (le_self_pow₀ h1 (by decide))
      field_simp
      nlinarith only [hK, h2]

end ET.Pad
