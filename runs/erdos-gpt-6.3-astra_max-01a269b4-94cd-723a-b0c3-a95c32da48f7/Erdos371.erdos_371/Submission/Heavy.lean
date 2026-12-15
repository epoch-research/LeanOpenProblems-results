import Submission.PadBands
import Submission.Primes

/-!
# Size and conditional mass of the auxiliary divisor

The expected size of any part of the divisor follows from its prior inclusion
probabilities. To control conditional mass, discount every available small
prime omitted from the divisor. The expected discount factors over primes and
is small by Mertens' estimate.
-/

noncomputable section
namespace ET
open Finset Real Filter

namespace HV
open Pad

variable {Q U : Finset ℕ} {q : ℕ}

/-- Weight omissions in `U` by `f`. The other coins retain total weight one. -/
lemma coin_omit (hU : U ⊆ Q) (w f : ℕ → ℝ) :
    (∑ S ∈ Q.powerset, coins Q w S * ∏ q ∈ U, if q ∈ S then 1 else f q) =
      ∏ q ∈ Q, (w q + (1 - w q) * (if q ∈ U then f q else 1)) := by
  let g := fun q ↦ if q ∈ U then f q else 1
  have he (S : Finset ℕ) : (∏ q ∈ U, if q ∈ S then 1 else f q) =
      ∏ q ∈ Q, if q ∈ S then 1 else g q := by
    refine prod_subset_one_on_sdiff hU ?_ ?_
    · intro q hq; simp [g, (mem_sdiff.mp hq).2]
    · intro q hq; simp [g, hq]
  simp_rw [he]
  rw [← coin_prod Q w (fun q ↦ (1 - w q) * g q)]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [coins, ← prod_mul_distrib]
  exact prod_congr rfl fun q _ ↦ by split_ifs <;> simp

lemma prior_member (hq : q ∈ Q) :
    (∑ S ∈ Q.powerset, prior Q S * (if q ∈ S then 1 else 0)) = prob q := by
  have h := coin_omit (singleton_subset_iff.mpr hq) prob (fun _ ↦ 0)
  rw [prod_eq_single_of_mem q hq (by intro p _ hp; simp [hp])] at h
  simpa only [prior, prod_singleton, mem_singleton_self, if_true, mul_zero, add_zero] using h

lemma mean_size (hQ : Safe Q) (hU : U ⊆ Q) :
    mean Q (fun _ S ↦ size (S ∩ U)) = ∑ q ∈ U, prob q * log q := by
  have hs (S : Finset ℕ) : size (S ∩ U) = ∑ q ∈ U, if q ∈ S then log q else 0 := by
    rw [size_eq ((hQ.sub hU).sub inter_subset_right), sum_ite_mem, inter_comm]
  rw [mean_prior hQ (fun S ↦ size (S ∩ U))]
  simp_rw [hs, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun q hq ↦ ?_
  rw [← prior_member (hU hq), sum_mul]
  exact sum_congr rfl fun S _ ↦ by split_ifs <;> simp

lemma mean_size_le (hQ : Safe Q) (hU : U ⊆ Q) {y : ℝ} (hy : 1 ≤ y)
    (hu : ∀ q ∈ U, (q:ℝ) ≤ exp y) :
    mean Q (fun _ S ↦ size (S ∩ U)) ≤ 2 * A * y := by
  have hi : U ⊆ primes 0 (exp y) := by
    intro q hq
    have hp := hQ.prime q (hU hq)
    exact (mem_primes le_rfl).mpr ⟨⟨Nat.cast_pos.mpr hp.pos, hu q hq⟩, hp⟩
  rw [mean_size hQ hU]
  calc
    _ ≤ A * ∑ q ∈ U, log q / q := by
      rw [mul_sum]
      refine sum_le_sum fun q hq ↦ ?_
      have hp := hQ.prime q (hU hq)
      have hl := log_nonneg (Nat.one_le_cast.mpr hp.one_le)
      rw [prob, div_mul_eq_mul_div, ← mul_div_assoc]
      exact div_le_div_of_nonneg_left (mul_nonneg A_pos.le hl) (Nat.cast_pos.mpr hp.pos)
        (le_add_of_nonneg_right A_pos.le)
    _ ≤ A * ∑ q ∈ primes 0 (exp y), log q / q := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hi ?_) A_pos.le
      exact fun q hq _ ↦ div_nonneg (log_nonneg (Nat.one_le_cast.mpr (prime_of_mem hq).one_le))
        (Nat.cast_nonneg _)
    _ ≤ A * (2 * log (exp y)) := mul_le_mul_of_nonneg_left
      (EP.prime_log_bound _ (by linarith [add_one_le_exp y])) A_pos.le
    _ = _ := by rw [log_exp]; ring

lemma small_upper {v : ℝ} (hq : q ∈ small v) : (q:ℝ) ≤ exp v :=
  ((mem_primes (by have := A_pos; positivity)).mp hq).1.2

end HV

namespace Pad

theorem pool_mean_size : ∃ C : ℝ, 0 < C ∧ ∀ᶠ v : ℝ in atTop,
    mean (pool v) (fun _ S ↦ size S) ≤ C * v^12 := by
  refine ⟨2 * A, mul_pos (by norm_num) A_pos, ?_⟩
  filter_upwards [eventually_ge_atTop (100 : ℝ)] with v hv
  have hv₁ : 1 ≤ v := by linarith
  have hv₂ : v ≤ v^12 := le_self_pow₀ hv₁ (by decide)
  have h : mean (pool v) (fun _ S ↦ size S) =
      mean (pool v) (fun _ S ↦ size (S ∩ pool v)) :=
    mean_congr fun _ S hS ↦ by rw [inter_eq_left.mpr (mem_powerset.mp hS)]
  rw [h]
  refine HV.mean_size_le (pool_safe hv) Subset.rfl (hv₁.trans hv₂) ?_
  intro q hq
  rcases mem_union.mp hq with hs | hl
  · exact (HV.small_upper hs).trans (exp_le_exp.mpr hv₂)
  · exact ((mem_primes (exp_pos _).le).mp hl).1.2

end Pad

namespace HV
open Pad

variable {Q U : Finset ℕ} {q : ℕ}

/-- Halve the weight if this available prime is omitted. -/
def penalty (x q : ℕ) : ℝ := if q ∣ x then 1/2 else 1

def discount (U : Finset ℕ) (x : ℕ) (S : Finset ℕ) : ℝ :=
  ∏ q ∈ U, if q ∈ S then 1 else penalty x q

lemma discount_nonneg (U : Finset ℕ) (x : ℕ) (S : Finset ℕ) : 0 ≤ discount U x S :=
  prod_nonneg fun _ _ ↦ by unfold penalty; split_ifs <;> norm_num

lemma omission_cost : 1 - A / (1 + A) ≤ (1 / 2 : ℝ)^1000 := by
  have h : (2 : ℝ)^1000 ≤ A := by
    calc
      _ ≤ (exp 1)^1000 := pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp 1]) _
      _ = A := by rw [← exp_nat_mul]; norm_num [A]
  have he : 1 - A / (1 + A) = 1 / (1 + A) := by
    have := A_pos
    field_simp
    ring
  rw [he, one_div_pow]
  exact one_div_le_one_div_of_le (by positivity) (h.trans (le_add_of_nonneg_left zero_le_one))

lemma post_le_discount (U : Finset ℕ) (x : ℕ) (S : Finset ℕ) :
    post U x (S ∩ U) ≤ discount U x S ^ 1000 := by
  rw [post, coins, discount, ← prod_pow]
  refine prod_le_prod ?_ ?_
  · intro q _
    split
    · exact (bias_range x q).1
    · exact sub_nonneg.mpr (bias_range x q).2
  · intro q hq
    simp only [mem_inter, hq, and_true]
    by_cases hs : q ∈ S
    · rw [if_pos hs, if_pos hs, one_pow]
      exact (bias_range x q).2
    · simp only [if_neg hs, penalty, bias]
      split_ifs
      · exact omission_cost
      · simp

lemma discount_large {v : ℝ} {x : ℕ} {S : Finset ℕ} (hv : 0 < v)
    (hp : 1 / v^50 < post U x (S ∩ U)) : 1 ≤ exp (log v / 20) * discount U x S := by
  have he : exp (log v / 20)^1000 = v^50 := by
    rw [← exp_nat_mul, show (↑(1000:ℕ):ℝ) * (log v / 20) = log (v^50) by
      rw [log_pow]; push_cast; ring, exp_log (by positivity)]
  apply le_of_pow_le_pow_left₀ (by decide : 1000 ≠ 0)
    (mul_nonneg (exp_pos _).le (discount_nonneg U x S))
  rw [one_pow, mul_pow, he]
  exact (div_le_iff₀' (by positivity)).mp (hp.le.trans (post_le_discount U x S))

/-- Single-prime factor after averaging the discount over the conditional coin,
including the density for `x`. -/
def discounted (U : Finset ℕ) (q x : ℕ) :=
  factor q x * (bias x q + (1 - bias x q) * (if q ∈ U then penalty x q else 1))

lemma avg_discounted (hq : q ∈ U) (hq₀ : 0 < q) :
    avg q (discounted U q) = 1 - 1 / (2 * ((q:ℝ) + A)) := by
  have := A_pos
  have he : discounted U q = fun x ↦
      if q ∣ x then (q:ℝ) / (q + A) * (A + 1/2) else (q:ℝ) / (q + A) := by
    funext x
    unfold discounted factor bias penalty
    simp only [if_pos hq]
    split_ifs <;> field_simp <;> ring
  rw [he, avg_dvd hq₀]
  field_simp
  ring

lemma mean_discount (hQ : Safe Q) (hU : U ⊆ Q) :
    mean Q (discount U) = ∏ q ∈ U, (1 - 1 / (2 * ((q:ℝ) + A))) := by
  have hp (q : ℕ) : Function.Periodic (discounted U q) q := by
    intro x; simp [discounted, factor, bias, penalty]
  unfold mean den post discount
  simp_rw [coin_omit hU, ← prod_mul_distrib]
  refine (product_means Q hQ.prime (discounted U) (fun q _ ↦ hp q)).trans ?_
  symm
  refine prod_subset_one_on_sdiff hU ?_ ?_
  · intro q hq
    obtain ⟨hq, hn⟩ := mem_sdiff.mp hq
    have he : discounted U q = factor q := by funext x; simp [discounted, hn]
    rw [he, avg_factor (hQ.prime q hq).pos]
  · exact fun q hq ↦ (avg_discounted hq (hQ.prime q (hU hq)).pos).symm

lemma mean_discount_le (hQ : Safe Q) (hU : U ⊆ Q) :
    mean Q (discount U) ≤ exp (-(1/4) * mass U) := by
  rw [mean_discount hQ hU, mass, mul_sum, exp_sum]
  have := A_pos
  refine prod_le_prod ?_ ?_
  · intro q _
    rw [sub_nonneg, div_le_one (by positivity)]
    linarith only [A_large, Nat.cast_nonneg (α := ℝ) q]
  · intro q hq
    have hqA := (hQ q (hU hq)).2
    have h : (1/4) * (1/(q:ℝ)) ≤ 1 / (2 * (q + A)) := by
      rw [div_mul_div_comm, mul_one]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    refine le_trans ?_ (add_one_le_exp _)
    linarith only [h]

lemma heavy_le {v : ℝ} (hv : 0 < v) (x : ℕ) (S : Finset ℕ) :
    heavy v x S ≤ 1 / v^2 * size (S ∩ small v) + exp (log v / 20) * discount (small v) x S := by
  have hs : 0 ≤ size (S ∩ small v) := size_nonneg ((small_safe v).sub inter_subset_right)
  have h₁ := mul_nonneg (show 0 ≤ 1 / v^2 by positivity) hs
  have h₂ := mul_nonneg (exp_pos (log v / 20)).le (discount_nonneg (small v) x S)
  unfold heavy
  split
  · exact add_nonneg h₁ h₂
  · rename_i hn
    by_cases h : size (S ∩ small v) < v^2
    · have hp : 1 / v^50 < post (small v) x (S ∩ small v) :=
        lt_of_not_ge fun h' ↦ hn ⟨h, h'⟩
      exact (discount_large hv hp).trans (le_add_of_nonneg_left h₁)
    · refine le_trans ?_ (le_add_of_nonneg_right h₂)
      rw [one_div, one_le_inv_mul₀ (by positivity)]
      exact le_of_not_gt h

lemma mean_heavy_le {v : ℝ} (hv : 100 ≤ v) :
    mean (pool v) (heavy v) ≤ 2 * A / v + exp (log v / 20 - mass (small v) / 4) := by
  have hv₀ : 0 < v := by linarith
  have hi : small v ⊆ pool v := subset_union_left
  have hs := mean_size_le (pool_safe hv) hi (show 1 ≤ v by linarith) (fun _ hq ↦ small_upper hq)
  have hd := mean_discount_le (pool_safe hv) hi
  calc
    _ ≤ mean (pool v) (fun x S ↦ 1 / v^2 * size (S ∩ small v) +
        exp (log v / 20) * discount (small v) x S) :=
      mean_mono (pool_safe hv) fun x S _ ↦ heavy_le hv₀ x S
    _ ≤ 1 / v^2 * (2 * A * v) + exp (log v / 20) * exp (-(1/4) * mass (small v)) := by
      rw [mean_add, mul_mean, mul_mean]
      exact add_le_add (mul_le_mul_of_nonneg_left hs (by positivity))
        (mul_le_mul_of_nonneg_left hd (exp_pos _).le)
    _ = _ := by
      rw [← exp_add]
      congr 1
      · field_simp
      · congr 1; ring

/-- The exponent is at most `-log v / 5` plus a constant. -/
lemma discount_tail {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ v : ℝ in atTop, exp (log v / 20 - mass (small v) / 4) ≤ ε := by
  obtain ⟨C, _, h⟩ := mertens
  filter_upwards [tendsto_exp_atTop.eventually_ge_atTop (10 * A),
    tendsto_log_atTop.eventually_ge_atTop (5 * ((log (log (10 * A)) + C) / 4 - log ε))]
    with v hv hl
  have hm := (abs_le.mp (h _ _ (by linarith [A_large]) hv)).1
  rw [log_exp] at hm
  rw [← exp_log he, exp_le_exp]
  unfold small
  linarith only [hm, hl]

end HV

namespace Pad

theorem heavy_rare {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ v : ℝ in atTop, mean (pool v) (heavy v) ≤ ε := by
  filter_upwards [eventually_ge_atTop (100 : ℝ), eventually_ge_atTop (4 * A / ε),
    HV.discount_tail (show 0 < ε / 2 by positivity)] with v hv hA hd
  refine (HV.mean_heavy_le hv).trans ?_
  have hs : 2 * A / v ≤ ε / 2 := by
    rw [div_le_iff₀ (show 0 < v by linarith)]
    rw [div_le_iff₀ he] at hA
    linarith only [hA]
  linarith only [hs, hd]

end Pad
end ET
