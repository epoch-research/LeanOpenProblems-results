import Submission.FarActivityCore
import Submission.KernelGlue

/-!
# Far-endpoint activity for the physical kernel

`model_profile` specializes the kernel-independent API of `Submission.FarActivityCore`
with the absolute constant `B = 1`. Thus a single factor `2` suffices for a positive
point or a small-endpoint slab, and `4` for the large endpoint. The estimates are for
`Activity.pointWeight` itself: in particular they apply on early stages, on holes, and
when `Activity.prob` clips. In a conditional star the conditioned key selects the
summands, but only the *opposite* endpoint contributes an activity factor.
-/

namespace Erdos66.Roll.FarActivity

open Finset Real Filter Activity

/-- Squared model norm at the evaluation point, with a uniform denominator including `1`. -/
theorem model_sq_le_log (x : ℕ) :
    (Kernel.model x)^2 * ((x : ℝ) + 1) ≤ (Real.log x + 3) / 4 := by
  refine (Glue.model_sq_cap x x x le_rfl le_rfl).trans ?_
  have hd := Kernel.d_le x
  have hh := harmonic_le_one_add_log x
  have hn : 0 ≤ 2 / ((x : ℝ) + 1) := by positivity
  linarith

/-- An explicit, all-positive-argument bound; no finite-exception constant is used. -/
theorem model_profile : ProfileBound Kernel.model 1 := by
  intro x hx
  rw [one_mul]
  apply Real.le_sqrt_of_sq_le
  apply (le_div_iff₀ (by positivity)).mpr
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
  have hmono := Real.log_le_log hx' (by linarith : (x : ℝ) ≤ x + 2)
  have hlog : 1 ≤ Real.log ((x : ℝ) + 2) := (Real.le_log_iff_exp_le (by positivity)).mpr
    (Real.exp_one_lt_three.le.trans (by linarith))
  linarith [model_sq_le_log x]

theorem model_pointWeight_nonneg (c : Chart) (a : ℕ) : 0 ≤ pointWeight c Kernel.model a :=
  pointWeight_nonneg c Kernel.model a

/-- The exact inverse-density mask needs no hypothesis on the size of the live set. -/
theorem model_pointWeight_le_mask {c : Chart} {n a : ℕ} (hn : 2 ≤ n) (ha : 0 < a)
    (han : a ≤ n) : pointWeight c Kernel.model a ≤
      2 * √(Real.log n / (a : ℝ)) * mask c (c.stage a) a := by
  simpa only [mul_one] using pointWeight_le_mask (c := c) Kernel.model_nonneg model_profile hn ha han

/-- Saturation keeps the physical holes and uses only active, not all prefix, radices. -/
theorem model_pointWeight_le_sat {c : Chart} {n a : ℕ} (hn : 2 ≤ n) (ha : 0 < a)
    (han : a ≤ n) (hc : EnoughLive c (c.stage a)) :
    pointWeight c Kernel.model a ≤ 2 * √(Real.log n / (a : ℝ)) * sat c a := by
  simpa only [mul_one] using pointWeight_le_sat Kernel.model_nonneg model_profile hn ha han hc

theorem eventually_model_pointWeight_le_sat (c : Chart) (hc : ∀ i, EnoughLive c i) :
    ∀ᶠ n : ℕ in atTop, ∀ a : ℕ, 0 < a → a ≤ n →
      pointWeight c Kernel.model a ≤ 2 * √(Real.log n / (a : ℝ)) * sat c a := by
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn a ha han
  exact model_pointWeight_le_sat hn ha han (hc _)

/-- Any positive slab start `M ≤ a` is admissible (in particular, a dyadic start). -/
theorem model_small_endpoint {c : Chart} {L : ℝ} {n M a : ℕ} (hn : 2 ≤ n)
    (hL : Real.log n ≤ L) (hM : 0 < M) (hMa : M ≤ a) (han : a ≤ n)
    (hc : EnoughLive c (c.stage a)) :
    pointWeight c Kernel.model a ≤ 2 * √(L / (M : ℝ)) * sat c a := by
  simpa only [mul_one] using small_endpoint Kernel.model_nonneg model_profile hn hL hM hMa han hc

/-- `n/2` is natural floor division. No upper bound on `b` is needed. -/
theorem model_large_endpoint {c : Chart} {L : ℝ} {n b : ℕ} (hn : 3 ≤ n)
    (hL : Real.log n ≤ L) (hb : n / 2 ≤ b) (hc : EnoughLive c (c.stage b)) :
    pointWeight c Kernel.model b ≤ 4 * √(L / (n : ℝ)) * sat c b := by
  simpa only [mul_one] using large_endpoint Kernel.model_nonneg model_profile hn hL hb hc

/-- A common absolute constant on the two endpoints, if a slab interface asks for one. -/
theorem model_endpoints {c : Chart} {L : ℝ} {n M a b : ℕ} (hn : 3 ≤ n)
    (hL : Real.log n ≤ L) (hM : 0 < M) (hMa : M ≤ a) (han : a ≤ n) (hb : n / 2 ≤ b)
    (hca : EnoughLive c (c.stage a)) (hcb : EnoughLive c (c.stage b)) :
    pointWeight c Kernel.model a ≤ 4 * √(L / (M : ℝ)) * sat c a ∧
      pointWeight c Kernel.model b ≤ 4 * √(L / (n : ℝ)) * sat c b := by
  refine ⟨(model_small_endpoint (by omega) hL hM hMa han hca).trans ?_,
    model_large_endpoint hn hL hb hcb⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _))
    (sat_nonneg c a)

/-- Old/small key fixed: in the filtered sum only the large endpoint is weighted. -/
theorem model_fixed_small_sum {c : Chart} {L : ℝ} {n : ℕ} (hn : 3 ≤ n)
    (hL : Real.log n ≤ L) (S : Finset ℕ) (u : Key)
    (hS : ∀ a ∈ S, n / 2 ≤ n - a ∧ EnoughLive c (c.stage (n - a))) :
    (∑ a ∈ S with c.key a = some u, pointWeight c Kernel.model (n - a)) ≤
      (4 * √(L / (n : ℝ))) * ∑ a ∈ S with c.key a = some u, sat c (n - a) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha ↦ ?_
  obtain ⟨hb, hc⟩ := hS a (Finset.mem_filter.mp ha).1
  exact model_large_endpoint hn hL hb hc

/-- Recent/large key fixed: in the filtered sum only the small endpoint is weighted. -/
theorem model_fixed_large_sum {c : Chart} {L : ℝ} {n M : ℕ} (hn : 2 ≤ n)
    (hL : Real.log n ≤ L) (hM : 0 < M) (S : Finset ℕ) (v : Key)
    (hS : ∀ a ∈ S, M ≤ a ∧ a ≤ n ∧ EnoughLive c (c.stage a)) :
    (∑ a ∈ S with c.key (n - a) = some v, pointWeight c Kernel.model a) ≤
      (2 * √(L / (M : ℝ))) * ∑ a ∈ S with c.key (n - a) = some v, sat c a := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha ↦ ?_
  obtain ⟨hMa, han, hc⟩ := hS a (Finset.mem_filter.mp ha).1
  exact model_small_endpoint hn hL hM hMa han hc

end Erdos66.Roll.FarActivity
