import Submission.PadBands

/-!
# Residue concentration of the retained auxiliary divisor

Within one residue class modulo a shift prime, a retained set is determined by
its large part. The conditional mass of its small part is bounded by `light`.
-/
noncomputable section
namespace ET.PR
open Finset Real Pad

variable {v : ℝ} {s x : ℕ} {S T : Finset ℕ}

lemma period_split (hv : 1 ≤ v) (hS : S ⊆ pool v) :
    period S = period (S ∩ small v) * period (S ∩ large v) := by
  have hd : Disjoint (S ∩ small v) (S ∩ large v) :=
    (pool_disjoint hv).mono inter_subset_right inter_subset_right
  unfold pool at hS
  unfold period
  rw [← prod_union hd, ← inter_union_distrib_left, inter_eq_left.mpr hS]

lemma coprime_large (hv : 1 ≤ v) (hs : s ∈ shifts v) (hT : T ⊆ large v) :
    s.Coprime (period T) := by
  refine Nat.Coprime.prod_right fun q hq ↦
    (Nat.coprime_primes (prime_of_mem hs) (prime_of_mem (hT hq))).mpr ?_
  have hu : (s : ℝ) ≤ exp (v^3) := ((mem_primes (exp_pos _).le).mp hs).1.2
  have hl : exp (v^4) < (q : ℝ) := ((mem_primes (exp_pos _).le).mp (hT hq)).1.1
  have h34 := exp_le_exp.mpr (pow_le_pow_right₀ hv (by decide : 3 ≤ 4))
  exact (Nat.cast_lt.mp ((hu.trans h34).trans_lt hl)).ne

lemma period_lt_shift (hs : s ∈ shifts v) (hl : light v x (S ∩ small v)) :
    period (S ∩ small v) < s := by
  have hp : 0 < (period (S ∩ small v) : ℝ) :=
    Nat.cast_pos.mpr ((small_safe v).sub inter_subset_right).pos
  have hu : (period (S ∩ small v) : ℝ) < exp (v^2) := (log_lt_iff_lt_exp hp).mp hl.1
  exact Nat.cast_lt.mp (hu.trans ((mem_primes (exp_pos _).le).mp hs).1.1)

/-- For a fixed large part, the residue determines the small product exactly. -/
lemma eq_of_residue (hv : 100 ≤ v) (hs : s ∈ shifts v)
    (hS : S ⊆ pool v) (hT : T ⊆ pool v)
    (hlS : light v x (S ∩ small v)) (hlT : light v x (T ∩ small v))
    (hr : period S % s = period T % s) (he : S ∩ large v = T ∩ large v) : S = T := by
  have hv' : 1 ≤ v := by linarith
  have hc : s.Coprime (period (T ∩ large v)) := coprime_large hv' hs inter_subset_right
  rw [period_split hv' hS, period_split hv' hT, he] at hr
  have hm := Nat.ModEq.cancel_right_of_coprime hc.gcd_eq_one hr
  have hp := hm.eq_of_lt_of_lt (period_lt_shift hs hlS) (period_lt_shift hs hlT)
  have h : period S = period T := by rw [period_split hv' hS, period_split hv' hT, hp, he]
  simpa only [period, Nat.primeFactors_prod ((pool_safe hv).sub hS).prime,
    Nat.primeFactors_prod ((pool_safe hv).sub hT).prime] using congrArg Nat.primeFactors h

lemma post_split (hv : 1 ≤ v) (x : ℕ) (S : Finset ℕ) :
    post (pool v) x S =
      post (small v) x (S ∩ small v) * post (large v) x (S ∩ large v) := by
  have restrict (Q : Finset ℕ) : post Q x (S ∩ Q) = post Q x S := by
    refine prod_congr rfl fun q hq ↦ ?_
    simp only [mem_inter, hq, and_true]
  rw [restrict, restrict]
  exact prod_union (pool_disjoint hv)

lemma kept_le (hv : 1 ≤ v) (K : ℝ) (hl : light v x (S ∩ small v)) :
    post (pool v) x S * keep v K x S ≤ 1/v^50 * post (large v) x (S ∩ large v) := by
  have hk : keep v K x S ≤ 1 := by unfold keep; split <;> simp
  refine (mul_le_of_le_one_right (post_nonneg _ _ _) hk).trans ?_
  rw [post_split hv]
  exact mul_le_mul_of_nonneg_right hl.2 (post_nonneg ..)

end ET.PR

namespace ET.Pad
open Finset

theorem keep_residue {v : ℝ} (hv : 100 ≤ v) (K : ℝ) (s : ℕ) (hs : s ∈ shifts v) (x a : ℕ) :
    (∑ S ∈ (pool v).powerset with period S % s = a, post (pool v) x S * keep v K x S) ≤ 1/v^50 := by
  classical
  let D := ((pool v).powerset.filter (fun S ↦ period S % s = a)).filter
    (fun S ↦ light v x (S ∩ small v))
  have hinj : Set.InjOn (fun S ↦ S ∩ large v) ↑D := by
    intro S hS T hT he
    simp only [D, mem_coe, mem_filter, mem_powerset] at hS hT
    exact PR.eq_of_residue hv hs hS.1.1 hT.1.1 hS.2 hT.2 (hS.1.2.trans hT.1.2.symm) he
  calc
    _ = ∑ S ∈ D, post (pool v) x S * keep v K x S := by
      refine (sum_filter_of_ne ?_).symm
      intro S _ h
      by_contra hl
      simp [keep, hl] at h
    _ ≤ 1/v^50 * ∑ T ∈ D.image (· ∩ large v), post (large v) x T := by
      rw [sum_image hinj, mul_sum]
      exact sum_le_sum fun S hS ↦ PR.kept_le (by linarith) K (mem_filter.mp hS).2
    _ ≤ 1/v^50 * ∑ T ∈ (large v).powerset, post (large v) x T := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg ?_ ?_) (by positivity)
      · exact image_subset_iff.mpr fun _ _ ↦ mem_powerset.mpr inter_subset_right
      · exact fun _ _ _ ↦ post_nonneg ..
    _ = _ := by rw [post_sum, mul_one]

end ET.Pad
