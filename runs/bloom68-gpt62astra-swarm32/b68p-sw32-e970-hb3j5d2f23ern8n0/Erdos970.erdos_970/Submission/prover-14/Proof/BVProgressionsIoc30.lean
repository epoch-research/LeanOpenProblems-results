import Submission.Proof.BVProgressions30

/-! Downstream interval and level-one wrappers. No additional analytic input. -/
namespace BVProgressionsIoc30
open Finset Filter BVInd30 BVMeanWrapper30 BVProgressions30
open scoped BigOperators

/-- Difference of two prime-log prefixes, with the same reduced class at both ends. -/
theorem APthetaIoc_eq_sub {n u t : ℕ} (a : (ZMod n)ˣ) (hut : u ≤ t) :
    APthetaIoc n a u t = APtheta n a t - APtheta n a u := by
  classical
  simp only [APtheta, APthetaIoc, sum_filter]
  have e := sum_Ioc_consecutive (fun p : ℕ ↦ if (p : ZMod n) = a then
    (if p.Prime then Real.log p else 0) else 0) (Nat.zero_le u) hut
  linarith only [e]

/-- An interval costs at most two prefix errors, also for class/endpoint families
varying independently across moduli. -/
theorem sum_Ioc_le_two {v D Y : ℕ} (a : (d : ℕ) → (ZMod (v*d))ˣ) (u t : ℕ → ℕ)
    (hut : ∀ d, u d ≤ t d) (ht : ∀ d, t d ≤ Y) {B : ℝ}
    (hb : ∀ s : ℕ → ℕ, (∀ d, s d ≤ Y) →
      (∑ d ∈ Icc 1 D, |APtheta (v*d) (a d) (s d) - (s d : ℝ)/(v*d).totient|) ≤ B) :
    (∑ d ∈ Icc 1 D, |APthetaIoc (v*d) (a d) (u d) (t d) -
      ((t d : ℝ) - u d)/(v*d).totient|) ≤ 2*B := by
  calc
    _ ≤ ∑ d ∈ Icc 1 D, (|APtheta (v*d) (a d) (t d) - (t d : ℝ)/(v*d).totient| +
        |APtheta (v*d) (a d) (u d) - (u d : ℝ)/(v*d).totient|) := by
      apply sum_le_sum; intro d _
      rw [APthetaIoc_eq_sub (a d) (hut d), sub_div, sub_sub_sub_comm]
      exact abs_sub ..
    _ ≤ _ := by rw [sum_add_distrib, two_mul]; exact add_le_add (hb t ht) (hb u fun d ↦ (hut d).trans (ht d))

/-- Finite interval version at the original cutoff. -/
theorem bvt_thetaIoc {v D Y H : ℕ} (hv : 0 < v) (hD : 2 ≤ v*D) (hsize : (v*D)^13 ≤ Y)
    (hH : 1 ≤ H) {S : ℝ} (hS : 0 ≤ S) (hs : ∀ q ∈ Ioc 1 H, ∀ χ : Primitive q, psiMax χ.val Y ≤ S)
    (h0 : ∀ t ≤ Y, |psiOne t - t| ≤ S) (a : (d : ℕ) → (ZMod (v*d))ˣ) (u t : ℕ → ℕ)
    (hut : ∀ d, u d ≤ t d) (ht : ∀ d, t d ≤ Y) :
    (∑ d ∈ Icc 1 D, |APthetaIoc (v*d) (a d) (u d) (t d) - ((t d : ℝ) - u d)/(v*d).totient|) ≤
      2 * (((1+(H : ℝ)^2)*S) * (2*logWeight Y^2/v) + 3256*logWeight Y^9*Y/H +
        D*(2*logWeight Y^2 + 2*Real.sqrt Y*logWeight Y)) :=
  sum_Ioc_le_two a u t hut ht (fun s h ↦ bvt_theta hv hD hsize hH hS hs h0 a s h)

/-- The eventual prefix estimate includes the singleton modulus-one row. Only in
that exceptional case enlarge `D = 1` to `max D 2 = 2`; we may assume `2^13 ≤ Y`. -/
theorem eventual_bvt_theta_pos (hsw : SmallPrefixes) (A : ℕ) : ∀ᶠ Y : ℕ in atTop,
    ∀ v D : ℕ, 1 ≤ v*D → (v*D)^13 ≤ Y → ∀ a : (d : ℕ) → (ZMod (v*d))ˣ,
      ∀ t : ℕ → ℕ, (∀ d, t d ≤ Y) →
        (∑ d ∈ Icc 1 D, |APtheta (v*d) (a d) (t d) - (t d : ℝ)/(v*d).totient|) ≤
          (Y : ℝ)/logWeight Y^A := by
  filter_upwards [eventual_bvt_theta hsw A, eventually_ge_atTop (2^13 : ℕ)] with
    Y hb hY v D hpos hsize a t ht
  have hv : 0 < v := Nat.pos_of_mul_pos_right hpos
  by_cases hD : 2 ≤ v*D
  · exact hb v D hv hD hsize a t ht
  · have hone : v*D = 1 := by omega
    obtain rfl := Nat.eq_one_of_mul_eq_one_right hone
    obtain rfl := Nat.eq_one_of_mul_eq_one_left hone
    have hsub : Icc 1 (1 : ℕ) ⊆ Icc 1 2 := Icc_subset_Icc_right (by decide)
    exact (sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ ↦ abs_nonneg _)).trans
      (hb 1 2 (by decide) (by decide) (by simpa using hY) a t ht)

/-- Eventual interval version for every positive cutoff, upper level inclusive. -/
theorem eventual_bvt_thetaIoc (hsw : SmallPrefixes) (A : ℕ) : ∀ᶠ Y : ℕ in atTop,
    ∀ v D : ℕ, 1 ≤ v*D → (v*D)^13 ≤ Y → ∀ a : (d : ℕ) → (ZMod (v*d))ˣ,
      ∀ u t : ℕ → ℕ, (∀ d, u d ≤ t d) → (∀ d, t d ≤ Y) →
        (∑ d ∈ Icc 1 D, |APthetaIoc (v*d) (a d) (u d) (t d) - ((t d : ℝ) - u d)/(v*d).totient|) ≤
          2*((Y : ℝ)/logWeight Y^A) := by
  filter_upwards [eventual_bvt_theta_pos hsw A] with Y hb v D hpos hsize a u t hut ht
  exact sum_Ioc_le_two a u t hut ht (hb v D hpos hsize a)

end BVProgressionsIoc30
