import Submission.Finite
/-! Larger sieve for Gaussian projections. -/
noncomputable section
namespace Moat
open Finset
open scoped BigOperators
variable {K j h l : ℕ} {I : Finset SP} {α : Type*} {S : Finset α} {z : α → GaussianInt}

def coll (S : Finset α) (z : α → GaussianInt) (i : SP) : ℝ :=
  ∑ a : F i, law S (fun t ↦ red i (z t)) a ^ 2

theorem larger_sieve (hI : Band j I) (hj : 1 ≤ j) (hs : S.Nonempty)
    (hz : Set.InjOn z (S : Set α))
    (hb : ∀ x ∈ S, ∀ y ∈ S, nn (z x-z y) ≤ 2^l) :
    ∑ i ∈ I, coll S z i ≤ (I.card:ℝ) / S.card + l := by
  classical
  simp_rw [coll, law_coll]
  rw [← expect_sum_comm]
  refine expect_le hs fun x hx ↦ ?_
  rw [← expect_sum_comm]
  -- On the diagonal all primes contribute. Off it, spacing bounds their number.
  calc
    _ ≤ 𝔼 y ∈ S, ((if x = y then (I.card:ℝ) else 0) + l) := by
      refine expect_le_expect fun y hy ↦ ?_
      by_cases hxy : x = y
      · subst y; simp
      rw [if_neg hxy, zero_add, sum_boole]
      let J := I.filter fun i ↦ red i (z x) = red i (z y)
      have hJ : Band j J := hI.sub (filter_subset ..)
      have hne : z x ≠ z y := fun he ↦ hxy (hz hx hy he)
      have hd := (hJ.spacing hne (fun i hi ↦ (mem_filter.mp hi).2)).trans (hb x hx y hy)
      have hc : j * J.card ≤ l := (pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp hd
      exact Nat.cast_le.mpr ((Nat.le_mul_of_pos_left J.card hj).trans hc)
    _ = _ := by
      rw [expect_add_distrib, expect_const hs, expect_eq_sum_div_card, sum_ite_eq, if_pos hx]

theorem larger_list (hI : Band j I) (hj : 1 ≤ j) (hs : S.Nonempty)
    (hz : Set.InjOn z (S : Set α))
    (hb : ∀ x ∈ S, ∀ y ∈ S, nn (z x-z y) ≤ 2^l)
    (A : (i : SP) → Finset (F i)) {R : ℝ} (hR : 0 ≤ R) (hA : ∀ i ∈ I, ((A i).card:ℝ) ≤ R) :
    (∑ i ∈ I, 𝔼 t ∈ S, if red i (z t) ∈ A i then (1:ℝ) else 0)^2 ≤
      (I.card:ℝ) * R * ((I.card:ℝ) / S.card + l) := by
  simp_rw [avg_ind, ← law_subset]
  refine sq_sum_le_card_mul_sum_sq.trans ?_
  rw [mul_assoc (I.card:ℝ) R]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (larger_sieve hI hj hs hz hb) hR)
  rw [mul_sum]
  refine sum_le_sum fun i hi ↦ sq_sum_le_card_mul_sum_sq.trans ?_
  exact mul_le_mul (hA i hi) (sum_le_univ_sum_of_nonneg fun a ↦ sq_nonneg _)
    (sum_nonneg fun _ _ ↦ sq_nonneg _) hR

private theorem walk_nn_dist {x : ℕ → GaussianInt} (sc : Scale K j h) (w : Walk K (2^l) x)
    {t s u : ℕ} (ht : t ∈ times l) (hs : s ∈ times l) (hd : t.dist s ≤ 2^u) :
    nn (x t-x s) ≤ 2^(2*u+2*h+1) := by
  rw [show 2*u+2*h+1 = (h+u)*2+1 by omega, pow_succ', pow_mul, pow_add]
  exact ((w.lip t s (times_mem.mp ht) (times_mem.mp hs)).mono (Nat.mul_le_mul sc.Kle hd)).nn

theorem walk_nn {x : ℕ → GaussianInt} (sc : Scale K j h) (w : Walk K (2^l) x) (t) (ht : t ∈ times l)
    (s) (hs : s ∈ times l) : nn (x t-x s) ≤ 2^(2*l+2*h+1) := by
  apply walk_nn_dist sc w ht hs
  rw [times_mem] at ht hs
  unfold Nat.dist; omega

theorem larger_walk {x : ℕ → GaussianInt} (sc : Scale K j h) (w : Walk K (2^l) x)
    (hI : Band j I) {T : Finset ℕ} (hT : T ⊆ times l) (hne : T.Nonempty)
    (hsize : 2^(j+1) ≤ T.card) (hl : h ≤ l) :
    ∑ i ∈ I, coll T x i ≤ 8 * (l:ℝ) := by
  have hh := sc.hbig
  have hj : 1 ≤ j := by have := sc.hj; omega
  have hinj : Set.InjOn x (T : Set ℕ) :=
    fun _ ht _ hs he ↦ w.inj (times_mem.mp (hT ht)) (times_mem.mp (hT hs)) he
  refine (larger_sieve hI hj hne hinj (fun t ht s hs ↦ walk_nn sc w t (hT ht) s (hT hs))).trans ?_
  have hdiv : (I.card:ℝ) / T.card ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast hI.card.trans hsize) (Nat.cast_nonneg _)
  refine (add_le_add hdiv le_rfl).trans ?_
  norm_cast
  omega

theorem walk_spacing {x : ℕ → GaussianInt} (sc : Scale K j h) (w : Walk K (2^l) x)
    {i : SP} (hi : 2^j ≤ i.p) {t s : ℕ} (ht : t ∈ times l) (hs : s ∈ times l)
    {u : ℕ} (hu : 2*u+2*h+2 ≤ j) (hclose : t.dist s ≤ 2^u) (heq : red i (x t) = red i (x s)) :
    t = s := by
  apply w.inj (times_mem.mp ht) (times_mem.mp hs)
  by_contra hne
  have hd : i.p ∣ nn (x t-x s) := dvd_nn i (by rw [map_sub, heq, sub_self])
  have hlo := hi.trans (Nat.le_of_dvd (nn_pos.mpr (sub_ne_zero.mpr hne)) hd)
  have hlt : 2^(2*u+2*h+1) < (2:ℕ)^j := pow_lt_pow_right₀ (by decide) (by omega)
  exact hlt.not_ge (hlo.trans (walk_nn_dist sc w ht hs hclose))

end Moat
