import Submission.MassInterval
import Submission.MassPrime

/-!
A second moment argument for divisibility by primes in `(L, L^b]`.
The off-diagonal terms only need upper bounds, for which the rounding
errors have the right sign. Thus we can use the full prime range, even
when `x` is as small as `L^b`.
-/

set_option autoImplicit false

noncomputable section
namespace E970
open Real Finset Filter

/-- Integers with fewer than `k` distinct prime factors exceeding `L`. -/
def prFreeBad (L : ℝ) (k : ℕ) (x : ℝ) : Finset ℕ :=
  (seg x).filter (fun d ↦ (d.primeFactors.filter (fun p : ℕ ↦ L < (p:ℝ))).card < k)

namespace MassAux

private def hit (p n : ℕ) : ℝ := if p ∣ n then 1 else 0

private def hits (P : Finset ℕ) (n : ℕ) : ℝ := ∑ p ∈ P, hit p n

private def mean (P : Finset ℕ) : ℝ := ∑ p ∈ P, (1:ℝ)/p

private lemma sum_hit {m : ℕ} (hm : 0 < m) (x : ℝ) :
    ∑ n ∈ seg x, hit m n = (⌊x/m⌋₊ : ℝ) := by
  unfold hit
  rw [← sum_filter, sum_seg_dvd x hm, sum_const]
  simp [seg]

private lemma first_moment {P : Finset ℕ} {x : ℝ} (hP : ∀ p ∈ P, Nat.Prime p)
    (hcard : (P.card:ℝ) ≤ x) : x * mean P - x ≤ ∑ n ∈ seg x, hits P n := by
  calc
    _ ≤ x * mean P - P.card := sub_le_sub_left hcard _
    _ = ∑ p ∈ P, (x * (1/(p:ℝ)) - 1) := by
      rw [mean, mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
    _ ≤ _ := by
      unfold hits
      rw [sum_comm (s := seg x)]
      refine sum_le_sum fun p hp ↦ ?_
      rw [sum_hit (hP p hp).pos, ← mul_div_assoc, mul_one]
      linarith [Nat.lt_floor_add_one (x/p)]

private lemma pair_bound {x : ℝ} (hx : 0 ≤ x) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    ∑ n ∈ seg x, hit p n * hit q n ≤
      x * (1/(p:ℝ) * (1/q)) + (if p = q then x * (1/(p:ℝ)) else 0) := by
  by_cases h : p = q
  · subst q
    have hdiag (n : ℕ) : hit p n * hit p n = hit p n := by
      unfold hit; split <;> norm_num
    simp only [hdiag, sum_hit hp.pos]
    refine le_add_of_nonneg_of_le (by positivity) ?_
    rw [← mul_div_assoc, mul_one]
    exact Nat.floor_le (by positivity)
  · have hc := (Nat.coprime_primes hp hq).mpr h
    have hoff (n : ℕ) : hit p n * hit q n = hit (p*q) n := by
      have hd : p*q ∣ n ↔ p ∣ n ∧ q ∣ n :=
        ⟨fun h ↦ ⟨(dvd_mul_right p q).trans h, (dvd_mul_left q p).trans h⟩,
          fun h ↦ hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
      by_cases hpn : p ∣ n <;> by_cases hqn : q ∣ n <;> simp [hit, hd, hpn, hqn]
    simp_rw [hoff, sum_hit (Nat.mul_pos hp.pos hq.pos), if_neg h, add_zero, Nat.cast_mul]
    rw [div_mul_div_comm, mul_one, ← mul_div_assoc, mul_one]
    exact Nat.floor_le (by positivity)

private lemma second_moment {P : Finset ℕ} {x : ℝ} (hx : 0 ≤ x)
    (hP : ∀ p ∈ P, Nat.Prime p) :
    ∑ n ∈ seg x, (hits P n)^2 ≤ x * (mean P)^2 + x * mean P := by
  calc
    _ = ∑ p ∈ P, ∑ q ∈ P, ∑ n ∈ seg x, hit p n * hit q n := by
      simp_rw [hits, sq, sum_mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ ↦ sum_comm
    _ ≤ ∑ p ∈ P, ∑ q ∈ P, (x * (1/(p:ℝ) * (1/q)) +
        (if p = q then x * (1/(p:ℝ)) else 0)) :=
      sum_le_sum fun p hp ↦ sum_le_sum fun q hq ↦ pair_bound hx (hP p hp) (hP q hq)
    _ = _ := by
      simp_rw [sum_add_distrib]
      congr 1
      · rw [mean, sq, sum_mul_sum, mul_sum]
        exact sum_congr rfl fun _ _ ↦ (mul_sum _ _ _).symm
      · rw [mean, mul_sum]
        refine sum_congr rfl fun p hp ↦ ?_
        rw [sum_ite_eq, if_pos hp]

/-- A one-sided use of the two moments suffices for this variance bound. -/
private lemma variance {P : Finset ℕ} {x : ℝ} (hx : 0 ≤ x)
    (hP : ∀ p ∈ P, Nat.Prime p) (hcard : (P.card:ℝ) ≤ x) :
    ∑ n ∈ seg x, (mean P - hits P n)^2 ≤ 3 * x * mean P := by
  have hm : 0 ≤ mean P := sum_nonneg fun p _ ↦ by positivity
  have h1 := mul_le_mul_of_nonneg_left (first_moment hP hcard) (show 0 ≤ 2 * mean P by positivity)
  have h0 := mul_le_mul_of_nonneg_right (card_seg_le hx) (sq_nonneg (mean P))
  simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  linarith [second_moment hx hP]

private lemma hits_bad {L x y : ℝ} {k n : ℕ} (hn : n ∈ prFreeBad L k x) :
    hits (pr L y) n ≤ k := by
  obtain ⟨hseg, hbad⟩ := mem_filter.mp hn
  rw [hits]
  simp only [hit, sum_boole]
  apply Nat.cast_le.mpr
  refine (card_le_card ?_).trans hbad.le
  intro p hp
  obtain ⟨hp, hd⟩ := mem_filter.mp hp
  obtain ⟨hp, hL, -⟩ := mem_pr.mp hp
  exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hd, (mem_seg.mp hseg).1.ne'⟩, hL⟩

private lemma few_bad {L y x : ℝ} {k : ℕ} (hy : 0 ≤ y) (hyx : y ≤ x)
    (h : 12000 + 2*(k:ℝ) ≤ mean (pr L y)) :
    ((prFreeBad L k x).card:ℝ) ≤ x/1000 := by
  let P := pr L y
  have hm : 12000 ≤ mean P := by
    exact le_trans (le_add_of_nonneg_right (by positivity)) h
  have hm0 : 0 < mean P := by linarith
  have hx : 0 ≤ x := hy.trans hyx
  have hP : ∀ p ∈ P, Nat.Prime p := fun p hp ↦ (mem_pr.mp hp).1
  have hcard : (P.card:ℝ) ≤ x := (card_pr_le L hy).trans hyx
  refine le_of_mul_le_mul_right ?_ (show 0 < (mean P / 2)^2 by positivity)
  calc
    _ = ∑ _ ∈ prFreeBad L k x, (mean P / 2)^2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ prFreeBad L k x, (mean P - hits P n)^2 := by
      refine sum_le_sum fun n hn ↦ pow_le_pow_left₀ (by positivity) ?_ _
      have hhit : hits P n ≤ k := hits_bad hn
      change 12000 + 2*(k:ℝ) ≤ mean P at h
      linarith
    _ ≤ ∑ n ∈ seg x, (mean P - hits P n)^2 := by
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ sq_nonneg _)
    _ ≤ 3 * x * mean P := variance hx hP hcard
    _ ≤ _ := by
      linarith [mul_le_mul_of_nonneg_left hm (show 0 ≤ x * mean P by positivity)]

end MassAux

/-- Except for at most `x/1000` integers, integers up to `x` have at least `k`
distinct prime factors above `L`, once the fixed exponent `b` is large enough. -/
theorem many_factors (k : ℕ) : ∀ᶠ b : ℝ in atTop, ∀ᶠ L : ℝ in atTop,
    ∀ x : ℝ, L^b ≤ x → (((prFreeBad L k x).card:ℝ)) ≤ x/1000 := by
  filter_upwards [MassAux.reciprocal_lower (12000 + 2*(k:ℝ))] with b hb
  filter_upwards [eventually_gt_atTop 0, hb] with L hL h x hx
  exact MassAux.few_bad (by positivity) hx h

end E970
