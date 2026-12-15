import Submission.SelCoeffLin

/-!
# From linear weights to the upper sieve

We group the expansion of a square by the lcm of a pair of indices. In a
formal mean this recovers `quad`, and in an actual sum over an interval this
recovers a sum of squares over the progression. On clean integers the only
linear term contributing to the square is the term indexed by `1`.
-/

set_option autoImplicit false
noncomputable section
namespace E970.SelCoeff
open Finset

variable {S : Finset ℕ} {u : ℕ → ℝ} {M : ℝ}

private def pairs (S : Finset ℕ) (m : ℕ) : Finset (ℕ × ℕ) :=
  (S ×ˢ S).filter (fun a ↦ Nat.lcm a.1 a.2 = m)

/-- The coefficients after squaring the linear sieve weight. -/
def weights (S : Finset ℕ) (u : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ a ∈ pairs S m, u a.1 * u a.2

theorem weights_support {m : ℕ} (hm : weights S u m ≠ 0) :
    ∃ i ∈ S, ∃ j ∈ S, Nat.lcm i j = m := by
  obtain ⟨⟨i, j⟩, hij, _⟩ := exists_ne_zero_of_sum_ne_zero hm
  obtain ⟨hp, he⟩ := mem_filter.mp hij
  exact ⟨i, (mem_product.mp hp).1, j, (mem_product.mp hp).2, he⟩

/-- Both indices lie among the divisors of the lcm. -/
theorem weights_size (hS : Family S) (hu : ∀ i ∈ S, |u i| ≤ M) (m : ℕ) :
    |weights S u m| ≤ (m.divisors.card : ℝ)^2 * M^2 := by
  have hsub : pairs S m ⊆ m.divisors ×ˢ m.divisors := by
    intro a ha
    obtain ⟨hp, rfl⟩ := mem_filter.mp ha
    obtain ⟨hi, hj⟩ := mem_product.mp hp
    have hl := Nat.lcm_ne_zero (hS.sf _ hi).ne_zero (hS.sf _ hj).ne_zero
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.dvd_lcm_left _ _, hl⟩,
      Nat.mem_divisors.mpr ⟨Nat.dvd_lcm_right _ _, hl⟩⟩
  calc
    _ ≤ ∑ a ∈ pairs S m, |u a.1 * u a.2| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a ∈ pairs S m, M ^ 2 := by
      refine sum_le_sum fun a ha ↦ ?_
      obtain ⟨hi, hj⟩ := mem_product.mp (mem_filter.mp ha).1
      rw [abs_mul, sq]
      exact mul_le_mul (hu _ hi) (hu _ hj) (abs_nonneg _) ((abs_nonneg _).trans (hu _ hi))
    _ ≤ ∑ _a ∈ m.divisors ×ˢ m.divisors, M ^ 2 :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ sq_nonneg _)
    _ = _ := by simp [sq, card_product]

/-- Expand against a test function. `U` need only contain the actual support:
some lcm fibers can cancel. -/
private lemma sum_weights (U : Finset ℕ) (hU : ∀ m, weights S u m ≠ 0 → m ∈ U)
    (f : ℕ → ℝ) :
    ∑ m ∈ U, weights S u m * f m = ∑ i ∈ S, ∑ j ∈ S, u i * u j * f (Nat.lcm i j) := by
  let g : ℕ × ℕ → ℕ := fun a ↦ Nat.lcm a.1 a.2
  let V := (S ×ˢ S).image g
  calc
    _ = ∑ m ∈ V, weights S u m * f m := by
      apply sum_congr_of_eq_on_inter
      · intro m _ hm
        suffices hv : weights S u m = 0 by rw [hv, zero_mul]
        by_contra h
        obtain ⟨i, hi, j, hj, rfl⟩ := weights_support h
        exact hm (mem_image_of_mem (a := (i,j)) g (mem_product.mpr ⟨hi, hj⟩))
      · intro m _ hm
        rw [not_ne_iff.mp (mt (hU m) hm), zero_mul]
      · intros; rfl
    _ = ∑ m ∈ V, ∑ a ∈ S ×ˢ S with g a = m, u a.1 * u a.2 * f (g a) := by
      refine sum_congr rfl fun m _ ↦ ?_
      rw [weights, sum_mul]
      refine sum_congr rfl fun a ha ↦ ?_
      rw [show g a = m from (mem_filter.mp ha).2]
    _ = ∑ a ∈ S ×ˢ S, u a.1 * u a.2 * f (g a) :=
      sum_fiberwise_of_maps_to (fun a ha ↦ mem_image_of_mem g ha) _
    _ = _ := sum_product _ _ _

theorem weights_mean (U : Finset ℕ) (hU : ∀ m, weights S u m ≠ 0 → m ∈ U) :
    ∑ m ∈ U, weights S u m / m = quad S u := by
  simpa only [quad, div_eq_mul_inv] using sum_weights U hU (fun m ↦ (m : ℝ)⁻¹)

private def hit (m : ℕ) (v : ℤ) : ℝ := if (m : ℤ) ∣ v then 1 else 0

/-- The extra progression modulus `d` is coprime to the sieve moduli. -/
private lemma hit_mul {d i j : ℕ} (hc : d.Coprime (Nat.lcm i j)) (v : ℤ) :
    hit (d * Nat.lcm i j) v = hit d v * (hit i v * hit j v) := by
  simp only [hit, Int.natCast_dvd, ← hc.lcm_eq_mul, Nat.lcm_dvd_iff, ite_mul, one_mul,
    zero_mul, ← ite_and]

private lemma pointwise (h1 : 1 ∈ S) (hu : u 1 = M) (a : ℤ) (d z n : ℕ)
    (hs : ∀ i ∈ S, ∀ p : ℕ, p.Prime → p ∣ i → p ∈ Nat.primesBelow z)
    (hd : ∀ p ∈ Nat.primesBelow z, ¬ p ∣ d) :
    M^2 * (if (d : ℤ) ∣ (n : ℤ) - a ∧ clean a z n then 1 else 0) ≤
      ∑ i ∈ S, ∑ j ∈ S, u i * u j * hit (d * Nat.lcm i j) ((n : ℤ) - a) := by
  let v := (n : ℤ) - a
  have he : (∑ i ∈ S, ∑ j ∈ S, u i * u j * hit (d * Nat.lcm i j) v) =
      hit d v * (∑ i ∈ S, u i * hit i v)^2 := by
    rw [sq, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun j hj ↦ ?_
    have hc : d.Coprime (Nat.lcm i j) := by
      apply Nat.Coprime.symm
      apply Nat.coprime_of_dvd
      intro p hp hpl
      exact hd p ((hp.dvd_lcm.mp hpl).elim (hs i hi p hp) (hs j hj p hp))
    rw [hit_mul hc]
    ring
  rw [he]
  split
  · rename_i hn
    have hv : hit d v = 1 := if_pos hn.1
    have hsum : (∑ i ∈ S, u i * hit i v) = M := by
      rw [sum_eq_single_of_mem 1 h1]
      · simp [hu, hit]
      intro i hi hi1
      obtain ⟨p, hp, hpi⟩ := Nat.exists_prime_and_dvd hi1
      have hnv : ¬ (i : ℤ) ∣ v := fun hiv ↦ hn.2 p (hs i hi p hp hpi)
        ((Int.ofNat_dvd.mpr hpi).trans hiv)
      simp [hit, hnv]
    rw [hv, hsum, mul_one, one_mul]
  · rw [mul_zero]
    exact mul_nonneg (by unfold hit; split <;> norm_num) (sq_nonneg _)

private lemma countMod_eq (x : ℝ) (a : ℤ) (m : ℕ) :
    countMod x a m = ∑ n ∈ seg x, hit m ((n : ℤ) - a) := by
  rw [countMod, ← sum_boole]
  rfl

/-- Sum the pointwise majorization over the interval, then group by modulus. -/
theorem col_le (h1 : 1 ∈ S) (hu : u 1 = M) (x : ℝ) (a : ℤ) (d z : ℕ)
    (hs : ∀ i ∈ S, ∀ p : ℕ, p.Prime → p ∣ i → p ∈ Nat.primesBelow z)
    (hd : ∀ p ∈ Nat.primesBelow z, ¬ p ∣ d)
    (U : Finset ℕ) (hU : ∀ m, weights S u m ≠ 0 → m ∈ U) :
    M^2 * col x a d z ≤ ∑ m ∈ U, weights S u m * countMod x a (d*m) := by
  rw [sum_weights U hU (fun m ↦ countMod x a (d*m)), col, ← sum_boole, mul_sum]
  refine (sum_le_sum (s := seg x) (fun n _ ↦ pointwise h1 hu a d z n hs hd)).trans_eq ?_
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [countMod_eq, mul_sum]

end E970.SelCoeff
