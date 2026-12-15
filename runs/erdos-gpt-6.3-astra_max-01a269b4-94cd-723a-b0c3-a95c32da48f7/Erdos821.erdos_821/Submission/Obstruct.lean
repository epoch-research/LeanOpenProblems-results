import Submission.Survey

/-! Harmonic weight of the noncoprime tuples in the type I sum. -/
namespace E821.Frame
open Finset Real

private lemma harm_interval (a : Frame) : harm (Icc 1 a.U) ≤ a.K := by
  simpa only [harm, pow_zero, one_div] using
    a.moments.harm a.U (a.ux'.trans a.x8) 0 (by decide)

private lemma harm_multiples (a : Frame) {r : ℕ} (hr : 0 < r) :
    harm {n ∈ Icc 1 a.U | r ∣ n} ≤ (a.K : ℝ) / r := by
  have sub : {n ∈ Icc 1 a.U | r ∣ n} ⊆ (Icc 1 a.U).image (r * ·) := by
    intro n hn
    obtain ⟨hn, m, rfl⟩ := mem_filter.mp hn
    obtain ⟨hpos, hle⟩ := mem_Icc.mp hn
    exact mem_image.mpr ⟨m, mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left hpos,
      (Nat.le_mul_of_pos_left _ hr).trans hle⟩, rfl⟩
  unfold harm
  refine (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => by positivity).trans ?_
  rw [sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hr h)]
  simp only [Nat.cast_mul, mul_inv_rev, ← div_eq_mul_inv, ← sum_div]
  exact div_le_div_of_nonneg_right a.harm_interval (Nat.cast_nonneg _)

private lemma key_box (D E S : Finset ℕ) :
    (∑ p ∈ D ×ˢ E ×ˢ S, (key p : ℝ)⁻¹) = harm D * (harm E * harm S) := by
  simp only [sum_product, key, Nat.cast_mul, mul_inv, mul_assoc, ← mul_sum, ← sum_mul, harm]

private lemma key_union (A B : Finset (ℕ × ℕ × ℕ)) :
    (∑ p ∈ A ∪ B, (key p : ℝ)⁻¹) ≤
      (∑ p ∈ A, (key p : ℝ)⁻¹) + (∑ p ∈ B, (key p : ℝ)⁻¹) := by
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (by positivity)

/-- A common prime must divide at least one of the three coordinates. -/
private lemma prime_obstruction (a : Frame) {r : ℕ} (hr : r.Prime) (hbig : a.K^4000 < r) :
    (∑ p ∈ a.index with r ∣ key p, (key p : ℝ)⁻¹) ≤ 1 / (a.K : ℝ)^3901 := by
  let I := Icc 1 a.U
  let R := I.filter (r ∣ ·)
  have sub : {p ∈ a.index | r ∣ key p} ⊆
      (R ×ˢ I ×ˢ I) ∪ (I ×ˢ R ×ˢ I) ∪ (I ×ˢ I ×ˢ R) := by
    intro p hp
    simp only [mem_filter, index, mem_product, key, hr.dvd_mul] at hp
    obtain ⟨⟨hd, he, hs⟩, hdiv⟩ := hp
    have hs' : p.2.2 ∈ Icc 1 a.U := Icc_subset_Icc_right a.tU (mem_filter.mp hs).1
    simp only [R, I, mem_union, mem_product, mem_filter, hd, he, hs', true_and, and_true]
    exact hdiv
  refine (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => by positivity).trans ?_
  refine (key_union ..).trans ((add_le_add (key_union ..) le_rfl).trans ?_)
  simp only [key_box]
  have hI : harm I ≤ a.K := a.harm_interval
  have hR : harm R ≤ (a.K : ℝ) / r := a.harm_multiples hr.pos
  have hI₀ := harm_nn I
  have hR₀ := harm_nn R
  have hk := a.kr
  have hr₀ := hr.pos
  have hrK : (a.K : ℝ)^4000 ≤ r := by exact_mod_cast hbig.le
  calc
    _ = 3 * harm R * harm I ^ 2 := by ring
    _ ≤ 2^2 * ((a.K : ℝ) / r) * (a.K : ℝ)^2 := by gcongr; norm_num
    _ ≤ _ := by grow [a.k2, hrK]

/-- The total harmonic weight lost to noncoprimality with a rough modulus. -/
theorem obstruction (a : Frame) (b : ℕ) (hb : rough (a.K^4000) b) (hbx : b ≤ a.X^8) :
    (∑ p ∈ a.index with ¬ (key p).Coprime b, ((key p : ℕ) : ℝ)⁻¹) ≤ 1 / (a.K : ℝ)^3900 := by
  calc
    _ ≤ ∑ r ∈ b.primeFactors, ∑ p ∈ a.index with r ∣ key p, (key p : ℝ)⁻¹ := by
      simp only [sum_filter]
      rw [sum_comm]
      refine sum_le_sum fun p _ => ?_
      rw [← sum_filter]
      split_ifs with h
      · positivity
      · obtain ⟨r, hr, hx, hd⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
        have hm : r ∈ b.primeFactors.filter (· ∣ key p) :=
          mem_filter.mpr ⟨hr.mem_primeFactors hd hb.1.ne', hx⟩
        exact single_le_sum (f := fun _ => (key p : ℝ)⁻¹) (fun _ _ => by positivity) hm
    _ ≤ b.primeFactors.card • (1 / (a.K : ℝ)^3901) := by
      refine sum_le_card_nsmul _ _ _ fun r hr => ?_
      obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hr
      exact a.prime_obstruction hp (lt_of_not_ge fun h => hb.2 r hp h hd)
    _ ≤ (a.K : ℝ) * (1 / (a.K : ℝ)^3901) := by
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (a.card_factors hb.1 hbx)) (by positivity)
    _ ≤ _ := by
      have hk := a.kr
      grow [a.k2]

end E821.Frame
