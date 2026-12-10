import Submission.E126ResidueArithmetic

/-! Rational-coordinate arithmetic for the elementary many-anchor cutoff. -/
namespace E126Architecture
open Finset

lemma anchor_ratioSum_pos (q : ℚ) : 0 < Interfaces.ratioSum q := by
  exact lt_of_lt_of_le q.den_pos (Nat.le_add_left _ _)

lemma anchor_ratioSum_bounds (q : ℚ) :
    ratHeight q ≤ Interfaces.ratioSum q ∧ Interfaces.ratioSum q ≤ 2 * ratHeight q := by
  dsimp [ratHeight, Interfaces.ratioSum]
  constructor
  · exact max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  · have := le_max_left q.num.natAbs q.den
    have := le_max_right q.num.natAbs q.den
    omega

lemma anchor_hdist_log (a b : ℚ) : hdist a b = Real.log (ratHeight (a / b) : ℝ) := by
  exact Rat.logHeight₁_eq_log_max _

/-- Primitive coordinates of the moving point eliminate both variables. -/
lemma anchor_gcd_le_square {x b b' t : ℚ} {H : ℕ}
    (hx : 0 < x) (hb : 0 < b) (hb' : 0 < b') (ht : 0 < t)
    (hbb' : b ≠ b') (hB : ratHeight (b / t) ≤ H) (hB' : ratHeight (b' / t) ≤ H) :
    Nat.gcd (Interfaces.ratioSum (x / b)) (Interfaces.ratioSum (x / b')) ≤ H ^ 2 := by
  obtain ⟨U, V, hU, hV, hUV, hq, hHq⟩ := positive_coordinates (div_pos hx ht)
  obtain ⟨M, N, hM, hN, hMN, hr, hHr⟩ := positive_coordinates (div_pos hb ht)
  obtain ⟨M', N', hM', hN', hMN', hr', hHr'⟩ := positive_coordinates (div_pos hb' ht)
  have hratio : x / b = ((N * U : ℕ) : ℚ) / (M * V : ℕ) := by
    have he : x / b = (x / t) / (b / t) := by field_simp
    rw [he, hq, hr]
    push_cast
    field_simp
  have hratio' : x / b' = ((N' * U : ℕ) : ℚ) / (M' * V : ℕ) := by
    have he : x / b' = (x / t) / (b' / t) := by field_simp
    rw [he, hq, hr']
    push_cast
    field_simp
  let d := Nat.gcd (Interfaces.ratioSum (x / b)) (Interfaces.ratioSum (x / b'))
  have hd₁ : d ∣ N * U + M * V := by
    apply (Nat.gcd_dvd_left _ _).trans
    rw [hratio]
    exact natRatioSum_dvd_add (Nat.mul_pos hN hU) (Nat.mul_pos hM hV)
  have hd₂ : d ∣ N' * U + M' * V := by
    apply (Nat.gcd_dvd_right _ _).trans
    rw [hratio']
    exact natRatioSum_dvd_add (Nat.mul_pos hN' hU) (Nat.mul_pos hM' hV)
  have hd : (d : ℤ) ∣ (N : ℤ) * M' - (N' : ℤ) * M := by
    apply common_dvd_determinant U V N M N' M' d hUV.isCoprime
    · exact_mod_cast hd₁
    · exact_mod_cast hd₂
  have hdet : (N : ℤ) * M' - (N' : ℤ) * M ≠ 0 := by
    intro he
    have he' : (N : ℚ) * M' = (N' : ℚ) * M := by
      exact_mod_cast (sub_eq_zero.mp he)
    have heq : b / t = b' / t := by
      rw [hr, hr', div_eq_div_iff (by exact_mod_cast hN.ne') (by exact_mod_cast hN'.ne')]
      nlinarith only [he']
    exact hbb' ((div_left_inj' ht.ne').mp heq)
  have hle : d ≤ ((N : ℤ) * M' - (N' : ℤ) * M).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hdet)
      (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hd))
  have hMle : M ≤ H := (le_max_left M N).trans (hHr ▸ hB)
  have hNle : N ≤ H := (le_max_right M N).trans (hHr ▸ hB)
  have hM'le : M' ≤ H := (le_max_left M' N').trans (hHr' ▸ hB')
  have hN'le : N' ≤ H := (le_max_right M' N').trans (hHr' ▸ hB')
  have hdetle : ((N : ℤ) * M' - (N' : ℤ) * M).natAbs ≤ H ^ 2 := by
    have he := determinant_abs_le_square (N : ℝ) M N' M' H
      ⟨by positivity, by exact_mod_cast hNle⟩
      ⟨by positivity, by exact_mod_cast hMle⟩
      ⟨by positivity, by exact_mod_cast hN'le⟩
      ⟨by positivity, by exact_mod_cast hM'le⟩
    have he' : |(N : ℤ) * M' - (N' : ℤ) * M| ≤ (H : ℤ) ^ 2 := by
      exact_mod_cast he
    simpa only [← Int.natCast_natAbs, ← Nat.cast_pow, Nat.cast_le] using he'
  exact hle.trans hdetle

/-- The ordered gcd product absorbs every nonmaximal valuation. -/
lemma anchor_prod_dvd_lcm_mul_gcds {J : Type*} [DecidableEq J]
    (A : Finset J) (hA : A.Nonempty) (c : J → ℕ) (hc : ∀ i ∈ A, c i ≠ 0) :
    (∏ i ∈ A, c i) ∣ A.lcm c * (∏ i ∈ A, ∏ j ∈ A, if i = j then 1 else Nat.gcd (c i) (c j)) := by
  let g : J → J → ℕ := fun i j ↦ if i = j then 1 else Nat.gcd (c i) (c j)
  have hg : ∀ i ∈ A, ∀ j ∈ A, g i j ≠ 0 := by
    intro i hi j hj
    by_cases hij : i = j
    · simp [g, hij]
    · simpa [g, hij] using (Nat.gcd_pos_of_pos_left (c j) (Nat.pos_of_ne_zero (hc i hi))).ne'
  have hgp : (∏ i ∈ A, ∏ j ∈ A, g i j) ≠ 0 := by
    exact Finset.prod_ne_zero_iff.mpr fun i hi ↦ Finset.prod_ne_zero_iff.mpr (hg i hi)
  have hL : A.lcm c ≠ 0 := Finset.lcm_ne_zero_iff.mpr hc
  apply factorization_divides (Finset.prod_ne_zero_iff.mpr hc) (mul_ne_zero hL hgp)
  intro p
  obtain ⟨j, hj, he⟩ := lcm_factorization_attained A hA c hc p
  have hmax : ∀ i ∈ A, (c i).factorization p ≤ (c j).factorization p := by
    intro i hi
    rw [← he]
    exact (Nat.factorization_le_iff_dvd (hc i hi) hL).mpr (Finset.dvd_lcm hi) p
  have hrow : ∑ i ∈ A.erase j, (c i).factorization p ≤
      ∑ i ∈ A, ∑ l ∈ A, (g i l).factorization p := by
    calc
      _ = ∑ i ∈ A.erase j, (g i j).factorization p := by
        apply Finset.sum_congr rfl
        intro i hi
        have hij := (Finset.mem_erase.mp hi).1
        have hiA := (Finset.mem_erase.mp hi).2
        simp only [g, if_neg hij]
        rw [Nat.factorization_gcd (hc i hiA) (hc j hj), Finsupp.inf_apply,
          Nat.min_eq_left (hmax i hiA)]
      _ ≤ ∑ i ∈ A, (g i j).factorization p :=
        Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
      _ ≤ ∑ i ∈ A, ∑ l ∈ A, (g i l).factorization p := by
        apply Finset.sum_le_sum
        intro i hi
        exact Finset.single_le_sum (f := fun l ↦ (g i l).factorization p)
          (fun _ _ ↦ Nat.zero_le _) hj
  have hfac : (∏ i ∈ A, ∏ j ∈ A, g i j).factorization p =
      ∑ i ∈ A, ∑ j ∈ A, (g i j).factorization p := by
    rw [Nat.factorization_prod_apply (fun i hi ↦ Finset.prod_ne_zero_iff.mpr (hg i hi))]
    exact Finset.sum_congr rfl (fun i hi ↦ Nat.factorization_prod_apply (hg i hi))
  change (∏ i ∈ A, c i).factorization p ≤
    (A.lcm c * (∏ i ∈ A, ∏ j ∈ A, g i j)).factorization p
  rw [Nat.factorization_mul hL hgp, Finsupp.add_apply, he,
    Nat.factorization_prod_apply hc, hfac]
  have hs := Finset.sum_erase_add A (fun i ↦ (c i).factorization p) hj
  omega

end E126Architecture
