import Submission.ShortInterval
import Submission.DivisorSubpower

set_option autoImplicit false

/-!
# Polynomial-diameter product bounds

The general estimates take a divisor-subpower bound as an explicit hypothesis;
the final integer results discharge it using `Submission.DivisorSubpower`.
For nonempty sets the conclusion has the usual form `|A A| ≥ c |A|^(2-ε)`.
For arbitrary sets we also give an equivalent empty-set-safe form.  The literal
usual form for *every* set cannot hold at `ε = 2`: real `0 ^ 0` is `1`.
-/

open scoped Pointwise

namespace ShortIntervalPower

/-- The divisor input controls the short-interval multiplicity bound uniformly,
including at `H = 0`. -/
theorem multiplicity_bound_subpower
    (hdiv : ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ,
      (m.divisors.card : ℝ) ≤ C * (max 1 (m : ℝ)) ^ η)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ D : ℝ, 0 < D ∧ ∀ H : ℕ,
      ((max 2 ((Finset.Iic (H ^ 4)).sup (fun m : ℕ => m.divisors.card)) : ℕ) : ℝ) ≤
        D * (max 1 (H : ℝ)) ^ δ := by
  obtain ⟨C, hC, hCbound⟩ := hdiv (δ / 4) (by positivity)
  let D : ℝ := max 2 C
  have hD : 0 < D := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_max_left _ _)
  refine ⟨D, hD, ?_⟩
  intro H
  have hH : (1 : ℝ) ≤ max 1 (H : ℝ) := le_max_left _ _
  have hH0 : (0 : ℝ) ≤ max 1 (H : ℝ) := le_trans zero_le_one hH
  have hdivsmall (m : ℕ) (hm : m ≤ H ^ 4) :
      (m.divisors.card : ℝ) ≤ C * (max 1 (H : ℝ)) ^ δ := by
    have hmR : (m : ℝ) ≤ (H : ℝ) ^ 4 := by exact_mod_cast hm
    have hmax : max 1 (m : ℝ) ≤ (max 1 (H : ℝ)) ^ (4 : ℕ) := by
      refine max_le (one_le_pow₀ hH) ?_
      exact hmR.trans (pow_le_pow_left₀ (Nat.cast_nonneg H) (le_max_right _ _) 4)
    have hpow : (max 1 (m : ℝ)) ^ (δ / 4) ≤ (max 1 (H : ℝ)) ^ δ := by
      calc
        _ ≤ ((max 1 (H : ℝ)) ^ (4 : ℕ)) ^ (δ / 4) :=
          Real.rpow_le_rpow (by positivity) hmax (by positivity)
        _ = (max 1 (H : ℝ)) ^ δ := by
          rw [← Real.rpow_natCast_mul hH0 4 (δ / 4)]
          congr 1
          ring
    exact (hCbound m).trans (mul_le_mul_of_nonneg_left hpow hC.le)
  have hsup :
      (((Finset.Iic (H ^ 4)).sup (fun m : ℕ => m.divisors.card) : ℕ) : ℝ) ≤
        C * (max 1 (H : ℝ)) ^ δ := by
    obtain ⟨m, hm, hmaxeq⟩ := Finset.sup_mem_of_nonempty
      (s := Finset.Iic (H ^ 4)) (f := fun m : ℕ => m.divisors.card)
      Finset.nonempty_Iic
    rw [← hmaxeq]
    exact hdivsmall m (Finset.mem_Iic.mp hm)
  have hpow_one : (1 : ℝ) ≤ (max 1 (H : ℝ)) ^ δ := Real.one_le_rpow hH hδ.le
  have htwo : (2 : ℝ) ≤ D * (max 1 (H : ℝ)) ^ δ := by
    calc
      (2 : ℝ) ≤ D := le_max_left _ _
      _ = D * 1 := (mul_one D).symm
      _ ≤ D * (max 1 (H : ℝ)) ^ δ := mul_le_mul_of_nonneg_left hpow_one hD.le
  have hsupD :
      (((Finset.Iic (H ^ 4)).sup (fun m : ℕ => m.divisors.card) : ℕ) : ℝ) ≤
        D * (max 1 (H : ℝ)) ^ δ :=
    hsup.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg hH0 δ))
  simpa only [Nat.cast_max, Nat.cast_ofNat] using max_le htwo hsupD

/-- Near-quadratic product growth for nonempty finite sets of positive naturals.
The polynomial exponent `K` may even be zero.  The divisor bound is an explicit
hypothesis; the constant is uniform in the set and its location. -/
theorem product_cardinality_bound_pow_nonempty
    (hdiv : ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ,
      (m.divisors.card : ℝ) ≤ C * (max 1 (m : ℝ)) ^ η)
    (K : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℕ, A.Nonempty →
      (∀ x ∈ A, 0 < x) →
      (∀ x ∈ A, ∀ y ∈ A, Nat.dist x y ≤ A.card ^ K) →
      c * (A.card : ℝ) ^ (2 - ε) ≤ ((A * A).card : ℝ) := by
  have hK : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
  let δ : ℝ := ε / ((K + 1 : ℕ) : ℝ)
  have hδ : 0 < δ := div_pos hε hK
  obtain ⟨D, hD, hbound⟩ := multiplicity_bound_subpower hdiv δ hδ
  refine ⟨D⁻¹, inv_pos.mpr hD, ?_⟩
  intro A hnonempty hpos hdiam
  let n : ℝ := A.card
  have hn1 : (1 : ℝ) ≤ n := by
    have hn : 1 ≤ A.card := Finset.card_pos.mpr hnonempty
    dsimp [n]
    exact_mod_cast hn
  have hnpos : 0 < n := lt_of_lt_of_le zero_lt_one hn1
  have hn0 : 0 ≤ n := hnpos.le
  have hH : max 1 (((A.card ^ K : ℕ) : ℝ)) ≤ n ^ (K + 1) := by
    refine max_le (one_le_pow₀ hn1) ?_
    simpa only [Nat.cast_pow] using
      (pow_le_pow_right₀ hn1 (Nat.le_succ K))
  have hmult :
      ((max 2 ((Finset.Iic ((A.card ^ K) ^ 4)).sup
        (fun m : ℕ => m.divisors.card)) : ℕ) : ℝ) ≤ D * n ^ ε := by
    calc
      _ ≤ D * (max 1 (((A.card ^ K : ℕ) : ℝ))) ^ δ := hbound (A.card ^ K)
      _ ≤ D * (n ^ (K + 1)) ^ δ :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hH hδ.le) hD.le
      _ = D * n ^ ε := by
        rw [← Real.rpow_natCast_mul hn0 (K + 1) δ]
        have hcancel : ((K + 1 : ℕ) : ℝ) * δ = ε :=
          mul_div_cancel₀ ε (ne_of_gt hK)
        rw [hcancel]
  have hcard : n ^ 2 ≤ D * n ^ ε * ((A * A).card : ℝ) := by
    have hnat := ShortIntervalProduct.product_cardinality_bound_explicit
      A (A.card ^ K) hpos hdiam
    have hreal : n ^ 2 ≤
        ((max 2 ((Finset.Iic ((A.card ^ K) ^ 4)).sup
          (fun m : ℕ => m.divisors.card)) : ℕ) : ℝ) * ((A * A).card : ℝ) := by
      dsimp [n]
      exact_mod_cast hnat
    exact hreal.trans (mul_le_mul_of_nonneg_right hmult (Nat.cast_nonneg _))
  have hpow : n ^ (2 - ε) * n ^ ε = n ^ (2 : ℕ) := by
    rw [← Real.rpow_add hnpos]
    have hexp : (2 : ℝ) - ε + ε = 2 := by ring
    rw [hexp, Real.rpow_two]
  apply (inv_mul_le_iff₀ hD).2
  refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos hnpos ε)
  calc
    n ^ (2 - ε) * n ^ ε = n ^ (2 : ℕ) := hpow
    _ ≤ D * n ^ ε * ((A * A).card : ℝ) := hcard
    _ = (D * ((A * A).card : ℝ)) * n ^ ε := by ring


/-- The unregularized estimate holds for all sets except in the single genuinely
impossible case: an empty set with `ε = 2`.  In particular, for each `ε ≠ 2`
this is precisely the usual estimate for all finite positive sets. -/
theorem product_cardinality_bound_pow
    (hdiv : ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ,
      (m.divisors.card : ℝ) ≤ C * (max 1 (m : ℝ)) ^ η)
    (K : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℕ,
      (∀ x ∈ A, 0 < x) →
      (∀ x ∈ A, ∀ y ∈ A, Nat.dist x y ≤ A.card ^ K) →
      (A.Nonempty ∨ ε ≠ 2) →
      c * (A.card : ℝ) ^ (2 - ε) ≤ ((A * A).card : ℝ) := by
  obtain ⟨c, hc, hbound⟩ := product_cardinality_bound_pow_nonempty hdiv K ε hε
  refine ⟨c, hc, ?_⟩
  intro A hpos hdiam hgood
  by_cases hA : A.Nonempty
  · exact hbound A hA hpos hdiam
  · have hεne : ε ≠ 2 := hgood.resolve_left hA
    have hdiff : (2 : ℝ) - ε ≠ 0 := by
      intro h
      apply hεne
      linarith
    have hempty : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    subst A
    simp [Real.zero_rpow hdiff]

/-- For `ε ≠ 2`, the standard real-power conclusion holds even for the empty
set, with no lower or upper restriction on the positive `ε`. -/
theorem product_cardinality_bound_pow_of_ne_two
    (hdiv : ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ,
      (m.divisors.card : ℝ) ≤ C * (max 1 (m : ℝ)) ^ η)
    (K : ℕ) (ε : ℝ) (hε : 0 < ε) (hεne : ε ≠ 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℕ,
      (∀ x ∈ A, 0 < x) →
      (∀ x ∈ A, ∀ y ∈ A, Nat.dist x y ≤ A.card ^ K) →
      c * (A.card : ℝ) ^ (2 - ε) ≤ ((A * A).card : ℝ) := by
  obtain ⟨c, hc, hbound⟩ := product_cardinality_bound_pow hdiv K ε hε
  exact ⟨c, hc, fun A hpos hdiam => hbound A hpos hdiam (Or.inr hεne)⟩

/-- An all-set, all-positive-`ε` formulation.  Its left-hand side is exactly
`c * |A|^(2-ε)` when `A` is nonempty, and is zero when `A` is empty. -/
theorem product_cardinality_bound_pow_all
    (hdiv : ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ,
      (m.divisors.card : ℝ) ≤ C * (max 1 (m : ℝ)) ^ η)
    (K : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℕ,
      (∀ x ∈ A, 0 < x) →
      (∀ x ∈ A, ∀ y ∈ A, Nat.dist x y ≤ A.card ^ K) →
      c * (A.card : ℝ) * (max 1 (A.card : ℝ)) ^ (1 - ε) ≤
        ((A * A).card : ℝ) := by
  obtain ⟨c, hc, hbound⟩ := product_cardinality_bound_pow_nonempty hdiv K ε hε
  refine ⟨c, hc, ?_⟩
  intro A hpos hdiam
  by_cases hA : A.Nonempty
  · have hn : 1 ≤ (A.card : ℝ) := by
      have hcard : 1 ≤ A.card := Finset.card_pos.mpr hA
      exact_mod_cast hcard
    have hnpos : 0 < (A.card : ℝ) := lt_of_lt_of_le zero_lt_one hn
    have hidentity : (A.card : ℝ) * (max 1 (A.card : ℝ)) ^ (1 - ε) =
        (A.card : ℝ) ^ (2 - ε) := by
      rw [max_eq_right hn]
      conv_lhs => arg 1; rw [← Real.rpow_one (A.card : ℝ)]
      rw [← Real.rpow_add hnpos]
      congr 1
      ring
    calc
      c * (A.card : ℝ) * (max 1 (A.card : ℝ)) ^ (1 - ε) =
          c * ((A.card : ℝ) * (max 1 (A.card : ℝ)) ^ (1 - ε)) := by ring
      _ = c * (A.card : ℝ) ^ (2 - ε) := by rw [hidentity]
      _ ≤ ((A * A).card : ℝ) := hbound A hA hpos hdiam
  · have hempty : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    subst A
    simp

/-- The unqualified target with all sets and `ε = 2` is false under Lean's
standard real-power convention, independently of the divisor hypothesis. -/
theorem no_unqualified_bound_at_two (K : ℕ) :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℕ,
      (∀ x ∈ A, 0 < x) →
      (∀ x ∈ A, ∀ y ∈ A, Nat.dist x y ≤ A.card ^ K) →
      c * (A.card : ℝ) ^ ((2 : ℝ) - 2) ≤ ((A * A).card : ℝ) := by
  rintro ⟨c, hc, hbound⟩
  have hpos : ∀ x ∈ (∅ : Finset ℕ), 0 < x := by simp
  have hdiam : ∀ x ∈ (∅ : Finset ℕ), ∀ y ∈ (∅ : Finset ℕ),
      Nat.dist x y ≤ (∅ : Finset ℕ).card ^ K := by simp
  have h := hbound ∅ hpos hdiam
  simp only [Finset.empty_mul, Finset.card_empty, Nat.cast_zero, sub_self,
    Real.rpow_zero, mul_one] at h
  exact (not_le_of_gt hc) h


/-! ## Integer sets and translation -/

/-- The positive natural absolute values of an integer set. -/
def positiveAbs (A : Finset ℤ) : Finset ℕ := (A.image Int.natAbs).erase 0

/-- Absolute value is one-Lipschitz for the integer distance. -/
theorem nat_dist_natAbs_le (x y : ℤ) :
    Nat.dist x.natAbs y.natAbs ≤ (x - y).natAbs := by
  have heq : Nat.dist x.natAbs y.natAbs =
      ((x.natAbs : ℤ) - (y.natAbs : ℤ)).natAbs := by
    rcases le_total x.natAbs y.natAbs with h | h
    · rw [Nat.dist_eq_sub_of_le h, Int.natAbs_natCast_sub_natCast_of_le h]
    · rw [Nat.dist_eq_sub_of_le_right h, Int.natAbs_natCast_sub_natCast_of_ge h]
  have hcast : ((Nat.dist x.natAbs y.natAbs : ℕ) : ℤ) ≤ ((x - y).natAbs : ℤ) := by
    rw [heq]
    simpa only [Int.abs_eq_natAbs] using (abs_abs_sub_abs_le_abs_sub x y)
  exact_mod_cast hcast

/-- Each natural absolute value has at most two integer preimages. -/
theorem card_le_two_mul_card_image_natAbs (A : Finset ℤ) :
    A.card ≤ 2 * (A.image Int.natAbs).card := by
  apply Finset.card_le_mul_card_image A 2
  intro b _
  have hsub : (A.filter fun z => z.natAbs = b) ⊆ ({(b : ℤ), -(b : ℤ)} : Finset ℤ) := by
    intro z hz
    have hz' : z.natAbs = b := (Finset.mem_filter.mp hz).2
    simpa only [Finset.mem_insert, Finset.mem_singleton] using (Int.natAbs_eq_iff.mp hz')
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

/-- Erasing zero costs at most one absolute value. -/
theorem card_le_two_mul_positiveAbs_card_add_one (A : Finset ℤ) :
    A.card ≤ 2 * ((positiveAbs A).card + 1) := by
  have himage : (A.image Int.natAbs).card ≤ (positiveAbs A).card + 1 := by
    by_cases hzero : 0 ∈ A.image Int.natAbs
    · have h := Finset.card_erase_add_one hzero
      simp [positiveAbs, h]
    · simp [positiveAbs, hzero]
  have h := card_le_two_mul_card_image_natAbs A
  omega

/-- Absolute-value products are images of integer products, so no more numerous. -/
theorem positiveAbs_product_card_le (A : Finset ℤ) :
    ((positiveAbs A) * (positiveAbs A)).card ≤ (A * A).card := by
  have hsub : positiveAbs A ⊆ A.image Int.natAbs := Finset.erase_subset _ _
  have hprod : (A * A).image Int.natAbs = A.image Int.natAbs * A.image Int.natAbs :=
    Finset.image_mul Int.natAbsHom
  calc
    _ ≤ (A.image Int.natAbs * A.image Int.natAbs).card :=
      Finset.card_le_card (Finset.mul_subset_mul hsub hsub)
    _ = ((A * A).image Int.natAbs).card := by rw [hprod]
    _ ≤ (A * A).card := Finset.card_image_le


/-- Polynomial-diameter near-quadratic growth for arbitrary nonempty integer
sets, with no sign or nonzero assumption. -/
theorem integer_product_cardinality_bound_pow_nonempty
    (hdiv : ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ,
      (m.divisors.card : ℝ) ≤ C * (max 1 (m : ℝ)) ^ η)
    (K : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℤ, A.Nonempty →
      (∀ x ∈ A, ∀ y ∈ A, (x - y).natAbs ≤ A.card ^ K) →
      c * (A.card : ℝ) ^ (2 - ε) ≤ ((A * A).card : ℝ) := by
  let δ : ℝ := min ε 1
  have hδ : 0 < δ := lt_min hε zero_lt_one
  have hδε : δ ≤ ε := min_le_left _ _
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hp0 : 0 ≤ (2 : ℝ) - δ := by linarith
  have hp2 : (2 : ℝ) - δ ≤ 2 := by linarith
  obtain ⟨c0, hc0, hnat⟩ := product_cardinality_bound_pow_nonempty hdiv (3 * K) δ hδ
  let c : ℝ := min (c0 / 9) (1 / 16)
  have hc : 0 < c := lt_min (by positivity) (by norm_num)
  have hc9 : 9 * c ≤ c0 := by
    have h := min_le_left (c0 / 9) (1 / 16 : ℝ)
    dsimp [c]
    linarith
  have hc16 : 16 * c ≤ 1 := by
    have h := min_le_right (c0 / 9) (1 / 16 : ℝ)
    dsimp [c]
    linarith
  refine ⟨c, hc, ?_⟩
  intro A hA hdiam
  let B : Finset ℕ := positiveAbs A
  let n : ℝ := A.card
  let q : ℝ := B.card
  have hn1 : 1 ≤ n := by
    dsimp [n]
    have h : 1 ≤ A.card := Finset.card_pos.mpr hA
    exact_mod_cast h
  have hn0 : 0 ≤ n := le_trans zero_le_one hn1
  have hnpower : n ^ (2 - ε) ≤ n ^ (2 - δ) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hAprod : (1 : ℝ) ≤ ((A * A).card : ℝ) := by
    have h : 1 ≤ (A * A).card := Finset.card_pos.mpr (hA.mul hA)
    exact_mod_cast h
  have hnB : A.card ≤ 2 * (B.card + 1) := card_le_two_mul_positiveAbs_card_add_one A
  by_cases hB2 : 2 ≤ B.card
  · have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
    have hBpos : ∀ x ∈ B, 0 < x := by
      intro x hx
      have hx' : x ∈ (A.image Int.natAbs).erase 0 := hx
      exact Nat.pos_of_ne_zero (Finset.mem_erase.mp hx').1
    have hn3q : A.card ≤ 3 * B.card := by omega
    have hnq3 : A.card ≤ B.card ^ 3 := by
      have hq2 : 3 ≤ B.card ^ 2 := by nlinarith
      calc
        _ ≤ 3 * B.card := hn3q
        _ ≤ B.card ^ 2 * B.card := Nat.mul_le_mul_right B.card hq2
        _ = B.card ^ 3 := by ring
    have hpowers : A.card ^ K ≤ B.card ^ (3 * K) := by
      calc
        _ ≤ (B.card ^ 3) ^ K := Nat.pow_le_pow_left hnq3 K
        _ = B.card ^ (3 * K) := by rw [pow_mul]
    have hBdiam : ∀ a ∈ B, ∀ b ∈ B, Nat.dist a b ≤ B.card ^ (3 * K) := by
      intro a ha b hb
      have ha' : a ∈ (A.image Int.natAbs).erase 0 := ha
      have hb' : b ∈ (A.image Int.natAbs).erase 0 := hb
      obtain ⟨x, hx, hax⟩ := Finset.mem_image.mp (Finset.mem_erase.mp ha').2
      obtain ⟨y, hy, hby⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hb').2
      rw [← hax, ← hby]
      exact (nat_dist_natAbs_le x y).trans ((hdiam x hx y hy).trans hpowers)
    have hBcard : c0 * (B.card : ℝ) ^ (2 - δ) ≤ ((B * B).card : ℝ) :=
      hnat B hBne hBpos hBdiam
    have hprod : ((B * B).card : ℝ) ≤ ((A * A).card : ℝ) := by
      have h := positiveAbs_product_card_le A
      exact_mod_cast h
    have hq0 : 0 ≤ q := by
      dsimp [q]
      exact Nat.cast_nonneg _
    have hnle : n ≤ 3 * q := by
      dsimp [n, q]
      exact_mod_cast hn3q
    have h3pow : (3 : ℝ) ^ (2 - δ) ≤ 9 := by
      calc
        _ ≤ (3 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hp2
        _ = 9 := by norm_num [Real.rpow_two]
    have hscale : n ^ (2 - δ) ≤ 9 * q ^ (2 - δ) := by
      calc
        _ ≤ (3 * q) ^ (2 - δ) := Real.rpow_le_rpow hn0 hnle hp0
        _ = (3 : ℝ) ^ (2 - δ) * q ^ (2 - δ) := Real.mul_rpow (by norm_num) hq0
        _ ≤ 9 * q ^ (2 - δ) :=
          mul_le_mul_of_nonneg_right h3pow (Real.rpow_nonneg hq0 _)
    calc
      c * (A.card : ℝ) ^ (2 - ε) = c * n ^ (2 - ε) := rfl
      _ ≤ c * n ^ (2 - δ) := mul_le_mul_of_nonneg_left hnpower hc.le
      _ ≤ c * (9 * q ^ (2 - δ)) := mul_le_mul_of_nonneg_left hscale hc.le
      _ = (9 * c) * q ^ (2 - δ) := by ring
      _ ≤ c0 * q ^ (2 - δ) :=
        mul_le_mul_of_nonneg_right hc9 (Real.rpow_nonneg hq0 _)
      _ ≤ ((B * B).card : ℝ) := hBcard
      _ ≤ ((A * A).card : ℝ) := hprod
  · have hn4 : A.card ≤ 4 := by omega
    have hn4R : n ≤ 4 := by
      dsimp [n]
      exact_mod_cast hn4
    have hnpow2 : n ^ (2 - δ) ≤ n ^ (2 : ℕ) := by
      simpa only [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_le hn1 hp2
    have hnsq : n ^ (2 : ℕ) ≤ 16 := by
      calc
        _ ≤ (4 : ℝ) ^ (2 : ℕ) := pow_le_pow_left₀ hn0 hn4R 2
        _ = 16 := by norm_num
    calc
      c * (A.card : ℝ) ^ (2 - ε) = c * n ^ (2 - ε) := rfl
      _ ≤ c * n ^ (2 - δ) := mul_le_mul_of_nonneg_left hnpower hc.le
      _ ≤ c * 16 := mul_le_mul_of_nonneg_left (hnpow2.trans hnsq) hc.le
      _ = 16 * c := by ring
      _ ≤ 1 := hc16
      _ ≤ ((A * A).card : ℝ) := hAprod


/-- The exact unregularized integer estimate, including all empty sets unless
`ε = 2`.  Zero and negative integer elements are allowed. -/
theorem integer_product_cardinality_bound_pow
    (hdiv : ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ,
      (m.divisors.card : ℝ) ≤ C * (max 1 (m : ℝ)) ^ η)
    (K : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℤ,
      (∀ x ∈ A, ∀ y ∈ A, (x - y).natAbs ≤ A.card ^ K) →
      (A.Nonempty ∨ ε ≠ 2) →
      c * (A.card : ℝ) ^ (2 - ε) ≤ ((A * A).card : ℝ) := by
  obtain ⟨c, hc, hbound⟩ := integer_product_cardinality_bound_pow_nonempty hdiv K ε hε
  refine ⟨c, hc, ?_⟩
  intro A hdiam hgood
  by_cases hA : A.Nonempty
  · exact hbound A hA hdiam
  · have hεne : ε ≠ 2 := hgood.resolve_left hA
    have hdiff : (2 : ℝ) - ε ≠ 0 := by
      intro h
      apply hεne
      linarith
    have hempty : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    subst A
    simp [Real.zero_rpow hdiff]

/-- The integer result in an all-set, all-positive-`ε` form. -/
theorem integer_product_cardinality_bound_pow_all
    (hdiv : ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ,
      (m.divisors.card : ℝ) ≤ C * (max 1 (m : ℝ)) ^ η)
    (K : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℤ,
      (∀ x ∈ A, ∀ y ∈ A, (x - y).natAbs ≤ A.card ^ K) →
      c * (A.card : ℝ) * (max 1 (A.card : ℝ)) ^ (1 - ε) ≤
        ((A * A).card : ℝ) := by
  obtain ⟨c, hc, hbound⟩ := integer_product_cardinality_bound_pow_nonempty hdiv K ε hε
  refine ⟨c, hc, ?_⟩
  intro A hdiam
  by_cases hA : A.Nonempty
  · have hn : 1 ≤ (A.card : ℝ) := by
      have hcard : 1 ≤ A.card := Finset.card_pos.mpr hA
      exact_mod_cast hcard
    have hnpos : 0 < (A.card : ℝ) := lt_of_lt_of_le zero_lt_one hn
    have hidentity : (A.card : ℝ) * (max 1 (A.card : ℝ)) ^ (1 - ε) =
        (A.card : ℝ) ^ (2 - ε) := by
      rw [max_eq_right hn]
      conv_lhs => arg 1; rw [← Real.rpow_one (A.card : ℝ)]
      rw [← Real.rpow_add hnpos]
      congr 1
      ring
    calc
      c * (A.card : ℝ) * (max 1 (A.card : ℝ)) ^ (1 - ε) =
          c * ((A.card : ℝ) * (max 1 (A.card : ℝ)) ^ (1 - ε)) := by ring
      _ = c * (A.card : ℝ) ^ (2 - ε) := by rw [hidentity]
      _ ≤ ((A * A).card : ℝ) := hbound A hA hdiam
  · have hempty : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    subst A
    simp

/-- The same constant works for every integer translation, including those
whose translate contains zero or crosses from positive to negative integers. -/
theorem integer_translate_product_cardinality_bound_pow
    (hdiv : ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ,
      (m.divisors.card : ℝ) ≤ C * (max 1 (m : ℝ)) ^ η)
    (K : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℤ,
      (∀ x ∈ A, ∀ y ∈ A, (x - y).natAbs ≤ A.card ^ K) →
      (A.Nonempty ∨ ε ≠ 2) → ∀ t : ℤ,
      c * (A.card : ℝ) ^ (2 - ε) ≤
        (((A.image fun x => x + t) * (A.image fun x => x + t)).card : ℝ) := by
  obtain ⟨c, hc, hbound⟩ := integer_product_cardinality_bound_pow hdiv K ε hε
  refine ⟨c, hc, ?_⟩
  intro A hdiam hgood t
  let T : Finset ℤ := A.image (fun x => x + t)
  have hcard : T.card = A.card := by
    dsimp [T]
    exact Finset.card_image_of_injective A (fun _ _ h => add_right_cancel h)
  have hdiamT : ∀ x ∈ T, ∀ y ∈ T, (x - y).natAbs ≤ T.card ^ K := by
    intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    have heq : (a + t) - (b + t) = a - b := by ring
    simpa only [hcard, heq] using hdiam a ha b hb
  have hgoodT : T.Nonempty ∨ ε ≠ 2 := by
    rcases hgood with hA | hεne
    · left
      obtain ⟨a, ha⟩ := hA
      exact ⟨a + t, Finset.mem_image.mpr ⟨a, ha, rfl⟩⟩
    · exact Or.inr hεne
  have h := hbound T hdiamT hgoodT
  simpa only [hcard] using h


/-- Unconditional near-quadratic product growth for integer sets of
polynomially bounded diameter.  This does not assume a bound on the offset. -/
theorem integer_polynomial_diameter_product (K : ℕ) (ε : ℝ)
    (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℤ,
      (∀ x ∈ A, ∀ y ∈ A, (x - y).natAbs ≤ A.card ^ K) →
      c * (A.card : ℝ) ^ (2 - ε) ≤ ((A * A).card : ℝ) := by
  obtain ⟨c, hc, hbound⟩ :=
    integer_product_cardinality_bound_pow DivisorSubpower.divisor_bound K ε hε
  refine ⟨c, hc, ?_⟩
  intro A hdiam
  exact hbound A hdiam (Or.inr (by linarith))

/-- The sum-product specification holds for integer sets of each fixed
polynomial diameter.  No unrestricted diameter bound is asserted. -/
theorem erdos_52_polynomial_diameter : ∀ (ε : ℝ), 0 < ε → ε < 1 →
    ∀ K : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ A : Finset ℤ,
      (∀ x ∈ A, ∀ y ∈ A, (x - y).natAbs ≤ A.card ^ K) →
      (max (A + A).card (A * A).card : ℝ) ≥ C * (A.card : ℝ) ^ (2 - ε) := by
  intro ε hε hε1 K
  obtain ⟨C, hC, hbound⟩ := integer_polynomial_diameter_product K ε hε hε1
  refine ⟨C, hC, ?_⟩
  intro A hdiam
  have hp : ((A * A).card : ℝ) ≤ (max (A + A).card (A * A).card : ℝ) := by
    exact_mod_cast (le_max_right (A + A).card (A * A).card)
  exact (hbound A hdiam).trans hp

end ShortIntervalPower

