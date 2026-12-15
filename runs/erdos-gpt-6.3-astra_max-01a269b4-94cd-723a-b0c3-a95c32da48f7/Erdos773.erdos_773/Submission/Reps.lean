import Mathlib

/-! Subpower representation counts via divisors in the Gaussian integers. -/

open Filter Finset

noncomputable section

namespace E773
namespace Reps

open UniqueFactorizationMonoid

private def gnorm : GaussianInt →* ℕ :=
  Int.natAbsHom.toMonoidHom.comp Zsqrtd.normMonoidHom

private def box (B : ℕ) : Finset GaussianInt :=
  let I := Icc (-(B : ℤ)) B
  (I ×ˢ I).image fun p => ⟨p.1, p.2⟩

private lemma mem_box {z : GaussianInt} {B : ℕ} (hz : gnorm z ≤ B) : z ∈ box B := by
  have h : z.norm ≤ (B : ℤ) := (GaussianInt.abs_natCast_norm z).symm.le.trans (Int.ofNat_le.mpr hz)
  rw [Zsqrtd.norm_def] at h
  refine mem_image.mpr ⟨(z.re, z.im), mem_product.mpr ⟨mem_Icc.mpr ?_, mem_Icc.mpr ?_⟩, rfl⟩
  all_goals
    dsimp
    constructor <;> nlinarith [Int.le_self_sq z.re, Int.le_self_sq (-z.re),
      Int.le_self_sq z.im, Int.le_self_sq (-z.im), sq_nonneg z.re, sq_nonneg z.im]

private lemma bernoulli {A u : ℝ} (hA : 1 ≤ A) (hu : 1 ≤ u) (h : 1 ≤ A * (u - 1)) (k : ℕ) :
    (k : ℝ) + 1 ≤ A * u ^ k := by
  calc
    _ ≤ A * (1 + k * (u - 1)) := by
      nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) k)]
    _ ≤ A * u ^ k := by
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      simpa only [add_sub_cancel] using one_add_mul_le_pow (a := u - 1) (by linarith) k

private lemma eventually_rpow_ge {δ : ℝ} (hδ : 0 < δ) (C : ℝ) :
    ∀ᶠ N : ℕ in atTop, C ≤ (N : ℝ) ^ δ :=
  ((tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop C)

/-- A prime of multiplicity `k` costs only its norm to the power `kδ`,
except on a fixed finite set where one extra constant per prime suffices. -/
private lemma prime_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : Finset GaussianInt, ∃ C : ℝ, 1 ≤ C ∧ ∀ p : GaussianInt, Prime p → ∀ k : ℕ,
      (k : ℝ) + 1 ≤ (if p ∈ B then C else 1) * ((gnorm p : ℝ) ^ k) ^ δ := by
  obtain ⟨b, hb⟩ := eventually_atTop.mp (eventually_rpow_ge hδ 2)
  let C := max 1 ((2 : ℝ) ^ δ - 1)⁻¹
  have hC : 1 ≤ C := le_max_left _ _
  refine ⟨box b, C, hC, ?_⟩
  intro p hp k
  have hp₀ : gnorm p ≠ 0 := Int.natAbs_ne_zero.mpr (GaussianInt.norm_eq_zero.not.mpr hp.ne_zero)
  have hp₁ : gnorm p ≠ 1 := fun h => hp.not_isUnit (Zsqrtd.norm_eq_one_iff.mp h)
  have hp₂ : (2 : ℝ) ≤ gnorm p := by exact_mod_cast (show 2 ≤ gnorm p by omega)
  have h₂ := Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hδ
  have hu := Real.rpow_le_rpow (by norm_num) hp₂ hδ.le
  rw [← Real.rpow_natCast_mul (by positivity), mul_comm (k : ℝ), Real.rpow_mul_natCast (by positivity)]
  split_ifs with h
  · apply bernoulli hC (h₂.le.trans hu)
    calc
      1 = ((2 : ℝ) ^ δ - 1)⁻¹ * (2 ^ δ - 1) := (inv_mul_cancel₀ (by linarith)).symm
      _ ≤ C * ((gnorm p : ℝ) ^ δ - 1) :=
        mul_le_mul (le_max_right _ _) (sub_le_sub hu le_rfl) (by linarith) (by linarith)
  · have hbig := hb (gnorm p) (le_of_not_ge (mt mem_box h))
    exact bernoulli le_rfl (h₂.le.trans hu) (by linarith) k

private lemma submultiset_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ m : Multiset GaussianInt, (∀ p ∈ m, Prime p) →
      ((Iic m).card : ℝ) ≤ A * (gnorm m.prod : ℝ) ^ δ := by
  obtain ⟨B, C, hC, h⟩ := prime_bound hδ
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  refine ⟨C ^ B.card, by positivity, ?_⟩
  intro m hm
  rw [Multiset.card_Iic, Nat.cast_prod, Finset.prod_multiset_count m, map_prod, Nat.cast_prod]
  simp only [Nat.cast_add, Nat.cast_one, map_pow, Nat.cast_pow]
  calc
    _ ≤ ∏ p ∈ m.toFinset, (if p ∈ B then C else 1) * ((gnorm p : ℝ) ^ m.count p) ^ δ := by
      exact prod_le_prod (fun _ _ => by positivity)
        (fun p hp => h p (hm p (Multiset.mem_toFinset.mp hp)) _)
    _ ≤ _ := by
      rw [prod_mul_distrib, prod_ite_mem _ B (fun _ => C), prod_const,
        Real.finsetProd_rpow _ _ (fun _ _ => by positivity)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC (card_le_card inter_subset_right))
        (by positivity)

/-- Every divisor is a subproduct of the normalized prime factors, times a unit. -/
private lemma gaussian_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ z : GaussianInt, z ≠ 0 → ∃ D : Finset GaussianInt,
      (∀ x, x ∣ z → x ∈ D) ∧ (D.card : ℝ) ≤ A * (gnorm z : ℝ) ^ δ := by
  let : StrongNormalizationMonoid GaussianInt := UniqueFactorizationMonoid.strongNormalizationMonoid
  obtain ⟨C, hC, h⟩ := submultiset_bound hδ
  refine ⟨(box 1).card * C, by positivity, ?_⟩
  intro z hz
  let m := normalizedFactors z
  refine ⟨(box 1 ×ˢ Iic m).image (fun p => p.2.prod * p.1), ?_, ?_⟩
  · intro x hx
    have hx₀ := ne_zero_of_dvd_ne_zero hz hx
    obtain ⟨u, hu⟩ := prod_normalizedFactors hx₀
    have hu' : gnorm ↑u = 1 := Zsqrtd.norm_eq_one_iff.mpr u.isUnit
    exact mem_image.mpr ⟨(↑u, normalizedFactors x), mem_product.mpr ⟨mem_box hu'.le,
      mem_Iic.mpr ((dvd_iff_normalizedFactors_le_normalizedFactors hx₀ hz).mp hx)⟩, hu⟩
  · have he : gnorm m.prod = gnorm z :=
      congrArg Int.natAbs (Zsqrtd.norm_eq_of_associated (by norm_num) (prod_normalizedFactors hz))
    refine (Nat.cast_le.mpr card_image_le).trans ?_
    rw [card_product, Nat.cast_mul, mul_assoc, ← he]
    exact mul_le_mul_of_nonneg_left (h m prime_of_normalized_factor) (by positivity)

/-- For an ordinary integer the Gaussian norm is the square of its absolute value.
Use exponent `ε / 4` on the norm and absorb the constant in `N ^ (ε / 2)`. -/
private lemma gaussian_subpow (ε : ℝ) (h : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ n : ℤ, n ≠ 0 → n.natAbs ≤ N → ∃ D : Finset GaussianInt,
      (∀ x, x ∣ (n : GaussianInt) → x ∈ D) ∧ (D.card : ℝ) ≤ (N : ℝ) ^ ε := by
  have hδ : 0 < ε / 4 := by positivity
  obtain ⟨C, hC, hD⟩ := gaussian_bound hδ
  filter_upwards [eventually_rpow_ge (half_pos h) C, eventually_gt_atTop 0] with N hCN hN
  intro n hn hnN
  obtain ⟨D, hmem, hc⟩ := hD n (Int.cast_ne_zero.mpr hn)
  refine ⟨D, hmem, hc.trans ?_⟩
  have he : gnorm (n : GaussianInt) = n.natAbs ^ 2 := by
    change (Zsqrtd.norm (n : GaussianInt)).natAbs = _
    rw [Zsqrtd.norm_intCast, Int.natAbs_mul, sq]
  rw [he, Nat.cast_pow]
  calc
    _ ≤ (N : ℝ) ^ (ε / 2) * ((N : ℝ) ^ 2) ^ (ε / 4) := by gcongr
    _ = (N : ℝ) ^ ε := by
      rw [← Real.rpow_natCast_mul (by positivity), ← Real.rpow_add (by positivity)]
      congr 1
      push_cast
      ring

end Reps

/-- A uniform subpower bound for representations by products, sums of squares
and differences of squares. There is no box restriction on the pairs. -/
theorem reps_subpow (ε : ℝ) (h : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ n : ℤ, n ≠ 0 → n.natAbs ≤ N → ∀ S : Finset (ℤ × ℤ),
      ((∀ p ∈ S, p.1 * p.2 = n) ∨ (∀ p ∈ S, p.1 ^ 2 + p.2 ^ 2 = n) ∨
        (∀ p ∈ S, p.1 ^ 2 - p.2 ^ 2 = n)) → (S.card : ℝ) ≤ (N : ℝ) ^ ε := by
  filter_upwards [Reps.gaussian_subpow ε h] with N hN
  intro n hn hnN S hS
  obtain ⟨D, hD, hc⟩ := hN n hn hnN
  refine (Nat.cast_le.mpr ?_).trans hc
  -- If the pair can be recovered from two factors, just remember the first.
  have hprod (f g : ℤ × ℤ → ℤ) (hfg : ∀ p ∈ S, f p * g p = n)
      (hinj : ∀ p q, f p = f q → g p = g q → p = q) : S.card ≤ D.card := by
    apply card_le_card_of_injOn (fun p => (f p : GaussianInt))
    · intro p hp
      exact hD _ ((Zsqrtd.intCast_dvd_intCast _ _).mpr ⟨g p, (hfg p hp).symm⟩)
    · intro p hp q hq he
      have hf : f p = f q := Int.cast_inj.mp he
      have hne : f p ≠ 0 := fun h₀ => hn (by rw [← hfg p hp, h₀, zero_mul])
      exact hinj p q hf (mul_left_cancel₀ hne (by rw [hfg p hp, hf, hfg q hq]))
  rcases hS with hmul | hadd | hsub
  · exact hprod Prod.fst Prod.snd hmul (fun _ _ => Prod.ext)
  · apply card_le_card_of_injOn (fun p => (⟨p.1, p.2⟩ : GaussianInt))
    · intro p hp
      let z : GaussianInt := ⟨p.1, p.2⟩
      have he : z.norm = n := by
        rw [← hadd p hp, Zsqrtd.norm_def]
        dsimp [z]
        ring
      exact hD z ⟨star z, by rw [← Zsqrtd.norm_eq_mul_conj, he]⟩
    · intro p _ q _ he
      exact Prod.ext (congrArg Zsqrtd.re he) (congrArg Zsqrtd.im he)
  · apply hprod (fun p => p.1 + p.2) (fun p => p.1 - p.2)
    · intro p hp
      exact (sq_sub_sq _ _).symm.trans (hsub p hp)
    · intro p q h₁ h₂
      exact Prod.ext (by omega) (by omega)

/-- Uniform divisor bound, including `n = 0` since `Nat.divisors 0 = ∅`. -/
theorem divisors_subpow (ε : ℝ) (h : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ n ≤ N, (n.divisors.card : ℝ) ≤ (N : ℝ) ^ ε := by
  filter_upwards [Reps.gaussian_subpow ε h] with N hN
  intro n hnN
  by_cases hn : n = 0
  · rw [hn, Nat.divisors_zero, card_empty, Nat.cast_zero]
    positivity
  obtain ⟨D, hD, hc⟩ := hN n (Int.natCast_ne_zero.mpr hn) (by simpa using hnN)
  refine (Nat.cast_le.mpr ?_).trans hc
  refine card_le_card_of_injOn (fun d => (d : GaussianInt)) ?_ Nat.cast_injective.injOn
  intro d hd
  apply hD
  rw [Int.cast_natCast]
  exact map_dvd (Nat.castRingHom GaussianInt) (Nat.dvd_of_mem_divisors hd)

end E773
