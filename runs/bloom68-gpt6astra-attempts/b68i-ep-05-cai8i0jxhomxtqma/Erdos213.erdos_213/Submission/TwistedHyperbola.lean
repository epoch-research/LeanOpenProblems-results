import Submission.Hyperbola

/-!
# Hyperbola certificates with a common distance squareclass

The pair expressions need not themselves be rational squares: it suffices that
all belong to one positive rational squareclass. A real similarity removes that
common factor before the rational distance denominators are cleared.
No assertion of unbounded tuples is made here.
-/

open EuclideanGeometry Erdos213.FiniteCertificate

namespace Erdos213.RationalCertificate

/-- A common positive real factor in the squared distances can be removed by
one similarity. The signed distance roots after this similarity are rational. -/
theorem finite_certificate_of_common_squareclass {n : ℕ} {delta : ℝ}
    (hdelta : 0 < delta) (p : Fin n → ℝ²) (hp : Function.Injective p)
    (h3 : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → det3 (p i) (p j) (p k) ≠ 0)
    (h4 : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      det4 (p i) (p j) (p k) (p l) ≠ 0)
    (hsq : ∀ i j, i ≠ j → ∃ r : ℚ,
      squaredDist (p i) (p j) = delta * (r : ℝ) ^ 2) :
    ∃ S : Set ℝ², S.Finite ∧ S.ncard = n ∧ NonTrilinear S ∧
      (∀ Q : Set ℝ², Q ⊆ S ∧ Q.ncard = 4 → ¬ Cospherical Q) ∧
      S.Pairwise (fun a b => dist a b ∈ Set.range Int.cast) := by
  have hsqrt : Real.sqrt delta ≠ 0 := (Real.sqrt_pos.mpr hdelta).ne'
  have hscale : (Real.sqrt delta)⁻¹ ≠ 0 := inv_ne_zero hsqrt
  apply finite_certificate_of_rational_squared_distances
    (fun i => (Real.sqrt delta)⁻¹ • p i)
    ((smul_right_injective ℝ² hscale).comp hp)
  · intro i j k hij hik hjk
    rw [det3_smul]
    exact mul_ne_zero (pow_ne_zero 2 hscale) (h3 i j k hij hik hjk)
  · intro i j k l hij hik hil hjk hjl hkl
    rw [det4_smul]
    exact mul_ne_zero (pow_ne_zero 4 hscale) (h4 i j k l hij hik hil hjk hjl hkl)
  · intro i j hij
    obtain ⟨r, hr⟩ := hsq i j hij
    refine ⟨r, ?_⟩
    rw [squaredDist_smul, hr, inv_pow, Real.sq_sqrt hdelta.le]
    rw [← mul_assoc, inv_mul_cancel₀ hdelta.ne', one_mul]

end Erdos213.RationalCertificate

namespace Erdos213.TwistedHyperbola

open Erdos213.Hyperbola

/-- The same nonconcyclicity argument works when both pair norms have a common
rational squareclass. The common factor cancels in their quotient. -/
theorem pair_product_ne {lam delta A B : ℚ} (hlam : 0 < lam)
    (hns : ¬ ∃ q : ℚ, q ^ 2 = lam)
    (hA : ∃ r : ℚ, A ^ 2 + lam = delta * r ^ 2)
    (hB : ∃ s : ℚ, B ^ 2 + lam = delta * s ^ 2) : A * B ≠ lam := by
  intro hAB
  obtain ⟨r, hr⟩ := hA
  obtain ⟨s, hs⟩ := hB
  have hr0 : r ≠ 0 := by
    intro he
    rw [he] at hr
    nlinarith [sq_nonneg A]
  have hd0 : delta ≠ 0 := by
    intro he
    rw [he] at hr
    nlinarith [sq_nonneg A]
  apply hns
  refine ⟨A * s / r, ?_⟩
  rw [div_pow, mul_pow]
  apply (div_eq_iff (pow_ne_zero 2 hr0)).2
  apply mul_left_cancel₀ hd0
  calc
    delta * (A ^ 2 * s ^ 2) = A ^ 2 * (delta * s ^ 2) := by ring
    _ = A ^ 2 * (B ^ 2 + lam) := by rw [← hs]
    _ = (A * B) ^ 2 + A ^ 2 * lam := by ring
    _ = lam * (A ^ 2 + lam) := by rw [hAB]; ring
    _ = delta * (lam * r ^ 2) := by rw [hr]; ring

/-- The squared distance has exactly the prescribed common factor. -/
theorem squaredDist_point {lam delta a b r : ℚ} (hlam : 0 < lam)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hr : (a * b) ^ 2 + lam = delta * r ^ 2) :
    squaredDist (point lam a) (point lam b) =
      (delta : ℝ) * (((a - b) / (a * b) * r : ℚ) : ℝ) ^ 2 := by
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  have hlam' : 0 ≤ (lam : ℝ) := by exact_mod_cast hlam.le
  have hr' : ((a : ℝ) * (b : ℝ)) ^ 2 + (lam : ℝ) =
      (delta : ℝ) * (r : ℝ) ^ 2 := by exact_mod_cast hr
  change squaredDist (coords _ _) (coords _ _) = _
  rw [squaredDist_coords _ _ _ ha' hb', Real.sq_sqrt hlam', hr']
  push_cast
  ring

/-- The circle determinant does not vanish for four parameters satisfying the
two complementary pair conditions, even with a nonsquare common factor. -/
theorem det4_point_ne {lam delta a b c d : ℚ} (hlam : 0 < lam)
    (hns : ¬ ∃ q : ℚ, q ^ 2 = lam)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hr : ∃ r : ℚ, (a * b) ^ 2 + lam = delta * r ^ 2)
    (hs : ∃ s : ℚ, (c * d) ^ 2 + lam = delta * s ^ 2) :
    det4 (point lam a) (point lam b) (point lam c) (point lam d) ≠ 0 := by
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  have hab' : (a : ℝ) - b ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hab
  have hac' : (a : ℝ) - c ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hac
  have had' : (a : ℝ) - d ≠ 0 := by exact_mod_cast sub_ne_zero.mpr had
  have hbc' : (b : ℝ) - c ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hbc
  have hbd' : (b : ℝ) - d ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hbd
  have hcd' : (c : ℝ) - d ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hcd
  have hlam' : 0 < (lam : ℝ) := by exact_mod_cast hlam
  have hh : Real.sqrt (lam : ℝ) ≠ 0 := (Real.sqrt_pos.2 hlam').ne'
  have hprod : a * b * c * d ≠ lam := by
    simpa only [mul_assoc] using pair_product_ne hlam hns hr hs
  have hprod' : (a : ℝ) * b * c * d - (lam : ℝ) ≠ 0 := by
    exact_mod_cast sub_ne_zero.mpr hprod
  change det4 (coords _ _) (coords _ _) (coords _ _) (coords _ _) ≠ 0
  rw [det4_coords _ _ _ _ _ ha' hb' hc' hd', Real.sq_sqrt hlam'.le]
  exact div_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero hh hab') hac') had') hbc') hbd') hcd') hprod')
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ha') (pow_ne_zero 2 hb'))
      (pow_ne_zero 2 hc')) (pow_ne_zero 2 hd'))

/-- Common positive squareclass version of the hyperbola criterion. This is a
conditional certificate only; the required tuples are not asserted to exist. -/
theorem exists_integer_configuration {n : ℕ} {lam delta : ℚ}
    (hlam : 0 < lam) (hdelta : 0 < delta)
    (hns : ¬ ∃ q : ℚ, q ^ 2 = lam) (t : Fin n → ℚ)
    (ht : Function.Injective t) (ht0 : ∀ i, t i ≠ 0)
    (hsq : ∀ i j, i ≠ j → ∃ r : ℚ, (t i * t j) ^ 2 + lam = delta * r ^ 2) :
    ∃ S : Set ℝ², S.Finite ∧ S.ncard = n ∧ NonTrilinear S ∧
      (∀ Q : Set ℝ², Q ⊆ S ∧ Q.ncard = 4 → ¬ Cospherical Q) ∧
      S.Pairwise (fun a b => dist a b ∈ Set.range Int.cast) := by
  apply RationalCertificate.finite_certificate_of_common_squareclass
    (delta := (delta : ℝ)) (by exact_mod_cast hdelta)
    (fun i => point lam (t i)) ((point_injective lam).comp ht)
  · intro i j k hij hik hjk
    exact det3_point_ne hlam (ht0 i) (ht0 j) (ht0 k) (ht.ne hij) (ht.ne hik) (ht.ne hjk)
  · intro i j k l hij hik hil hjk hjl hkl
    exact det4_point_ne hlam hns (ht0 i) (ht0 j) (ht0 k) (ht0 l)
      (ht.ne hij) (ht.ne hik) (ht.ne hil) (ht.ne hjk) (ht.ne hjl) (ht.ne hkl)
      (hsq i j hij) (hsq k l hkl)
  · intro i j hij
    obtain ⟨r, hr⟩ := hsq i j hij
    exact ⟨(t i - t j) / (t i * t j) * r, squaredDist_point hlam (ht0 i) (ht0 j) hr⟩

end Erdos213.TwistedHyperbola
