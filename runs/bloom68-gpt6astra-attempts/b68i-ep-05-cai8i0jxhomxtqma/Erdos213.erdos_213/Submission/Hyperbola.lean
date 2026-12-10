import Submission.FiniteCertificate
import Submission.RationalCertificate

/-!
# A sufficient hyperbola criterion for Erdős 213

For a positive nonsquare rational `lam`, use points `(t, sqrt lam / t)`.
Pairwise square conditions over `ℚ` certify rational distances and general
position. This is a conditional construction, not existence for all sizes.
-/

open EuclideanGeometry Erdos213.FiniteCertificate

namespace Erdos213.Hyperbola

/-- Coordinates on the rectangular hyperbola `x * y = h`. -/
def coords {K : Type*} [Field K] (h a : K) : Fin 2 → K := ![a, h / a]

section Algebra
variable {K : Type*} [Field K]

/-- Squared distances on the hyperbola, before choosing a square root. -/
theorem squaredDist_coords (h a b : K) (ha : a ≠ 0) (hb : b ≠ 0) :
    squaredDist (coords h a) (coords h b) =
      ((a - b) / (a * b)) ^ 2 * ((a * b) ^ 2 + h ^ 2) := by
  simp only [squaredDist, coords, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp
  ring

/-- The signed Vandermonde formula for three hyperbola points. -/
theorem det3_coords (h a b c : K) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    det3 (coords h a) (coords h b) (coords h c) =
      -h * (a - b) * (a - c) * (b - c) / (a * b * c) := by
  simp only [det3, coords, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp
  ring

/-- The circle determinant: its only extra factor is `a*b*c*d - h^2`. -/
theorem det4_coords (h a b c d : K)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    det4 (coords h a) (coords h b) (coords h c) (coords h d) =
      h * (a - b) * (a - c) * (a - d) * (b - c) * (b - d) * (c - d) *
        (a * b * c * d - h ^ 2) / (a ^ 2 * b ^ 2 * c ^ 2 * d ^ 2) := by
  simp only [det4, det3, squaredNorm, coords, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp
  ring

end Algebra

/-- Two disjoint pair-square conditions prohibit the cyclic product `lam`.
Indeed, that product would make `A*s/r` a rational square root of `lam`. -/
theorem pair_product_ne {lam A B : ℚ} (hlam : 0 < lam)
    (hns : ¬ ∃ q : ℚ, q ^ 2 = lam)
    (hA : ∃ r : ℚ, A ^ 2 + lam = r ^ 2)
    (hB : ∃ s : ℚ, B ^ 2 + lam = s ^ 2) : A * B ≠ lam := by
  intro hAB
  obtain ⟨r, hr⟩ := hA
  obtain ⟨s, hs⟩ := hB
  have hr0 : r ≠ 0 := by
    intro he
    rw [he] at hr
    nlinarith [sq_nonneg A]
  apply hns
  refine ⟨A * s / r, ?_⟩
  rw [div_pow, mul_pow]
  apply (div_eq_iff (pow_ne_zero 2 hr0)).2
  rw [← hs, ← hr]
  calc
    A ^ 2 * (B ^ 2 + lam) = (A * B) ^ 2 + A ^ 2 * lam := by ring
    _ = lam * (A ^ 2 + lam) := by rw [hAB]; ring

/-- The actual point in the Euclidean plane, not the supremum-metric plane. -/
noncomputable def point (lam t : ℚ) : ℝ² :=
  WithLp.toLp 2 (coords (Real.sqrt (lam : ℝ)) (t : ℝ))

@[simp] theorem point_zero (lam t : ℚ) : point lam t 0 = (t : ℝ) := rfl
@[simp] theorem point_one (lam t : ℚ) :
    point lam t 1 = Real.sqrt (lam : ℝ) / (t : ℝ) := rfl

/-- Already the first coordinate distinguishes the parameters. -/
theorem point_injective (lam : ℚ) : Function.Injective (point lam) := by
  intro a b hab
  have he : (a : ℝ) = (b : ℝ) := congrArg (fun p : ℝ² => p 0) hab
  exact_mod_cast he

/-- The signed rational square root of the squared distance. -/
theorem squaredDist_point {lam a b r : ℚ} (hlam : 0 < lam)
    (ha : a ≠ 0) (hb : b ≠ 0) (hr : (a * b) ^ 2 + lam = r ^ 2) :
    squaredDist (point lam a) (point lam b) = (((a - b) / (a * b) * r : ℚ) : ℝ) ^ 2 := by
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  have hlam' : 0 ≤ (lam : ℝ) := by exact_mod_cast hlam.le
  have hr' : ((a : ℝ) * (b : ℝ)) ^ 2 + (lam : ℝ) = (r : ℝ) ^ 2 := by
    exact_mod_cast hr
  change squaredDist (coords _ _) (coords _ _) = _
  rw [squaredDist_coords _ _ _ ha' hb', Real.sq_sqrt hlam', hr']
  push_cast
  ring

/-- All distinct triples of nonzero parameters have nonzero determinant. -/
theorem det3_point_ne {lam a b c : ℚ} (hlam : 0 < lam)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    det3 (point lam a) (point lam b) (point lam c) ≠ 0 := by
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc
  have hab' : (a : ℝ) - b ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hab
  have hac' : (a : ℝ) - c ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hac
  have hbc' : (b : ℝ) - c ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hbc
  have hh : Real.sqrt (lam : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hlam)).ne'
  change det3 (coords _ _) (coords _ _) (coords _ _) ≠ 0
  rw [det3_coords _ _ _ _ ha' hb' hc']
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hh) hab') hac') hbc')
    (mul_ne_zero (mul_ne_zero ha' hb') hc')

/-- Nonsquareness excludes the remaining circle-determinant factor. -/
theorem det4_point_ne {lam a b c d : ℚ} (hlam : 0 < lam)
    (hns : ¬ ∃ q : ℚ, q ^ 2 = lam)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hr : ∃ r : ℚ, (a * b) ^ 2 + lam = r ^ 2)
    (hs : ∃ s : ℚ, (c * d) ^ 2 + lam = s ^ 2) :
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

/-- A rational-distance certificate, before clearing its finitely many denominators. -/
theorem rational_certificate {n : ℕ} {lam : ℚ} (hlam : 0 < lam)
    (hns : ¬ ∃ q : ℚ, q ^ 2 = lam) (t : Fin n → ℚ)
    (ht : Function.Injective t) (ht0 : ∀ i, t i ≠ 0)
    (hsq : ∀ i j, i ≠ j → ∃ r : ℚ, (t i * t j) ^ 2 + lam = r ^ 2) :
    (Set.range (fun i => point lam (t i))).Finite ∧
      (Set.range (fun i => point lam (t i))).ncard = n ∧
      NonTrilinear (Set.range (fun i => point lam (t i))) ∧
      (∀ Q : Set ℝ², Q ⊆ Set.range (fun i => point lam (t i)) ∧ Q.ncard = 4 →
        ¬ Cospherical Q) ∧
      (Set.range (fun i => point lam (t i))).Pairwise
        (fun a b => dist a b ∈ Set.range (Rat.cast : ℚ → ℝ)) := by
  refine ⟨Set.finite_range _, ?_, ?_, ?_, ?_⟩
  · simpa only [Nat.card_fin, Function.comp_def] using
      Set.ncard_range_of_injective ((point_injective lam).comp ht)
  · apply nonTrilinear_range
    intro i j k hij hik hjk
    exact det3_point_ne hlam (ht0 i) (ht0 j) (ht0 k) (ht.ne hij) (ht.ne hik) (ht.ne hjk)
  · apply noCospherical4subset_range
    intro i j k l hij hik hil hjk hjl hkl
    exact det4_point_ne hlam hns (ht0 i) (ht0 j) (ht0 k) (ht0 l)
      (ht.ne hij) (ht.ne hik) (ht.ne hil) (ht.ne hjk) (ht.ne hjl) (ht.ne hkl)
      (hsq i j hij) (hsq k l hkl)
  · rintro a ⟨i, rfl⟩ b ⟨j, rfl⟩ hij
    obtain ⟨r, hr⟩ := hsq i j (ne_of_apply_ne (fun i => point lam (t i)) hij)
    refine ⟨|((t i - t j) / (t i * t j) * r)|, ?_⟩
    rw [dist_coordinates, squaredDist_point hlam (ht0 i) (ht0 j) hr,
      Real.sqrt_sq_eq_abs, Rat.cast_abs]

/-- One positive integer dilation makes all hyperbola distances integral. -/
theorem scaled_certificate {n : ℕ} {lam : ℚ} (hlam : 0 < lam)
    (hns : ¬ ∃ q : ℚ, q ^ 2 = lam) (t : Fin n → ℚ)
    (ht : Function.Injective t) (ht0 : ∀ i, t i ≠ 0)
    (hsq : ∀ i j, i ≠ j → ∃ r : ℚ, (t i * t j) ^ 2 + lam = r ^ 2) :
    ∃ L : ℕ, 0 < L ∧
      (Set.range (fun i => (L : ℝ) • point lam (t i))).Finite ∧
      (Set.range (fun i => (L : ℝ) • point lam (t i))).ncard = n ∧
      NonTrilinear (Set.range (fun i => (L : ℝ) • point lam (t i))) ∧
      (∀ Q : Set ℝ², Q ⊆ Set.range (fun i => (L : ℝ) • point lam (t i)) ∧ Q.ncard = 4 →
        ¬ Cospherical Q) ∧
      (Set.range (fun i => (L : ℝ) • point lam (t i))).Pairwise
        (fun a b => dist a b ∈ Set.range Int.cast) := by
  apply RationalCertificate.exists_scaled_integer_certificate (fun i => point lam (t i))
    ((point_injective lam).comp ht)
  · intro i j k hij hik hjk
    exact det3_point_ne hlam (ht0 i) (ht0 j) (ht0 k) (ht.ne hij) (ht.ne hik) (ht.ne hjk)
  · intro i j k l hij hik hil hjk hjl hkl
    exact det4_point_ne hlam hns (ht0 i) (ht0 j) (ht0 k) (ht0 l)
      (ht.ne hij) (ht.ne hik) (ht.ne hil) (ht.ne hjk) (ht.ne hjl) (ht.ne hkl)
      (hsq i j hij) (hsq k l hkl)
  · intro i j hij
    obtain ⟨r, hr⟩ := hsq i j hij
    exact ⟨(t i - t j) / (t i * t j) * r, squaredDist_point hlam (ht0 i) (ht0 j) hr⟩

/-- The exact sufficient criterion: positive nonsquare `lam` and pairwise rational
squares give an `n`-point integer-distance set in general position. This does not
assert that such parameters exist for every `n`, and does not import `Spec`. -/
theorem exists_integer_configuration {n : ℕ} {lam : ℚ} (hlam : 0 < lam)
    (hns : ¬ ∃ q : ℚ, q ^ 2 = lam) (t : Fin n → ℚ)
    (ht : Function.Injective t) (ht0 : ∀ i, t i ≠ 0)
    (hsq : ∀ i j, i ≠ j → ∃ r : ℚ, (t i * t j) ^ 2 + lam = r ^ 2) :
    ∃ S : Set ℝ², S.Finite ∧ S.ncard = n ∧ NonTrilinear S ∧
      (∀ Q : Set ℝ², Q ⊆ S ∧ Q.ncard = 4 → ¬ Cospherical Q) ∧
      S.Pairwise (fun a b => dist a b ∈ Set.range Int.cast) := by
  obtain ⟨L, _, h⟩ := scaled_certificate hlam hns t ht ht0 hsq
  exact ⟨Set.range (fun i => (L : ℝ) • point lam (t i)), h⟩

end Erdos213.Hyperbola
