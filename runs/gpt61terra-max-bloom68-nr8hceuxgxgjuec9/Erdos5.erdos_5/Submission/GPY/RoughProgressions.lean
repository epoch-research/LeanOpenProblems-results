import Submission.GPY.RoughConductor

/-!
# A prime-number-theorem-free effective BV variant

For moduli with no small nontrivial divisor, the nonprincipal character
means have arbitrary logarithmic savings by the verified Vaughan bound.
This file transfers that result to maximal von Mangoldt progression
errors, **centered at the actual `ψ(y)/φ(q)`**, not at `y/φ(q)`.
Consequently no prime number theorem or Siegel--Walfisz estimate is used.
This restricted-modulus result is not the full BV theorem needed by the
unrestricted GPY divisor sums.
-/

open Filter Finset Real
open scoped Topology BigOperators Classical ArithmeticFunction
set_option maxHeartbeats 8000000
namespace GPY.RoughProgressions
open GPY.ScaleBounds GPY.BVEndpoint GPY.EndpointCharacters GPY.PrimePowersCharacters
open GPY.InducedCharacters GPY.RoughConductor GPY.BVViaPrimitive

/-- The finite nonprincipal character family, with a fixed classical equality instance. -/
noncomputable def nonprincipalFamily (q : ℕ) : Finset (DirichletCharacter ℂ q) := by
  classical
  exact Finset.univ.erase 1

/-- Von Mangoldt sum in a natural residue class. -/
noncomputable def psiPrefix (y q a : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ioc 0 y, if n % q = a then Λ n else 0

/-- Center by the *actual* Chebyshev sum, so the assertion below does not
implicitly assume the prime number theorem. -/
noncomputable def centeredPsiError (y q a : ℕ) : ℝ :=
  psiPrefix y q a - Chebyshev.psi (y : ℝ) / (q.totient : ℝ)

noncomputable def reducedCenteredPsiError (y q a : ℕ) : ℝ :=
  if Nat.Coprime a q then |centeredPsiError y q a| else 0

noncomputable def centeredPsiMax (T q : ℕ) : ℝ :=
  (endpointIndices T q).sup' (Finset.insert_nonempty _ _)
    (fun ya => reducedCenteredPsiError ya.1 q ya.2)

theorem centeredPsiMax_nonneg (T q : ℕ) : 0 ≤ centeredPsiMax T q := by
  have hm := Finset.le_sup' (fun ya => reducedCenteredPsiError ya.1 q ya.2)
    (show (0, 0) ∈ endpointIndices T q by simp [endpointIndices])
  have hr : 0 ≤ reducedCenteredPsiError 0 q 0 := by
    unfold reducedCenteredPsiError
    split_ifs <;> positivity
  exact hr.trans hm

/-- Orthogonality, with the von Mangoldt coefficient and no PNT input. -/
theorem character_psi_identity {q a y : ℕ} [NeZero q]
    (ha : a < q) (hc : Nat.Coprime a q) :
    (∑ χ : DirichletCharacter ℂ q,
        χ ((a : ZMod q)⁻¹) * psiCharacterSum q y χ) =
      (q.totient : ℂ) * (psiPrefix y q a : ℂ) := by
  classical
  have hu : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).2 hc
  unfold psiCharacterSum psiPrefix
  rw [Complex.ofReal_sum, Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n hn
  have hinner : (∑ χ : DirichletCharacter ℂ q,
      χ ((a : ZMod q)⁻¹) * ((Λ n : ℂ) * χ (n : ZMod q))) =
      (Λ n : ℂ) * (∑ χ : DirichletCharacter ℂ q,
        χ ((a : ZMod q)⁻¹) * χ (n : ZMod q)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro χ hχ
    ring
  rw [hinner, DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu]
  by_cases hm : n % q = a
  · have he : (a : ZMod q) = (n : ZMod q) := (cast_eq_iff_mod_eq ha).2 hm
    simp [he, hm, mul_comm]
  · have he : (a : ZMod q) ≠ (n : ZMod q) := fun he => hm ((cast_eq_iff_mod_eq ha).1 he)
    simp [he, hm]

/-- The principal character contributes the full `ψ` sum minus precisely the
prime-power mass not coprime to the modulus. -/
theorem psiCharacterSum_one_eq (q y : ℕ) [NeZero q] :
    psiCharacterSum q y (1 : DirichletCharacter ℂ q) =
      ((Chebyshev.psi (y : ℝ) - noncoprimeMangoldtMass y q : ℝ) : ℂ) := by
  classical
  have hset : Finset.Ioc 0 y = Finset.Icc 1 y := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_Icc]
    omega
  unfold psiCharacterSum Chebyshev.psi noncoprimeMangoldtMass
  rw [Nat.floor_natCast, hset, Finset.sum_filter, Complex.ofReal_sub,
    Complex.ofReal_sum, Complex.ofReal_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  by_cases hc : Nat.Coprime n q
  · have hu : IsUnit (n : ZMod q) := (ZMod.isUnit_iff_coprime n q).2 hc
    simp [hc, MulChar.one_apply hu]
  · have hnu : ¬ IsUnit (n : ZMod q) := fun hu => hc ((ZMod.isUnit_iff_coprime n q).1 hu)
    simp [hc, MulChar.map_nonunit (1 : DirichletCharacter ℂ q) hnu]

/-- The exact centered progression identity consists of nonprincipal sums
and the elementary omitted prime-power mass. -/
theorem centeredPsiError_identity {q a y : ℕ} [NeZero q]
    (ha : a < q) (hc : Nat.Coprime a q) :
    (q.totient : ℂ) * (centeredPsiError y q a : ℂ) =
      (∑ χ ∈ nonprincipalFamily q,
        χ ((a : ZMod q)⁻¹) * psiCharacterSum q y χ) -
          (noncoprimeMangoldtMass y q : ℂ) := by
  classical
  letI : DecidableEq (DirichletCharacter ℂ q) := Classical.decEq _
  have hφ : (q.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))).ne'
  have hu : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).2 hc
  have hui : IsUnit ((a : ZMod q)⁻¹) := by
    have hh := ZMod.isUnit_inv (m := q) (n := (a : ℤ)) (by simpa using hu)
    simpa using hh
  have hsum := Finset.sum_erase_add (Finset.univ : Finset (DirichletCharacter ℂ q))
    (fun χ => χ ((a : ZMod q)⁻¹) * psiCharacterSum q y χ) (Finset.mem_univ 1)
  change (∑ χ ∈ nonprincipalFamily q, χ ((a : ZMod q)⁻¹) * psiCharacterSum q y χ) +
    (1 : DirichletCharacter ℂ q) ((a : ZMod q)⁻¹) * psiCharacterSum q y 1 = _ at hsum
  rw [MulChar.one_apply hui, one_mul, psiCharacterSum_one_eq] at hsum
  push_cast at hsum
  have hchar := character_psi_identity (y := y) ha hc
  unfold centeredPsiError
  push_cast
  rw [hchar] at hsum
  field_simp
  linear_combination -hsum

/-- A reduced progression discrepancy is bounded by the nonprincipal
character mean plus an explicit principal-character correction. -/
theorem abs_centeredPsiError_le_characters {q a y : ℕ} [NeZero q]
    (ha : a < q) (hc : Nat.Coprime a q) :
    |centeredPsiError y q a| ≤
      ((∑ χ ∈ nonprincipalFamily q,
        ‖psiCharacterSum q y χ‖) + noncoprimeMangoldtMass y q) / (q.totient : ℝ) := by
  classical
  let U := nonprincipalFamily q
  have hφ : (0 : ℝ) < q.totient := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q)))
  have hnorm : (q.totient : ℝ) * |centeredPsiError y q a| ≤
      (∑ χ ∈ U, ‖psiCharacterSum q y χ‖) + noncoprimeMangoldtMass y q := by
    have h := congrArg (fun z : ℂ => ‖z‖) (centeredPsiError_identity (y := y) ha hc)
    simp only [norm_mul, Complex.norm_real, Complex.norm_natCast, Real.norm_eq_abs,
      abs_of_nonneg (show (0 : ℝ) ≤ (q.totient : ℝ) from Nat.cast_nonneg _)] at h
    rw [h]
    calc
      _ ≤ ‖∑ χ ∈ U, χ ((a : ZMod q)⁻¹) * psiCharacterSum q y χ‖ +
          ‖(noncoprimeMangoldtMass y q : ℂ)‖ := norm_sub_le _ _
      _ ≤ (∑ χ ∈ U, ‖psiCharacterSum q y χ‖) + noncoprimeMangoldtMass y q := by
        apply add_le_add
        · calc
            _ ≤ ∑ χ ∈ U, ‖χ ((a : ZMod q)⁻¹) * psiCharacterSum q y χ‖ := norm_sum_le _ _
            _ ≤ ∑ χ ∈ U, ‖psiCharacterSum q y χ‖ := by
              apply Finset.sum_le_sum
              intro χ hχ
              rw [norm_mul]
              have hh := χ.norm_le_one ((a : ZMod q)⁻¹)
              have h0 := norm_nonneg (psiCharacterSum q y χ)
              nlinarith
        · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (noncoprimeMangoldtMass_nonneg _ _)]
  apply (le_div_iff₀ hφ).2
  nlinarith

/-- Maximal rough-modulus discrepancy is controlled by the nonprincipal
character mean and the explicit discarded prime-power mass. -/
theorem centeredPsiMax_le_nonprincipal (T q : ℕ) (hq : 0 < q) :
    centeredPsiMax T q ≤ nonprincipalPsiMean T q + noncoprimeMangoldtMass T q := by
  classical
  letI : NeZero q := ⟨hq.ne'⟩
  letI : DecidableEq (DirichletCharacter ℂ q) := Classical.decEq _
  let U := nonprincipalFamily q
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast (Nat.totient_pos.mpr hq)
  have hφ1 : (1 : ℝ) ≤ q.totient := by exact_mod_cast (Nat.totient_pos.mpr hq)
  have hsum0 : 0 ≤ nonprincipalPsiMean T q := by
    unfold nonprincipalPsiMean
    exact div_nonneg (Finset.sum_nonneg (fun χ hχ => psiCharacterMax_nonneg _ _ _)) hφ.le
  have hE : 0 ≤ noncoprimeMangoldtMass T q := noncoprimeMangoldtMass_nonneg _ _
  unfold centeredPsiMax
  apply Finset.sup'_le
  intro ya hya
  rcases Finset.mem_insert.mp hya with hzero | hbox
  · subst ya
    have hz : reducedCenteredPsiError 0 q 0 = 0 := by
      simp [reducedCenteredPsiError, centeredPsiError, psiPrefix, Chebyshev.psi]
    rw [hz]
    linarith
  · have hbox' := Finset.mem_product.mp hbox
    have hy : ya.1 ≤ T := (Finset.mem_Icc.mp hbox'.1).2
    have ha : ya.2 < q := Finset.mem_range.mp hbox'.2
    by_cases hc : Nat.Coprime ya.2 q
    · rw [reducedCenteredPsiError, if_pos hc]
      have he := abs_centeredPsiError_le_characters (y := ya.1) ha hc
      have hterms : (∑ χ ∈ U, ‖psiCharacterSum q ya.1 χ‖) ≤
          ∑ χ ∈ U, psiCharacterMax T q χ := by
        apply Finset.sum_le_sum
        intro χ hχ
        have hχne : χ ≠ 1 := (Finset.mem_erase.mp (show χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1 from hχ)).1
        have hh := psiCharacterError_le_max χ hy
        simpa only [psiCharacterError, hχne, if_false, sub_zero] using hh
      have hmass := noncoprimeMangoldtMass_mono (q := q) hy
      have hdiv := div_le_div_of_nonneg_right (add_le_add hterms hmass) hφ.le
      have hcorrection : noncoprimeMangoldtMass T q / (q.totient : ℝ) ≤ noncoprimeMangoldtMass T q := by
        apply (div_le_iff₀ hφ).2
        nlinarith
      have hmain : ((∑ χ ∈ U, psiCharacterMax T q χ) + noncoprimeMangoldtMass T q) /
          (q.totient : ℝ) ≤ nonprincipalPsiMean T q + noncoprimeMangoldtMass T q := by
        rw [add_div]
        change (∑ χ ∈ U, psiCharacterMax T q χ) / (q.totient : ℝ) +
          noncoprimeMangoldtMass T q / (q.totient : ℝ) ≤ _
        have heq : (∑ χ ∈ U, psiCharacterMax T q χ) / (q.totient : ℝ) = nonprincipalPsiMean T q := by rfl
        rw [heq]
        linarith
      exact he.trans (hdiv.trans hmain)
    · simp only [reducedCenteredPsiError, if_neg hc]
      exact add_nonneg hsum0 hE

/-- Unconditional rough-modulus BV with main term `ψ(y)/φ(q)`: at every
fixed power level below `1/2` and for every desired logarithmic saving,
the required roughness threshold is a fixed power of `1 + log T`. -/
theorem rough_centeredPsi_power_BV (α : ℝ) (hα : 0 < α) (hα' : α < 1 / 2) (B : ℕ) :
    ∃ D : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℕ in atTop,
      (∑ q ∈ roughModuli ⌊logScale T ^ D⌋₊ ⌊(T : ℝ) ^ α⌋₊,
        centeredPsiMax T q) ≤ C * (T : ℝ) / logScale T ^ B := by
  obtain ⟨D, C, hC, hmean⟩ := rough_nonprincipal_power_mean α hα hα' B
  refine ⟨D, C + 1, by linarith, ?_⟩
  have herror := eventually_powerLevel_induced_error α (by linarith) B
  filter_upwards [eventually_ge_atTop 1, hmean, herror] with T hT hmeanT herrorT
  let Q := ⌊(T : ℝ) ^ α⌋₊
  let J := ⌊logScale T ^ D⌋₊
  let P := roughModuli J Q
  let E : ℝ := (Nat.log 2 T : ℝ) * Real.log Q
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hsub : P ⊆ Finset.Icc 1 Q := Finset.filter_subset _ _
  have hcard : (P.card : ℝ) ≤ Q := by
    have h := Finset.card_le_card hsub
    have h' : P.card ≤ Q := by simpa using h
    exact_mod_cast h'
  have hpoint (q : ℕ) (hq : q ∈ P) : centeredPsiMax T q ≤ nonprincipalPsiMean T q + E := by
    have hh := Finset.mem_Icc.mp (hsub hq)
    have hqpos : 0 < q := hh.1
    have hlog : Real.log (q : ℝ) ≤ Real.log (Q : ℝ) :=
      Real.log_le_log (by exact_mod_cast hqpos) (by exact_mod_cast hh.2)
    exact (centeredPsiMax_le_nonprincipal T q hqpos).trans
      (add_le_add_right ((noncoprimeMangoldtMass_le T q hqpos).trans
        (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _))) _)
  have hsum : (∑ q ∈ P, centeredPsiMax T q) ≤
      (∑ q ∈ P, nonprincipalPsiMean T q) + (Q : ℝ) * E := by
    calc
      _ ≤ ∑ q ∈ P, (nonprincipalPsiMean T q + E) := Finset.sum_le_sum hpoint
      _ = (∑ q ∈ P, nonprincipalPsiMean T q) + (P.card : ℝ) * E := by
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right hcard hE) _
  calc
    _ ≤ (∑ q ∈ P, nonprincipalPsiMean T q) + (Q : ℝ) * E := hsum
    _ ≤ C * (T : ℝ) / logScale T ^ B + (T : ℝ) / logScale T ^ B := add_le_add hmeanT herrorT
    _ = _ := by ring

#print axioms character_psi_identity
#print axioms psiCharacterSum_one_eq
#print axioms centeredPsiError_identity
#print axioms abs_centeredPsiError_le_characters
#print axioms centeredPsiMax_le_nonprincipal
#print axioms rough_centeredPsi_power_BV
end GPY.RoughProgressions
