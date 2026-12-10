import Submission.E773.GridNormalize1
import Submission.E773.GridScale1
import Submission.E773.GridPrime1
import Submission.E773.GramLift3
import Submission.E773.GramEnd4

/-! # Positive common conductors and physical comparisons on good prime rows

The conductor is chosen before any row. It controls only the comparison, not the
model: each row uses the same `selectedModel` of its atom with that atom's own
fixed lift. Physical and model sums both have the `1/N²` normalization.
-/

namespace E773.GramCoherent4
noncomputable section
open GramElim GramLift3 Grid1 GramEnd4 GramExpansion8
open scoped ComplexConjugate

variable {l : ℕ}
local notation "M" => short l
local notation "N" => bigN l

abbrev singleError (l : ℕ) (p : PlanarAtom) (i : Ang) : ℝ :=
  ‖modelSum (bigN l) (selectedModel (short l) (bigN l) p i) -
    atomMean (bigN l) (atom (bigN l) p.α p.c p.β p.γ)‖

abbrev pairError (l : ℕ) (p p' : PlanarAtom) (r : Ang × Ang) : ℝ :=
  ‖signedRaw (bigN l) (atom (bigN l) p.α p.c p.β p.γ) (atom (bigN l) p'.α p'.c p'.β p'.γ) r -
    modelSum (bigN l) (fun z => selectedModel (short l) (bigN l) p r.1 z *
      conj (selectedModel (short l) (bigN l) p' r.2 z))‖

/-- With model rows `(i,j)`, the physical angle is `j * bar(i)`. -/
theorem signedAngle_swap_eq (r : Ang × Ang) :
    GramPositive.signedAngle r.swap = gMult r.2 (gBar r.1) := by
  apply Prod.ext <;> simp [GramPositive.signedAngle, gMult, gBar, sub_eq_add_neg]

private theorem scale_one (hM : 128 ≤ M) : 1 ≤ N :=
  bigN_eq_short_pow l ▸ one_le_pow₀ (show 1 ≤ M by omega)

private theorem smooth_large (hM : 128 ≤ M) {p : PlanarAtom} (he : EligibleAt M N p) :
    smoothOk N ((M : ℝ)^3000) (chosenLift he).sm :=
  (chosen_spec he).smooth.mono (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ M by omega)) (by decide))

/-- A radial-major eligible singleton is compared on every row whose prime does not
 divide this one atom's conductor. The positive square gate is included on both sides. -/
theorem mean_major (B : PrimeBand l) (hM : 128 ≤ M) (p : PlanarAtom)
    (he : EligibleAt M N p) (hc : Maj (M^3000) ((M : ℝ)^3000 / (N : ℝ)^2) p.c) :
    ∃ q : ℕ, 0 < q ∧ q ≤ M^3660 ∧ ∀ i ∈ B.reps, ¬ (D i).toNat ∣ q →
      singleError l p i ≤ 1 / (M : ℝ) := by
  obtain ⟨q,hq,hbound,hd,r,g,hrad,hkill,hsmall⟩ := exists_single_common he hc
  refine ⟨q,hq,hbound,?_⟩
  intro i hi hgood
  obtain ⟨hden,hnorm,hprim,hlow,hcop⟩ := single_physical_prime_inputs hM hi hgood hd
  have hb : q ≤ M^4320 := hbound.trans (pow_le_pow_right₀ (show 1 ≤ M by omega) (by decide))
  have hs := single_physical_scale hM (bigN_eq_short_pow l) hb (chosen_spec he).rational
    (smooth_large hM he) hd hrad hkill hsmall hden hnorm hprim hlow hcop
  have hh := single_physical_div_sq (scale_one hM) (show 0 < M by omega) hs
  rw [singleError, selectedModel_of_eligible he, ← chosen_physical he]
  exact hh

/-- For eligible atoms only the radial *difference* must be major. One common
 conductor works for every ordered off-diagonal pair avoiding its prime divisors.
 The conjugation is on the second atom; no pointwise symmetry assumption on `raw`. -/
theorem pair_major (B : PrimeBand l) (hM : 128 ≤ M) (p p' : PlanarAtom)
    (he : EligibleAt M N p) (he' : EligibleAt M N p') (hc : CoherentAt M N p p') :
    ∃ q : ℕ, 0 < q ∧ q ≤ M^4320 ∧ ∀ r ∈ B.reps.offDiag,
      ¬ (D r.1).toNat ∣ q → ¬ (D r.2).toNat ∣ q → pairError l p p' r ≤ 1 / (M : ℝ) := by
  obtain ⟨q,hq,hbound,hd,hd',a,g,hrad,hkill,hsmall⟩ := exists_common he he' hc
  refine ⟨q,hq,hbound,?_⟩
  intro r hr hgood hgood'
  obtain ⟨hi,hj,hij⟩ := Finset.mem_offDiag.mp hr
  obtain ⟨hden,hden',hpos,hpos',hnorm,hnorm',hprim,hlow,hcop⟩ :=
    pair_grid_prime_inputs hM hi hj hij hgood hgood' hd hd'
  have hs := pair_grid_scale hM (bigN_eq_short_pow l) hbound (chosen_spec he).rational
    (chosen_spec he').rational (smooth_large hM he) (smooth_large hM he') hd hd'
    hrad hkill hsmall hden hden' hpos hpos' hnorm hnorm' hprim hlow hcop
  have hh := pair_grid_div_sq (scale_one hM) (show 0 < M by omega) hs
  rw [pairError, signedRaw, signedAngle_swap_eq, selectedModel_of_eligible he,
    selectedModel_of_eligible he', ← chosen_physical he, ← chosen_physical he', norm_sub_rev]
  exact hh

/-- Single-conductor coprimality version of `mean_major`. -/
theorem mean_good (B : PrimeBand l) (hM : 128 ≤ M) (p : PlanarAtom)
    (he : EligibleAt M N p) (hc : Maj (M^3000) ((M : ℝ)^3000 / (N : ℝ)^2) p.c) :
    ∃ q : ℕ, 0 < q ∧ q ≤ M^3660 ∧ ∀ i ∈ B.reps, Nat.Coprime q (D i).toNat →
      singleError l p i ≤ 1 / (M : ℝ) := by
  obtain ⟨q,hq,hb,h⟩ := mean_major B hM p he hc
  exact ⟨q,hq,hb,fun i hi hcop => h i hi ((B.prime i hi).coprime_iff_not_dvd.mp hcop.symm)⟩

/-- Product-norm coprimality version of `pair_major`. -/
theorem pair_good (B : PrimeBand l) (hM : 128 ≤ M) (p p' : PlanarAtom)
    (he : EligibleAt M N p) (he' : EligibleAt M N p') (hc : CoherentAt M N p p') :
    ∃ q : ℕ, 0 < q ∧ q ≤ M^4320 ∧ ∀ r ∈ B.reps.offDiag,
      Nat.Coprime q ((D r.1).toNat * (D r.2).toNat) → pairError l p p' r ≤ 1 / (M : ℝ) := by
  obtain ⟨q,hq,hb,h⟩ := pair_major B hM p p' he he' hc
  refine ⟨q,hq,hb,?_⟩
  intro r hr hcop
  obtain ⟨hi,hj,_⟩ := Finset.mem_offDiag.mp hr
  obtain ⟨hi',hj'⟩ := Nat.coprime_mul_iff_right.mp hcop
  exact h r hr ((B.prime _ hi).coprime_iff_not_dvd.mp hi'.symm)
    ((B.prime _ hj).coprime_iff_not_dvd.mp hj'.symm)

end
end E773.GramCoherent4
