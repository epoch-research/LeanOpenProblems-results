import Mathlib

/-! # Anisotropic forms over number fields

We use the norm of an extension of a finite residue field as the form on each block.
Over a DVR, weighting the blocks by successive powers of a uniformizer forces every
coordinate of a zero to be divisible by that uniformizer. Normalizing a nonzero
vector by a coordinate of least valuation will then give a contradiction.
-/

namespace Erdos66

noncomputable section

variable {j : ℕ}

/-- Evaluate a homogeneous form whose monomials are indexed by words. -/
private def evalForm {R : Type} [CommRing R] {ι : Type} [Fintype ι]
    (c : (Fin j → ι) → R) (v : ι → R) : R :=
  ∑ m : Fin j → ι, c m * ∏ i : Fin j, v (m i)

/-- Multilinearly expand the determinant of a linear combination of matrices,
with each word specifying which matrix supplied each row. -/
private theorem evalForm_det {F : Type} [Field F]
    (A : Fin j → Matrix (Fin j) (Fin j) F) (v : Fin j → F) :
    evalForm (fun m : Fin j → Fin j => Matrix.detRowAlternating (fun i => A (m i) i)) v =
      (∑ k, v k • A k).det := by
  let D : MultilinearMap F (fun _ : Fin j => Fin j → F) F :=
    Matrix.detRowAlternating.toMultilinearMap
  have hrows : (∑ k, v k • A k) = Matrix.of (fun i => ∑ k, v k • A k i) := by
    ext i l
    simp [Matrix.sum_apply, Finset.sum_apply]
  rw [hrows]
  change evalForm (fun m : Fin j → Fin j => D (fun i => A (m i) i)) v =
    D (fun i => ∑ k, v k • A k i)
  rw [D.map_sum (α := fun _ => Fin j) (fun i k => v k • A k i)]
  apply Finset.sum_congr rfl
  intro m _
  rw [D.map_smul_univ (fun i => v (m i)) (fun i => A (m i) i), smul_eq_mul, mul_comm]

/-- A degree-`j` norm form in `j` variables over a finite field. -/
private theorem exists_residue_form (F : Type) [Field F] [Finite F] (j : ℕ) (hj : 0 < j) :
    ∃ c : (Fin j → Fin j) → F, ∀ v : Fin j → F, evalForm c v = 0 → ∀ i, v i = 0 := by
  obtain ⟨p, hp⟩ := CharP.exists F
  let : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  let : NeZero j := ⟨hj.ne'⟩
  let L := FiniteField.Extension F p j
  let b : Module.Basis (Fin j) F L :=
    Module.finBasisOfFinrankEq F L (FiniteField.finrank_extension F p j)
  let A := fun k => Algebra.leftMulMatrix b (b k)
  refine ⟨fun m => Matrix.detRowAlternating (fun i => A (m i) i), fun v h => ?_⟩
  apply Fintype.linearIndependent_iff.mp b.linearIndependent v
  apply (Algebra.norm_eq_zero_iff (R := F)).mp
  rw [Algebra.norm_eq_matrix_det b, map_sum]
  simp_rw [map_smul]
  exact (evalForm_det A v).symm.trans h

section Forms

variable {R S : Type} [CommRing R] [CommRing S] {ι : Type} [Fintype ι]

private theorem evalForm_map (f : R →+* S) (c : (Fin j → ι) → R) (v : ι → R) :
    f (evalForm c v) = evalForm (fun m => f (c m)) (fun i => f (v i)) := by
  simp only [evalForm, map_sum, map_mul, map_prod]

private theorem evalForm_mul (c : (Fin j → ι) → R) (a : R) (v : ι → R) :
    evalForm c (fun i => a * v i) = a ^ j * evalForm c v := by
  unfold evalForm
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_left_comm]

private theorem evalForm_dvd (c : (Fin j → ι) → R) {a : R} (v : ι → R) (h : ∀ i, a ∣ v i) :
    a ^ j ∣ evalForm c v := by
  choose w hw using h
  rw [show v = (fun i => a * w i) from funext hw, evalForm_mul]
  exact dvd_mul_right _ _

/-- Combine copies of the same form on disjoint blocks with weights `d`. -/
private theorem exists_block_form (d : Fin j → R) (c : (Fin j → Fin j) → R) :
    ∃ C : (Fin j → Fin j × Fin j) → R, ∀ v : Fin j × Fin j → R,
      evalForm C v = ∑ r, d r * evalForm c (fun i => v (r, i)) := by
  refine ⟨fun m => ∑ r : Fin j, ∑ w : Fin j → Fin j,
    if (fun i => (r, w i)) = m then d r * c w else 0, fun v => ?_⟩
  simp only [evalForm, Finset.sum_mul, Finset.mul_sum, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm]
  simp [mul_assoc]

/-- If divisibility of a block value by `ϖ` implies divisibility by `ϖ ^ j`, then
one can read off the blocks successively: modulo `ϖ ^ (r + 1)` the earlier
blocks vanish by induction, and the later ones vanish by their weights. -/
private theorem blocks_dvd [IsDomain R] {ϖ : R} (hϖ : ϖ ≠ 0) (a : Fin j → R)
    (ha : ∀ r, ϖ ∣ a r → ϖ ^ j ∣ a r)
    (hs : (∑ r, ϖ ^ r.val * a r) = 0) : ∀ r, ϖ ∣ a r := by
  intro r
  induction r using WellFoundedLT.induction with
  | ind r ih =>
    have hd : ϖ ^ (r.val + 1) ∣ ∑ s ∈ Finset.univ.erase r, ϖ ^ s.val * a s := by
      refine Finset.dvd_sum fun s hs => ?_
      rcases lt_or_gt_of_ne (Finset.mem_erase.mp hs).1 with h | h
      · exact dvd_mul_of_dvd_right ((pow_dvd_pow ϖ r.isLt).trans (ha s (ih s h))) _
      · exact dvd_mul_of_dvd_left (pow_dvd_pow ϖ (show r.val + 1 ≤ s.val from h)) _
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ r), hs, zero_sub, dvd_neg,
      pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ hϖ)] at hd
    exact hd

end Forms

section DVR

open IsLocalRing IsDiscreteValuationRing

variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

/-- Lift the coefficients of the norm form from the residue field. -/
private theorem exists_integral_form [Finite (ResidueField R)] {ϖ : R} (hϖ : Irreducible ϖ)
    (j : ℕ) (hj : 0 < j) :
    ∃ c : (Fin j → Fin j) → R, ∀ v : Fin j → R, ϖ ∣ evalForm c v → ∀ i, ϖ ∣ v i := by
  obtain ⟨b, hb⟩ := exists_residue_form (ResidueField R) j hj
  choose c hc using fun m => residue_surjective (b m)
  have reduce (x : R) : ϖ ∣ x ↔ residue R x = 0 := by
    rw [residue_eq_zero_iff, hϖ.maximalIdeal_eq, Ideal.mem_span_singleton]
  refine ⟨c, fun v hv => ?_⟩
  rw [reduce, evalForm_map] at hv
  simp_rw [hc] at hv
  exact fun i => (reduce _).mpr (hb _ hv i)

/-- A nonzero integral zero would yield one having a coordinate equal to one. -/
private theorem anisotropic_of_dvd {ι : Type} [Fintype ι] {ϖ : R} (hu : ¬ IsUnit ϖ)
    (c : (Fin j → ι) → R) (h : ∀ v : ι → R, evalForm c v = 0 → ∀ i, ϖ ∣ v i) :
    ∀ v : ι → R, evalForm c v = 0 → ∀ i, v i = 0 := by
  intro v hv i
  obtain ⟨t, -, ht⟩ := Finset.exists_min_image Finset.univ (fun k => addVal R (v k))
    ⟨i, Finset.mem_univ _⟩
  have hd (k) : v t ∣ v k := addVal_le_iff_dvd.mp (ht k (Finset.mem_univ _))
  by_cases ht0 : v t = 0
  · simpa [ht0] using hd i
  choose w hw using hd
  have hwt : w t = 1 := mul_left_cancel₀ ht0 ((hw t).symm.trans (mul_one _).symm)
  rw [show v = (fun k => v t * w k) from funext hw, evalForm_mul] at hv
  have hd1 := h w ((mul_eq_zero.mp hv).resolve_left (pow_ne_zero _ ht0)) t
  rw [hwt] at hd1
  exact (hu (isUnit_of_dvd_one hd1)).elim

private theorem exists_dvr_form (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Finite (ResidueField R)] (j : ℕ) (hj : 0 < j) :
    ∃ C : (Fin j → Fin j × Fin j) → R, ∀ v : Fin j × Fin j → R,
      evalForm C v = 0 → ∀ i, v i = 0 := by
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible R
  obtain ⟨c, hc⟩ := exists_integral_form hϖ j hj
  obtain ⟨C, hC⟩ := exists_block_form (fun r : Fin j => ϖ ^ r.val) c
  refine ⟨C, anisotropic_of_dvd hϖ.not_isUnit C (fun v hv => ?_)⟩
  rw [hC] at hv
  let a (r : Fin j) := evalForm c (fun i => v (r, i))
  have ha (r : Fin j) (h : ϖ ∣ a r) : ϖ ^ j ∣ a r :=
    evalForm_dvd c (fun i => v (r, i)) (hc _ h)
  have hd := blocks_dvd hϖ.ne_zero a ha hv
  exact fun ⟨r, i⟩ => hc _ (hd r) i

end DVR

/-- An anisotropic homogeneous form over a domain stays anisotropic over its
fraction field, by clearing a common denominator. -/
private theorem anisotropic_fraction {R : Type} [CommRing R] (K : Type) [Field K] [Algebra R K]
    [IsFractionRing R K] {ι : Type} [Fintype ι] (c : (Fin j → ι) → R)
    (hc : ∀ v : ι → R, evalForm c v = 0 → ∀ i, v i = 0) :
    ∀ v : ι → K, evalForm (fun m => algebraMap R K (c m)) v = 0 → ∀ i, v i = 0 := by
  intro v hv i
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R) v
  change ∀ k, ∃ x : R, algebraMap R K x = (d : R) • v k at hd
  simp_rw [Algebra.smul_def] at hd
  choose w hw using hd
  have hw0 : evalForm c w = 0 := by
    apply (IsFractionRing.to_map_eq_zero_iff (K := K)).mp
    rw [evalForm_map]
    simp_rw [hw, evalForm_mul, hv, mul_zero]
  have he := hw i
  rw [hc _ hw0 i, map_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (IsLocalization.map_units K d).ne_zero

open scoped NumberField

/-- Over a number field there exists an anisotropic homogeneous form of degree `j`
in `j ^ 2` variables, written as a sum over words of length `j`. -/
theorem exists_form (K : Type) [Field K] [NumberField K] (j : ℕ) (hj : 0 < j) :
    ∃ c : (Fin j → Fin j × Fin j) → K, ∀ v : Fin j × Fin j → K,
      (∑ m : Fin j → Fin j × Fin j, c m * ∏ i : Fin j, v (m i)) = 0 → ∀ i, v i = 0 := by
  obtain ⟨p, hp, hpm⟩ := Ring.exists_maximal_of_not_isField
    (NumberField.RingOfIntegers.not_isField K)
  let R := Localization.AtPrime p
  have : IsDiscreteValuationRing R :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 K) hp R
  have : Finite (IsLocalRing.ResidueField R) := inferInstanceAs (Finite p.ResidueField)
  let e := Localization.mapToFractionRing K p.primeCompl R p.primeCompl_le_nonZeroDivisors
  let : Algebra R K := e.toRingHom.toAlgebra
  have : IsScalarTower (𝓞 K) R K :=
    IsScalarTower.of_algebraMap_eq fun x => (e.commutes x).symm
  have : IsFractionRing R K :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization p.primeCompl R K
  obtain ⟨c, hc⟩ := exists_dvr_form R j hj
  exact ⟨fun m => algebraMap R K (c m), anisotropic_fraction K c hc⟩

end

end Erdos66
