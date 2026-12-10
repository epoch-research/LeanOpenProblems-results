import Submission.Proof.SecantCount
import Submission.Proof.SecantRealData
import Submission.Proof.Work.SecantData13

/-! # Linear detection on the original support and the decoded site tuple

The support lives in the original coordinates. Only its span is decoded; the
sites, the coefficient field of each cut, and the normalizing covector are
those of the caller. No full-span assumption in the original space is needed.
-/

namespace Erdos1083.SecantSupport
open Module Submodule SecantField SecantPolar SecantGenericPolar SecantEmbed SecantCount

noncomputable section

variable {K A N M ι : Type*} [Field K] [Field A] [Algebra K A]



structure Detects (K : Type*) [Field K] [Algebra K A] (Y : Set (N → A)) (j : ℕ) : Prop where
  cap : ∀ x ∈ Y, coordinateDim K x ≤ j
  full : ∀ (F : IntermediateField K A) (x : N → A), x ∈ Y → j ≤ coordinateDim F x →
    ∀ U : Submodule F (N → F), x ∈ scalarExtension A U → Y ⊆ scalarExtension A U

section Maps
variable [Fintype M]


theorem velocity_extendMap (L : (M → K) →ₗ[K] (N → K)) (x : M → A) (δ : Derivation K A A) :
    velocity K (extendMap A L x) δ = extendMap A L (velocity K x δ) := by
  classical
  funext n
  simp only [velocity_apply, extendMap, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
    Matrix.map_apply, map_sum, δ.leibniz, δ.map_algebraMap, smul_eq_mul, mul_zero, add_zero]


theorem vSpan_extendMap (L : (M → K) →ₗ[K] (N → K)) (x : M → A) :
    vSpan K (extendMap A L x) = (vSpan K x).map (extendMap A L) := by
  ext v
  constructor
  · rintro ⟨δ, rfl⟩
    exact ⟨_, ⟨δ, rfl⟩, (velocity_extendMap L x δ).symm⟩
  · rintro ⟨_, ⟨δ, rfl⟩, rfl⟩
    exact ⟨δ, velocity_extendMap L x δ⟩







variable [Fintype N]


theorem coordinateDim_extendMap {L : (M → K) →ₗ[K] (N → K)} (hL : Function.Injective L) (x : M → A) :
    coordinateDim K (extendMap A L x) = coordinateDim K x :=
  congrArg (fun E : IntermediateField K A => (Algebra.trdeg K E).toNat) (coordinateField_extendMap hL x)


theorem coordinateDim_extendMap_over (F : IntermediateField K A) {L : (M → K) →ₗ[K] (N → K)}
    (hL : Function.Injective L) (x : M → A) : coordinateDim F (extendMap A L x) = coordinateDim F x := by
  simpa only [extendMap_tower] using coordinateDim_extendMap (extendMap_injective F hL) x












end Maps

section Grades
variable [Fintype N]


def gradeCoeffs (ℓ : (N → K) →ₗ[K] K) (i : N) : K := ℓ (Pi.basisFun K N i)


def extendGrade (A : Type*) [Field A] [Algebra K A] (ℓ : (N → K) →ₗ[K] K) : (N → A) →ₗ[A] A :=
  dotProductBilin A A (extendVec A (gradeCoeffs ℓ))

theorem derivation_extendGrade (ℓ : (N → K) →ₗ[K] K) (x : N → A) (δ : Derivation K A A) :
    δ (extendGrade A ℓ x) = extendGrade A ℓ (velocity K x δ) := by
  change δ (∑ i, algebraMap K A (gradeCoeffs ℓ i) * x i) = ∑ i, algebraMap K A (gradeCoeffs ℓ i) * δ (x i)
  simp only [map_sum, δ.leibniz, δ.map_algebraMap, smul_eq_mul, mul_zero, add_zero]


theorem notMem_vSpan_of_grade (ℓ : (N → K) →ₗ[K] K) {x : N → A} (hx : extendGrade A ℓ x = 1) :
    x ∉ vSpan K x := by
  rintro ⟨δ, he⟩
  have h := derivation_extendGrade ℓ x δ
  rw [he, hx, δ.map_one_eq_zero] at h
  exact zero_ne_one h

end Grades

section Sites
variable [Fintype M] [Fintype N] {Y : Set (N → A)} {j : ℕ}



theorem Detects.spansOver (h : Detects K Y j) {L : (M → K) →ₗ[K] (N → K)}
    (hL : Function.Injective L) (hspan : span A Y = (extendMap A L).range)
    (F : IntermediateField K A) {x : M → A} (hx : extendMap A L x ∈ Y) (hr : j ≤ coordinateDim F x) :
    SpansOver F x := by
  intro U hU
  have he : scalarExtension A (U.map (extendMap F L)) = (scalarExtension A U).map (extendMap A L) := by
    rw [scalarExtension_map, extendMap_tower]
  have hr' : j ≤ coordinateDim F (extendMap A L x) := (coordinateDim_extendMap_over F hL x).symm ▸ hr
  have hall := h.full F _ hx hr' (U.map (extendMap F L)) (he ▸ ⟨x, hU, rfl⟩)
  have hle : (extendMap A L).range ≤ (scalarExtension A U).map (extendMap A L) := by
    rw [← hspan, ← he]; exact span_le.mpr hall
  have ht : scalarExtension A U = ⊤ := top_unique fun v _ => by
    obtain ⟨u, hu, huv⟩ := hle (LinearMap.mem_range_self _ v)
    exact extendMap_injective A hL huv ▸ hu
  apply Submodule.eq_top_of_finrank_eq
  rw [← finrank_scalarExtension A U, ht, finrank_top, finrank_pi, finrank_pi]



theorem Detects.anchored_of_notMem (h : Detects K Y j) {L : (M → K) →ₗ[K] (N → K)}
    (hL : Function.Injective L) (hspan : span A Y = (extendMap A L).range) (z : ι → M → A) (T : Finset ι)
    (hz : ∀ i ∈ T, extendMap A L (z i) ∈ Y)
    (hn : ∀ i ∈ T, extendMap A L (z i) ∉ vSpan K (extendMap A L (z i))) : SiteData K z T j where
  norm i hi hv := hn i hi (vSpan_extendMap L (z i) ▸ ⟨_, hv, rfl⟩)
  cap i hi := coordinateDim_extendMap hL (z i) ▸ h.cap _ (hz i hi)
  avoids J _ i hi hr := h.spansOver hL hspan (siteField K z J) (hz i hi) hr.ge










theorem Detects.fullSpan_of_notMem (h : Detects K Y j) (hspan : span A Y = ⊤) (z : ι → N → A) (T : Finset ι)
    (hz : ∀ i ∈ T, z i ∈ Y) (hn : ∀ i ∈ T, z i ∉ vSpan K (z i)) : SiteData K z T j := by
  refine h.anchored_of_notMem (L := LinearMap.id) Function.injective_id ?_ z T ?_ ?_
  · simpa only [extendMap_id, LinearMap.range_id] using hspan
  · simpa only [extendMap_id, LinearMap.id_apply] using hz
  · simpa only [extendMap_id, LinearMap.id_apply] using hn






end Sites

section Density




















theorem Detects.baseChange [Finite N] [CharZero A] {Y : Set (N → A)} {j : ℕ} (h : Detects K Y j)
    (F : Type*) [Field F] [Algebra K F] [Algebra F A] [IsScalarTower K F A] : Detects F Y j where
  cap x hx := by
    have hsub : vSpan F x ≤ vSpan K x := by
      rintro _ ⟨δ, rfl⟩
      exact ⟨δ.restrictScalars K, rfl⟩
    exact ((finrank_vSpan_eq_trdeg F x).symm.trans_le (Submodule.finrank_mono hsub)).trans
      ((finrank_vSpan_eq_trdeg K x).trans_le (h.cap x hx))
  full G x hx hr U hU := h.full (G.restrictScalars K) x hx hr U hU


theorem Detects.mono_subfield [Finite N] [CharZero A] {k k' : Subfield A} {Y : Set (N → A)} {j : ℕ}
    (h : Detects k Y j) (hkk' : k ≤ k') : Detects k' Y j := h.baseChange (Subfield.extendScalars hkk')

end Density

section Hyperplanes
variable [Fintype N]



theorem mem_scalarExtension_iff_dotProduct (U : Submodule K (N → K)) (x : N → A) :
    x ∈ scalarExtension A U ↔ ∀ a : N → K, (∀ u ∈ U, dotProduct a u = 0) → dotProduct (extendVec A a) x = 0 := by
  classical
  let B := (1 : Matrix N N K).toBilin'
  have hB : B.Nondegenerate := LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero.mpr (by simp)
  have hs : B.IsSymm := Matrix.isSymm_toBilin'_iff_isSymm.mpr Matrix.isSymm_one
  have hp (a u : N → K) : B u a = dotProduct a u := by simp [B, Matrix.toBilin'_apply', dotProduct_comm a u]
  have he (a : N → K) : extendForm A B (extendVec A a) x = dotProduct (extendVec A a) x := by
    simp [B, extendForm, Matrix.toBilin'_apply']
  have hmem : x ∈ scalarExtension A U ↔ ∀ a : B.orthogonal U, extendForm A B (extendVec A a.val) x = 0 := by
    rw [← mem_orthogonal_scalarExtension_iff, ← scalarExtension_orthogonal A B hB, B.orthogonal_orthogonal hB hs.isRefl]
  rw [hmem]
  constructor
  · intro h a ha
    exact (he a) ▸ h ⟨a, fun u hu => (hp a u).symm ▸ ha u hu⟩
  · intro h a
    rw [he]
    exact h a.val fun u hu => (hp a.val u) ▸ a.property u hu

open SecantRealData RealRank



theorem exists_separating_hyperplane {F : Type*} [Field F] [Algebra F ℝ]
    (U : Submodule F (N → F)) {y : N → ℝ} (hy : y ∉ scalarExtension ℝ U) :
    ∃ a : N → F, (scalarExtension ℝ U : Set (N → ℝ)) ⊆ hyperplane (extendVec ℝ a) ∧ y ∉ hyperplane (extendVec ℝ a) := by
  classical
  rw [mem_scalarExtension_iff_dotProduct] at hy
  push Not at hy
  obtain ⟨a, ha, hmiss⟩ := hy
  exact ⟨a, fun x hx => (mem_scalarExtension_iff_dotProduct U x).mp hx a ha, hmiss⟩



theorem Detects.of_presented [Algebra K ℝ] {Y : Set (N → ℝ)} {j : ℕ} (hj : 0 < j)
    (hY : Presented K Y) (hc : LinearlyClean Y j) (hd : dim Y ≤ j) : Detects K Y j where
  cap _ hx := (coordinateDim_le_dim (projectionDicts_of_presented hY) hx).trans hd
  full F x hx hr U hU y hy := by
    by_contra hmiss
    obtain ⟨a, ha, hay⟩ := exists_separating_hyperplane U hmiss
    exact hay (subset_hyperplane_of_full_dim hY hj hc F a hx hr (ha hU) hy)

end Hyperplanes

section NumericGrade
variable [Fintype N]



theorem dotProduct_gradeCoeffs (ℓ : (N → K) →ₗ[K] K) (x : N → K) : dotProduct (gradeCoeffs ℓ) x = ℓ x := by
  simpa only [dotProduct, gradeCoeffs, map_sum, map_smul, Pi.basisFun_repr, smul_eq_mul, mul_comm] using
    congrArg ℓ ((Pi.basisFun K N).sum_repr x)

@[simp] theorem gradeCoeffs_dotProductBilin (a : N → K) : gradeCoeffs (dotProductBilin K K a) = a := by
  classical
  funext i
  change dotProduct a (Pi.basisFun K N i) = a i
  rw [Pi.basisFun_apply, dotProduct_single_one]















def gradeOverSubfield (k : Subfield A) (g : (N → A) →ₗ[A] A) (hg : ∀ i, gradeCoeffs g i ∈ k) :
    (N → k) →ₗ[k] k := dotProductBilin k k (fun i => ⟨_, hg i⟩)

@[simp] theorem extendGrade_gradeOverSubfield (k : Subfield A) (g : (N → A) →ₗ[A] A) (hg : ∀ i, gradeCoeffs g i ∈ k) :
    extendGrade A (gradeOverSubfield k g hg) = g := by
  unfold extendGrade gradeOverSubfield
  rw [gradeCoeffs_dotProductBilin]
  exact LinearMap.ext (dotProduct_gradeCoeffs g)












theorem exists_countable_gradeField (old : Subfield ℝ) [Countable old] (g : (N → ℝ) →ₗ[ℝ] ℝ)
    (C : Set ℝ) (hC : C.Countable) : ∃ k : Subfield ℝ, old ≤ k ∧ Countable k ∧ C ⊆ k ∧
      (∀ i, gradeCoeffs g i ∈ k) := by
  have hold : (old : Set ℝ).Countable := inferInstanceAs (Countable old)
  obtain ⟨k, hk, h⟩ := SecantRealData.exists_countable_field (((old : Set ℝ) ∪ C) ∪ Set.range (gradeCoeffs g))
    ((hold.union hC).union (Set.countable_range _))
  exact ⟨k.toSubfield, fun _ ht => h (.inl (.inl ht)), hk, fun _ ht => h (.inl (.inr ht)), fun i => h (.inr ⟨i, rfl⟩)⟩











end NumericGrade

end
end Erdos1083.SecantSupport
