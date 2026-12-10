import Submission.Proof.SecantGenericSpan
import Submission.Proof.SecantBlocks

/-! # Constant linear embeddings of site coordinates

The map on coordinate spaces is given by the same matrix everywhere in the
field tower. A left inverse over the constants remains a left inverse after
extension. In particular decoding does not adjoin any coordinates, either for
one site or for an entire (possibly dependent) tuple.
-/

namespace Erdos1083.SecantEmbed

open Module Submodule SecantField SecantPolar SecantGenericPolar SecantBlocks

noncomputable section

variable {K A M N ι : Type*} [Field K] [Field A] [Algebra K A] [Fintype M]


def extendMap (A : Type*) [Field A] [Algebra K A] (L : (M → K) →ₗ[K] (N → K)) :
    (M → A) →ₗ[A] (N → A) := by
  classical
  exact ((LinearMap.toMatrix' L).map (algebraMap K A)).toLin'

@[simp] theorem extendMap_id (A : Type*) [Field A] [Algebra K A] :
    extendMap A (LinearMap.id : (M → K) →ₗ[K] (M → K)) = LinearMap.id := by
  classical
  simp [extendMap]

@[simp] theorem extendMap_comp {P : Type*} [Fintype N] (A : Type*) [Field A] [Algebra K A]
    (H : (N → K) →ₗ[K] (P → K)) (L : (M → K) →ₗ[K] (N → K)) :
    extendMap A (H.comp L) = (extendMap A H).comp (extendMap A L) := by
  classical
  simp only [extendMap, LinearMap.toMatrix'_comp, Matrix.map_mul, Matrix.toLin'_mul]

@[simp] theorem extendMap_tower (F : Type*) [Field F] [Algebra K F] [Algebra F A]
    [IsScalarTower K F A] (L : (M → K) →ₗ[K] (N → K)) :
    extendMap A (extendMap F L) = extendMap A L := by
  classical
  simp only [extendMap, LinearMap.toMatrix'_toLin']
  apply congrArg Matrix.toLin'
  ext i j
  exact (IsScalarTower.algebraMap_apply K F A _).symm

@[simp] theorem extendMap_extendVec (L : (M → K) →ₗ[K] (N → K)) (z : M → K) :
    extendMap A L (extendVec A z) = extendVec A (L z) := by
  classical
  funext n
  simpa only [extendMap, extendVec, Matrix.toLin'_apply, Function.comp_apply,
    LinearMap.toMatrix'_mulVec] using
    ((algebraMap K A).map_mulVec (LinearMap.toMatrix' L) z n).symm


theorem scalarExtension_map (A : Type*) [Field A] [Algebra K A]
    (L : (M → K) →ₗ[K] (N → K)) (S : Submodule K (M → K)) :
    scalarExtension A (S.map L) = (scalarExtension A S).map (extendMap A L) := by
  rw [scalarExtension, scalarExtension, map_span]
  apply congrArg (span A)
  ext v
  constructor
  · rintro ⟨⟨_, x, hx, rfl⟩, rfl⟩
    exact ⟨_, ⟨⟨x, hx⟩, rfl⟩, extendMap_extendVec L x⟩
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨⟨L x.val, ⟨x.val, x.property, rfl⟩⟩, (extendMap_extendVec L x.val).symm⟩


theorem range_extendMap (A : Type*) [Field A] [Algebra K A] (L : (M → K) →ₗ[K] (N → K)) :
    (extendMap A L).range = scalarExtension A L.range := by
  classical
  have h : L.range = span K (Set.range (LinearMap.toMatrix' L).col) := by
    simpa only [Matrix.toLin'_toMatrix'] using Matrix.range_toLin' (LinearMap.toMatrix' L)
  rw [extendMap, Matrix.range_toLin', h, scalarExtension_span]
  rfl


theorem extendMap_apply_mem (F : IntermediateField K A) (L : (M → K) →ₗ[K] (N → K))
    {z : M → A} (hz : ∀ m, z m ∈ F) (n : N) : extendMap A L z n ∈ F := by
  classical
  exact F.sum_mem fun m _ => F.mul_mem (F.algebraMap_mem _) (hz m)

theorem coordinateField_extendMap_le (L : (M → K) →ₗ[K] (N → K)) (z : M → A) :
    coordinateField K (extendMap A L z) ≤ coordinateField K z :=
  IntermediateField.adjoin_le_iff.mpr (Set.range_subset_iff.mpr
    (extendMap_apply_mem _ L fun m => IntermediateField.subset_adjoin K _ ⟨m, rfl⟩))

theorem siteField_extendMap_le (L : (M → K) →ₗ[K] (N → K)) (z : ι → M → A) (T : Finset ι) :
    siteField K (fun i => extendMap A L (z i)) T ≤ siteField K z T := by
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨⟨i, n⟩, rfl⟩
  exact extendMap_apply_mem (siteField K z T) L (z := z i)
    (fun m => IntermediateField.subset_adjoin K (Set.range (siteCoords z T)) ⟨(i, m), rfl⟩) n


theorem siteSpan_map {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (L : V →ₗ[K] W) (z : ι → V) (T : Finset ι) :
    siteSpan K (fun i => L (z i)) T = (siteSpan K z T).map L := by
  rw [siteSpan_eq_span, siteSpan_eq_span, map_span, ← Set.range_comp]
  rfl

variable [Fintype N]


theorem extendMap_leftInverse (A : Type*) [Field A] [Algebra K A]
    {L : (M → K) →ₗ[K] (N → K)} (hL : Function.Injective L) :
    Function.LeftInverse (extendMap A L.leftInverse) (extendMap A L) := by
  have h := congrArg (extendMap A) (LinearMap.leftInverse_comp_of_inj (LinearMap.ker_eq_bot.mpr hL))
  rw [extendMap_comp, extendMap_id] at h
  exact LinearMap.congr_fun h

theorem extendMap_injective (A : Type*) [Field A] [Algebra K A]
    {L : (M → K) →ₗ[K] (N → K)} (hL : Function.Injective L) : Function.Injective (extendMap A L) :=
  (extendMap_leftInverse A hL).injective

theorem coordinateField_extendMap {L : (M → K) →ₗ[K] (N → K)} (hL : Function.Injective L)
    (z : M → A) : coordinateField K (extendMap A L z) = coordinateField K z := by
  refine le_antisymm (coordinateField_extendMap_le L z) ?_
  simpa only [extendMap_leftInverse A hL z] using
    coordinateField_extendMap_le L.leftInverse (extendMap A L z)


theorem siteField_extendMap {L : (M → K) →ₗ[K] (N → K)} (hL : Function.Injective L)
    (z : ι → M → A) (T : Finset ι) :
    siteField K (fun i => extendMap A L (z i)) T = siteField K z T := by
  refine le_antisymm (siteField_extendMap_le L z T) ?_
  simpa only [extendMap_leftInverse A hL _] using
    siteField_extendMap_le L.leftInverse (fun i => extendMap A L (z i)) T

theorem blockRank_extendMap {L : (M → K) →ₗ[K] (N → K)} (hL : Function.Injective L)
    (z : ι → M → A) (T : Finset ι) : blockRank K (fun i => extendMap A L (z i)) T = blockRank K z T :=
  congrArg (fun E : IntermediateField K A => (Algebra.trdeg K E).toNat) (siteField_extendMap hL z T)






theorem finrank_siteSpan_extendMap {L : (M → K) →ₗ[K] (N → K)} (hL : Function.Injective L)
    (z : ι → M → A) (T : Finset ι) :
    finrank A (siteSpan A (fun i => extendMap A L (z i)) T) = finrank A (siteSpan A z T) := by
  rw [siteSpan_map]
  exact (equivMapOfInjective _ (extendMap_injective A hL) _).finrank_eq.symm


theorem exists_decode {L : (M → K) →ₗ[K] (N → K)} (hL : Function.Injective L)
    {y : N → A} (hy : y ∈ scalarExtension A L.range) :
    ∃ z : M → A, extendMap A L z = y ∧ coordinateField K y = coordinateField K z := by
  rw [← range_extendMap] at hy
  obtain ⟨z, rfl⟩ := hy
  exact ⟨z, rfl, coordinateField_extendMap hL z⟩


theorem exists_decode_sites {L : (M → K) →ₗ[K] (N → K)} (hL : Function.Injective L)
    (y : ι → N → A) (hy : ∀ i, y i ∈ scalarExtension A L.range) :
    ∃ z : ι → M → A, (∀ i, extendMap A L (z i) = y i) ∧
      (∀ i, coordinateField K (y i) = coordinateField K (z i)) ∧
      ∀ T : Finset ι, siteField K y T = siteField K z T := by
  choose z hz hf using fun i => exists_decode hL (hy i)
  exact ⟨z, hz, hf, fun T => (funext hz) ▸ siteField_extendMap hL z T⟩


theorem exists_embedding_of_finrank (Z : Submodule K (N → K)) (hZ : finrank K Z = Fintype.card M) :
    ∃ L : (M → K) →ₗ[K] (N → K), Function.Injective L ∧ L.range = Z := by
  let e : (M → K) ≃ₗ[K] Z := LinearEquiv.ofFinrankEq _ _ (by rw [finrank_pi, hZ])
  exact ⟨Z.subtype.comp e.toLinearMap, Subtype.val_injective.comp e.injective,
    (LinearMap.range_comp_of_range_eq_top _ e.range).trans Z.range_subtype⟩

end
end Erdos1083.SecantEmbed
