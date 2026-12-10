import Submission.Proof.SecantEmbedMap

/-! # Polar costs over the field of all decoded sites

`embeddedPlane L z T` is the span in **ambient coordinates** but **over the
full field** `F = siteField K z T`. Its vector rank is that of the decoded
sites, even when `T` is dependent. Its polar is taken for the ambient form,
not the (possibly singular) pullback to the range of `L`.

* `orthogonal_cost_embed` needs neither a null point nor a nonnull witness;
  `hyperplane_cost_embed` uses ordinary covector evaluation without a form input.
* `null_cost_embed_of_notMem_range` constructs the missing nonnull witness
  over `F` when the point avoids the scalar extension of the range of `L`.
* `orthogonal_cost`, `null_cost_of_nonnull` and `fullSpan_polar_cost_cases`
  are the identity-embedding versions. In particular the wholly-null test
  for the case split can be made in the original ambient coordinates over `A`.

The additive bounds use the additive chart estimates in `SecantPolar`, so a
polar too small to contain the required normalized point is ruled out, not
silently assigned cost zero by truncated subtraction.
-/

namespace Erdos1083.SecantEmbed

open Module Submodule SecantField SecantPolar SecantGenericPolar SecantBlocks

noncomputable section

section Orthogonal
variable {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V]


theorem mem_orthogonal_siteSpan_iff (B : LinearMap.BilinForm F V) (z : ι → V) (T : Finset ι)
    {p : V} : p ∈ B.orthogonal (siteSpan F z T) ↔ ∀ i ∈ T, B (z i) p = 0 := by
  rw [siteSpan_eq_span]
  constructor
  · intro h i hi
    exact h _ (subset_span ⟨⟨i, hi⟩, rfl⟩)
  · intro h
    have hle : span F (Set.range fun i : T => z i) ≤ (B.flip p).ker :=
      span_le.mpr (by rintro _ ⟨i, rfl⟩; exact h i i.property)
    exact fun _ hv => hle hv




theorem exists_nonnull_orthogonal_of_notMem {A N : Type*} [Field A] [Algebra F A] [Fintype N]
    [CharZero F] (B : LinearMap.BilinForm F (N → F)) (hB : B.Nondegenerate) (hs : B.IsSymm)
    {S : Submodule F (N → F)} {p : N → A} (hp : p ∈ scalarExtension A (B.orthogonal S))
    (hout : p ∉ scalarExtension A S) : ∃ v : B.orthogonal S, B v.val v.val ≠ 0 := by
  apply (exists_nonnull_iff_not_le_orthogonal B hs _).mpr
  intro h
  rw [B.orthogonal_orthogonal hB hs.isRefl] at h
  exact hout (scalarExtension_mono h hp)

end Orthogonal

variable {K A M N ι : Type*} [Field K] [Field A] [Algebra K A] [Fintype M]


def embeddedPlane (L : (M → K) →ₗ[K] (N → K)) (z : ι → M → A) (T : Finset ι) :
    Submodule (siteField K z T) (N → siteField K z T) :=
  (priorPlane K z T).map (extendMap (siteField K z T) L)

theorem scalarExtension_embeddedPlane (L : (M → K) →ₗ[K] (N → K)) (z : ι → M → A) (T : Finset ι) :
    scalarExtension A (embeddedPlane L z T) = siteSpan A (fun i => extendMap A L (z i)) T := by
  rw [embeddedPlane, scalarExtension_map, extendMap_tower, scalarExtension_priorPlane, siteSpan_map]

variable [Fintype N]

theorem finrank_embeddedPlane {L : (M → K) →ₗ[K] (N → K)} (hL : Function.Injective L)
    (z : ι → M → A) (T : Finset ι) :
    finrank (siteField K z T) (embeddedPlane L z T) = finrank A (siteSpan A z T) := by
  rw [← finrank_scalarExtension A, scalarExtension_embeddedPlane, finrank_siteSpan_extendMap hL]


abbrev embeddedPolar (B : LinearMap.BilinForm K (N → K)) (L : (M → K) →ₗ[K] (N → K))
    (z : ι → M → A) (T : Finset ι) : Submodule (siteField K z T) (N → siteField K z T) :=
  (extendForm (siteField K z T) B).orthogonal (embeddedPlane L z T)

theorem scalarExtension_embeddedPolar (B : LinearMap.BilinForm K (N → K)) (hB : B.Nondegenerate)
    (L : (M → K) →ₗ[K] (N → K)) (z : ι → M → A) (T : Finset ι) :
    scalarExtension A (embeddedPolar B L z T) =
      (extendForm A B).orthogonal (siteSpan A (fun i => extendMap A L (z i)) T) := by
  rw [embeddedPolar, scalarExtension_orthogonal A _ (extendForm_nondegenerate _ hB),
    extendForm_tower, scalarExtension_embeddedPlane]

theorem mem_scalarExtension_embeddedPolar_iff (B : LinearMap.BilinForm K (N → K))
    (hB : B.Nondegenerate) (L : (M → K) →ₗ[K] (N → K)) (z : ι → M → A) (T : Finset ι) {p : N → A} :
    p ∈ scalarExtension A (embeddedPolar B L z T) ↔
      ∀ i ∈ T, extendForm A B (extendMap A L (z i)) p = 0 := by
  rw [scalarExtension_embeddedPolar B hB, mem_orthogonal_siteSpan_iff]

theorem finrank_embeddedPolar_add (B : LinearMap.BilinForm K (N → K)) (hB : B.Nondegenerate)
    {L : (M → K) →ₗ[K] (N → K)} (hL : Function.Injective L) (z : ι → M → A) (T : Finset ι) :
    finrank (siteField K z T) (embeddedPolar B L z T) + finrank A (siteSpan A z T) = Fintype.card N := by
  rw [embeddedPolar, (extendForm (siteField K z T) B).finrank_orthogonal
    (extendForm_nondegenerate _ hB) (embeddedPlane L z T), finrank_pi, finrank_embeddedPlane hL]
  exact Nat.sub_add_cancel (by
    simpa only [finrank_pi, finrank_embeddedPlane hL] using (embeddedPlane L z T).finrank_le)



theorem orthogonal_cost_embed (B : LinearMap.BilinForm K (N → K)) (hB : B.Nondegenerate)
    {L : (M → K) →ₗ[K] (N → K)} (hL : Function.Injective L) (z : ι → M → A) (T : Finset ι)
    {p : N → A} {t : N} (horth : ∀ i ∈ T, extendForm A B (extendMap A L (z i)) p = 0) (ht : p t = 1) :
    coordinateDim (siteField K z T) p + finrank A (siteSpan A z T) + 1 ≤ Fintype.card N := by
  have hp := (mem_scalarExtension_embeddedPolar_iff B hB L z T).mpr horth
  have hd := coordinateDim_add_one_le_finrank hp ht
  have hr := finrank_embeddedPolar_add B hB hL z T
  omega














section Null
variable [CharZero A]



theorem exists_nonnull_embeddedPolar_iff (B : LinearMap.BilinForm K (N → K)) (hB : B.Nondegenerate)
    (hs : B.IsSymm) (L : (M → K) →ₗ[K] (N → K)) (z : ι → M → A) (T : Finset ι) :
    (∃ v : embeddedPolar B L z T, extendForm (siteField K z T) B v.val v.val ≠ 0) ↔
      ∃ v ∈ (extendForm A B).orthogonal (siteSpan A (fun i => extendMap A L (z i)) T),
        extendForm A B v v ≠ 0 := by
  have h := (exists_nonnull_scalarExtension_iff (A := A) (extendForm (siteField K z T) B)
    (extendForm_isSymm _ hs) (embeddedPolar B L z T)).symm
  rw [scalarExtension_embeddedPolar B hB, extendForm_tower] at h
  exact h.trans ⟨fun ⟨v, hv⟩ => ⟨v.val, v.property, hv⟩, fun ⟨v, hv, hn⟩ => ⟨⟨v, hv⟩, hn⟩⟩



theorem exists_nonnull_embeddedPolar_of_notMem_range (B : LinearMap.BilinForm K (N → K))
    (hB : B.Nondegenerate) (hs : B.IsSymm) (L : (M → K) →ₗ[K] (N → K)) (z : ι → M → A) (T : Finset ι)
    {p : N → A} (horth : ∀ i ∈ T, extendForm A B (extendMap A L (z i)) p = 0)
    (hout : p ∉ scalarExtension A L.range) :
    ∃ v : embeddedPolar B L z T, extendForm (siteField K z T) B v.val v.val ≠ 0 := by
  apply exists_nonnull_orthogonal_of_notMem (extendForm (siteField K z T) B)
    (extendForm_nondegenerate _ hB) (extendForm_isSymm _ hs)
    ((mem_scalarExtension_embeddedPolar_iff B hB L z T).mpr horth)
  intro hp
  rw [scalarExtension_embeddedPlane, siteSpan_map] at hp
  rw [← range_extendMap] at hout
  exact hout (LinearMap.map_le_range hp)


theorem null_cost_embed_of_nonnull (B : LinearMap.BilinForm K (N → K)) (hB : B.Nondegenerate)
    {L : (M → K) →ₗ[K] (N → K)} (hL : Function.Injective L) (z : ι → M → A) (T : Finset ι)
    {p : N → A} {t : N} (horth : ∀ i ∈ T, extendForm A B (extendMap A L (z i)) p = 0) (ht : p t = 1)
    (hnon : ∃ v : embeddedPolar B L z T, extendForm (siteField K z T) B v.val v.val ≠ 0)
    (hnull : extendForm A B p p = 0) :
    coordinateDim (siteField K z T) p + finrank A (siteSpan A z T) + 2 ≤ Fintype.card N := by
  have hp := (mem_scalarExtension_embeddedPolar_iff B hB L z T).mpr horth
  have hd := coordinateDim_add_two_le_finrank (extendForm (siteField K z T) B) hp ht hnon
    (by rwa [extendForm_tower])
  have hr := finrank_embeddedPolar_add B hB hL z T
  omega



theorem null_cost_embed_of_notMem_range (B : LinearMap.BilinForm K (N → K)) (hB : B.Nondegenerate)
    (hs : B.IsSymm) {L : (M → K) →ₗ[K] (N → K)} (hL : Function.Injective L)
    (z : ι → M → A) (T : Finset ι) {p : N → A} {t : N}
    (horth : ∀ i ∈ T, extendForm A B (extendMap A L (z i)) p = 0) (ht : p t = 1)
    (hnull : extendForm A B p p = 0) (hout : p ∉ scalarExtension A L.range) :
    coordinateDim (siteField K z T) p + finrank A (siteSpan A z T) + 2 ≤ Fintype.card N :=
  null_cost_embed_of_nonnull B hB hL z T horth ht
    (exists_nonnull_embeddedPolar_of_notMem_range B hB hs L z T horth hout) hnull
















end Null

section FullSpan


theorem orthogonal_cost (B : LinearMap.BilinForm K (N → K)) (hB : B.Nondegenerate)
    (z : ι → N → A) (T : Finset ι) {p : N → A} {t : N}
    (horth : ∀ i ∈ T, extendForm A B (z i) p = 0) (ht : p t = 1) :
    coordinateDim (siteField K z T) p + finrank A (siteSpan A z T) + 1 ≤ Fintype.card N :=
  orthogonal_cost_embed B hB (L := LinearMap.id) Function.injective_id z T
    (by simpa only [extendMap_id, LinearMap.id_apply] using horth) ht


theorem null_cost_of_nonnull [CharZero A] (B : LinearMap.BilinForm K (N → K)) (hB : B.Nondegenerate)
    (hs : B.IsSymm) (z : ι → N → A) (T : Finset ι) {p : N → A} {t : N}
    (horth : ∀ i ∈ T, extendForm A B (z i) p = 0) (ht : p t = 1) (hnull : extendForm A B p p = 0)
    (hnon : ∃ v ∈ (extendForm A B).orthogonal (siteSpan A z T), extendForm A B v v ≠ 0) :
    coordinateDim (siteField K z T) p + finrank A (siteSpan A z T) + 2 ≤ Fintype.card N := by
  apply null_cost_embed_of_nonnull B hB (L := LinearMap.id) Function.injective_id z T _ ht _ hnull
  · simpa only [extendMap_id, LinearMap.id_apply] using horth
  · apply (exists_nonnull_embeddedPolar_iff B hB hs LinearMap.id z T).mpr
    simpa only [extendMap_id, LinearMap.id_apply] using hnon



theorem fullSpan_polar_cost_cases [CharZero A] (B : LinearMap.BilinForm K (N → K))
    (hB : B.Nondegenerate) (hs : B.IsSymm) (z : ι → N → A) (T : Finset ι) {p : N → A} {t : N}
    (horth : ∀ i ∈ T, extendForm A B (z i) p = 0) (ht : p t = 1) (hnull : extendForm A B p p = 0) :
    ((∀ v ∈ (extendForm A B).orthogonal (siteSpan A z T), extendForm A B v v = 0) ∧
      coordinateDim (siteField K z T) p + finrank A (siteSpan A z T) + 1 ≤ Fintype.card N) ∨
    ((∃ v ∈ (extendForm A B).orthogonal (siteSpan A z T), extendForm A B v v ≠ 0) ∧
      coordinateDim (siteField K z T) p + finrank A (siteSpan A z T) + 2 ≤ Fintype.card N) := by
  by_cases h : ∀ v ∈ (extendForm A B).orthogonal (siteSpan A z T), extendForm A B v v = 0
  · exact Or.inl ⟨h, orthogonal_cost B hB z T horth ht⟩
  · push Not at h
    exact Or.inr ⟨h, null_cost_of_nonnull B hB hs z T horth ht hnull h⟩

end FullSpan
end
end Erdos1083.SecantEmbed
