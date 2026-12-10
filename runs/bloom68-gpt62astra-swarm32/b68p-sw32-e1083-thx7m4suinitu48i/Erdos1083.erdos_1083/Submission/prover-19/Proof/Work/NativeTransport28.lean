import Submission.Proof.Work.RootSlice
import Submission.Proof.Work.TraceDim28

/-! # Transport of a grade-one shore to native ambient coordinates





-/

namespace Erdos1083.NativeTransport28

open Set Submodule Module

noncomputable section

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {N m : ℕ}
  (L : E ≃ₗ[ℝ] (Fin N → ℝ)) (B : LinearMap.BilinForm ℝ E)


def pushB : LinearMap.BilinForm ℝ (Fin N → ℝ) := LinearMap.BilinForm.congr L B

@[simp] theorem pushB_apply (x y : Fin N → ℝ) :
    pushB L B x y = B (L.symm x) (L.symm y) := rfl

theorem pushB_symm (hs : B.IsSymm) : (pushB L B).IsSymm := ⟨fun _ _ ↦ hs.eq _ _⟩

theorem pushB_nondegenerate (hn : B.Nondegenerate) : (pushB L B).Nondegenerate := hn.congr L


abbrev pushSpace (U : Submodule ℝ E) := U.map L.toLinearMap


def pushGrade (grade : E →ₗ[ℝ] ℝ) : (Fin N → ℝ) →ₗ[ℝ] ℝ := grade.comp L.symm.toLinearMap

@[simp] theorem pushGrade_apply (grade : E →ₗ[ℝ] ℝ) (x : Fin N → ℝ) :
    pushGrade L grade x = grade (L.symm x) := rfl


theorem pushSpace_orthogonal (U : Submodule ℝ E) :
    pushSpace L (B.orthogonal U) = (pushB L B).orthogonal (pushSpace L U) := by
  ext x
  rw [Submodule.mem_map_equiv]
  constructor
  · intro hx y hy
    exact hx _ ((U.mem_map_equiv (e := L)).mp hy)
  · intro hx y hy
    simpa only [pushB_apply, L.symm_apply_apply] using hx (L y) (Submodule.mem_map_of_mem hy)





@[simp] theorem apply_mem_orthogonal_iff (U : Submodule ℝ E) (x : E) :
    L x ∈ (pushB L B).orthogonal (pushSpace L U) ↔ x ∈ B.orthogonal U := by
  rw [← pushSpace_orthogonal, Submodule.mem_map_equiv, L.symm_apply_apply]


theorem pushSpace_null_iff (U : Submodule ℝ E) :
    (∀ x ∈ pushSpace L U, pushB L B x x = 0) ↔ ∀ x ∈ U, B x x = 0 := by
  constructor
  · intro h x hx
    simpa only [pushB_apply, L.symm_apply_apply] using h (L x) (Submodule.mem_map_of_mem hx)
  · intro h x hx
    exact h _ ((U.mem_map_equiv (e := L)).mp hx)

variable {grade : E →ₗ[ℝ] ℝ} {G : Submodule ℝ E} (c : RootSlice.Chart grade G m)


def affF : (Fin m → ℝ) →ᵃ[ℝ] (Fin N → ℝ) where
  toFun z := L (c.F z)
  linear := L.toLinearMap.comp c.A
  map_vadd' z v := by
    change L (c.x0 + c.A (v + z)) = L (c.A v) + L (c.x0 + c.A z)
    simp only [map_add]
    abel

@[simp] theorem affF_apply (z : Fin m → ℝ) : affF L c z = L (c.F z) := rfl

theorem affF_injective : Function.Injective (affF L c) := L.injective.comp c.F_injective


def nativeImage (Y : Set (Fin m → ℝ)) : Set (Fin N → ℝ) := affF L c '' Y

theorem nativeImage_eq (Y : Set (Fin m → ℝ)) : nativeImage L c Y = L '' (c.F '' Y) :=
  (image_image L c.F Y).symm







theorem nativeImage_grade (Y : Set (Fin m → ℝ)) :
    ∀ x ∈ nativeImage L c Y, pushGrade L grade x = 1 := by
  rintro _ ⟨z, _, rfl⟩
  simp















theorem preimage_orthogonal (U : Submodule ℝ E) :
    affF L c ⁻¹' ((pushB L B).orthogonal (pushSpace L U) : Set _) = c.F ⁻¹' (B.orthogonal U : Set E) :=
  Set.ext fun z ↦ apply_mem_orthogonal_iff L B U (c.F z)


theorem image_cut (U : Submodule ℝ E) (Y : Set (Fin m → ℝ)) :
    affF L c '' (Y ∩ c.F ⁻¹' (B.orthogonal U : Set E)) =
      nativeImage L c Y ∩ ((pushB L B).orthogonal (pushSpace L U) : Set _) := by
  rw [← preimage_orthogonal L B c U, image_inter_preimage, nativeImage]


abbrev sourceK (Y : Set (Fin m → ℝ)) := B.orthogonal (span ℝ (c.F '' Y))
abbrev nativeK (Y : Set (Fin m → ℝ)) := (pushB L B).orthogonal (span ℝ (nativeImage L c Y))

theorem pushSpace_span (Y : Set (Fin m → ℝ)) :
    pushSpace L (span ℝ (c.F '' Y)) = span ℝ (nativeImage L c Y) := by
  rw [nativeImage_eq]
  exact Submodule.map_span _ _






theorem pushSpace_sourceK (Y : Set (Fin m → ℝ)) :
    pushSpace L (sourceK B c Y) = nativeK L B c Y := by
  rw [sourceK, pushSpace_orthogonal, pushSpace_span]



def quotientImageEquiv (U K : Submodule ℝ E) (K' : Submodule ℝ (Fin N → ℝ))
    (hK : pushSpace L K = K') : U.map K.mkQ ≃ₗ[ℝ] (pushSpace L U).map K'.mkQ := by
  let q := Submodule.Quotient.equiv K K' L hK
  apply q.ofSubmodules
  change (U.map K.mkQ).map q.toLinearMap = (U.map L.toLinearMap).map K'.mkQ
  rw [← Submodule.map_comp, ← Submodule.map_comp]
  rfl

theorem finrank_quotientImage (U : Submodule ℝ E) (Y : Set (Fin m → ℝ)) :
    finrank ℝ (U.map (sourceK B c Y).mkQ) = finrank ℝ ((pushSpace L U).map (nativeK L B c Y).mkQ) :=
  (quotientImageEquiv L U _ _ (pushSpace_sourceK L B c Y)).finrank_eq








theorem line_le_orthogonal_sourceK (hs : B.IsSymm) {b : Submodule ℝ E} {x : E}
    (hb : ℝ ∙ x = b) {Y : Set (Fin m → ℝ)} (hx : x ∈ c.F '' Y) :
    b ≤ B.orthogonal (sourceK B c Y) := by
  rw [← hb, span_singleton_le_iff_mem]
  exact LinearMap.BilinForm.le_orthogonal_orthogonal hs.isRefl (subset_span hx)


theorem line_null_of_rep {b : Submodule ℝ E} {x : E} (hb : ℝ ∙ x = b) (hx : B x x = 0) :
    ∀ v ∈ b, ∀ w ∈ b, B v w = 0 := by
  subst b
  intro v hv w hw
  obtain ⟨a, rfl⟩ := mem_span_singleton.mp hv
  obtain ⟨t, rfl⟩ := mem_span_singleton.mp hw
  simp [LinearMap.smul_apply, hx]

section Dimension

open RealRank TraceDim28



theorem finrank_le_half_of_null [FiniteDimensional ℝ E] {d : ℕ} (hd : finrank ℝ E = 2*d+2)
    (hn : B.Nondegenerate) (T : Submodule ℝ E) (hT : T ≤ B.orthogonal T) : finrank ℝ T ≤ d+1 := by
  have h := Submodule.finrank_mono hT
  rw [LinearMap.BilinForm.finrank_orthogonal hn, hd] at h
  omega




theorem high_nullSlice_bounds [FiniteDimensional ℝ E] {d e : ℕ} (hd : finrank ℝ E = 2*d+2)
    (ha : 2 ≤ d-e) (hs : B.IsSymm) (hn : B.Nondegenerate) {T : Submodule ℝ E}
    {F : E →ₗ[ℝ] (Fin N → ℝ)} {S : Set (Fin N → ℝ)} (hS : S ⊆ F '' nullSlice B T grade)
    (hh : (d-e)+d-1 ≤ dim S) :
    B.restrict T ≠ 0 ∧ dim S + 2 ≤ finrank ℝ T ∧ finrank ℝ (B.orthogonal T) ≤ e+1 := by
  have hg : S ⊆ F '' gradeSlice T grade := hS.trans (image_mono fun _ hx ↦ ⟨hx.1, hx.2.1⟩)
  have h1 := (gradeSlice_bounds hg).1
  have hB : B.restrict T ≠ 0 := by
    intro hz
    have ht : T ≤ B.orthogonal T := fun x hx y hy ↦
      LinearMap.congr_fun (LinearMap.congr_fun hz (⟨y, hy⟩ : T)) (⟨x, hx⟩ : T)
    have := finrank_le_half_of_null B hd hn T ht
    omega
  have h2 := (nullSlice_bounds hs hB hS).1
  have hr := LinearMap.BilinForm.finrank_orthogonal hn T
  exact ⟨hB, by omega, by omega⟩



theorem native_span_bounds {d e : ℕ} (hd : finrank ℝ E = 2*d+2) (ha : 2 ≤ d-e)
    (hs : B.IsSymm) (hn : B.Nondegenerate) (Y : Set (Fin m → ℝ))
    (hnull : ∀ z ∈ Y, B (c.F z) (c.F z) = 0) (hh : (d-e)+d-1 ≤ dim (nativeImage L c Y)) :
    B.restrict (span ℝ (c.F '' Y)) ≠ 0 ∧
      dim (nativeImage L c Y) + 2 ≤ finrank ℝ (span ℝ (c.F '' Y)) ∧ finrank ℝ (sourceK B c Y) ≤ e+1 := by
  let := L.symm.finiteDimensional
  apply high_nullSlice_bounds B hd ha hs hn (F := L.toLinearMap) (grade := grade) _ hh
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨c.F z, ⟨subset_span ⟨z, hz, rfl⟩, c.ell_F z, hnull z hz⟩, rfl⟩








end Dimension

end
end Erdos1083.NativeTransport28
