import Submission.Proof.SecantBertini

/-! # The bounded real bad locus and its exact generic resection envelope

All data in the conclusion use the original coordinates. The old field is enlarged once,
using only a basis of the support span, the ambient form and two affine grades. Any additional
countable field enlargement is then harmless, so the generic section can also avoid finitely
many independent rank tests specified by the user of the envelope.
-/
namespace Erdos1083.SecantEnvelope
open Module Submodule LinearMap RealRank SecantField SecantBlocks SecantPolar SecantBertini
open SecantGenericPolar SecantCount SecantRealData SecantSupport SecantBad RQE
noncomputable section
variable {N : Type*} [Fintype N]

open Classical in
private theorem extendForm_descend (k : Subfield ℝ) (B : LinearMap.BilinForm ℝ (N → ℝ))
    (hB : B.Nondegenerate) (hs : B.IsSymm)
    (hC : ∀ i t, LinearMap.BilinForm.toMatrix' B i t ∈ k) :
    ∃ B0 : LinearMap.BilinForm k (N → k), extendForm ℝ B0 = B ∧ B0.Nondegenerate ∧ B0.IsSymm := by
  let C : Matrix N N k := fun i t => ⟨_, hC i t⟩
  let B0 := C.toBilin'
  have he : extendForm ℝ B0 = B := by
    change ((LinearMap.BilinForm.toMatrix' C.toBilin').map (algebraMap k ℝ)).toBilin' = B
    rw [LinearMap.BilinForm.toMatrix'_toBilin']
    exact Matrix.toBilin'_toMatrix' B
  refine ⟨B0,he,?_,?_⟩
  · rw [← he,extendForm, LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero, ← RingHom.mapMatrix_apply,
      ← RingHom.map_det, ne_eq, map_eq_zero] at hB
    exact LinearMap.BilinForm.nondegenerate_toMatrix'_iff.mp (Matrix.nondegenerate_iff_det_ne_zero.mpr hB)
  · constructor
    intro x y
    apply (algebraMap k ℝ).injective
    rw [← extendForm_extendVec,← extendForm_extendVec,he,hs.eq]




theorem exists_point_envelope (old : Subfield ℝ) [Countable old] {Y : Set (N → ℝ)} {j : ℕ}
    (hd : Detects old Y j) (hj : 3 ≤ j) (hN : 3 ≤ Fintype.card N)
    (B : LinearMap.BilinForm ℝ (N → ℝ)) (hB : B.Nondegenerate) (hs : B.IsSymm)
    (blue red : (N → ℝ) →ₗ[ℝ] ℝ) (hb : ∀ x ∈ Y, blue x = 1) :
    ∃ k : Subfield ℝ, old ≤ k ∧ Countable k ∧ ∀ k' : Subfield ℝ, k ≤ k' → Countable k' →
      ∀ p ∈ bad B Y j, red p = 1 → coordinateDim k' p + 3 ≤ Fintype.card N := by
  classical
  let S := span ℝ Y
  let f := Module.finBasis ℝ S
  let z (i : Fin (finrank ℝ S)) : N → ℝ := (f i).val
  let V : Set ℝ := Set.range (Function.uncurry z)
  let C : Set ℝ := Set.range (Function.uncurry (LinearMap.BilinForm.toMatrix' B))
  obtain ⟨k, hok, hct, hD, hred⟩ := exists_countable_gradeField old red (V ∪ C ∪ Set.range (gradeCoeffs blue))
    (((Set.countable_range _).union (Set.countable_range _)).union (Set.countable_range _))
  refine ⟨k,hok,hct, ?_⟩
  intro k' hkk hct'
  let : Countable k' := hct'
  have hz (i t) : z i t ∈ k' := hkk (hD (.inl (.inl ⟨(i,t),rfl⟩)))
  let z' (i : Fin (finrank ℝ S)) (t : N) : k' := ⟨_, hz i t⟩
  let Z0 : Submodule k' (N→k') := span k' (Set.range z')
  have hZ : span ℝ Y = scalarExtension ℝ Z0 := by
    rw [show Z0 = _ from rfl, scalarExtension_span]
    have hh := congrArg (Submodule.map S.subtype) f.span_eq
    rw [Submodule.map_span, Submodule.map_top, S.range_subtype, ← Set.range_comp] at hh
    exact hh.symm
  have hC (i t) : LinearMap.BilinForm.toMatrix' B i t ∈ k' := hkk (hD (.inl (.inr ⟨(i,t),rfl⟩)))
  obtain ⟨B0,hB0,hnd,hbs⟩ := extendForm_descend k' B hB hs hC
  let l := gradeOverSubfield k' blue (fun n => hkk (hD (.inr ⟨n,rfl⟩)))
  let g := gradeOverSubfield k' red (fun n => hkk (hred n))
  have hbl : extendGrade ℝ l = blue := extendGrade_gradeOverSubfield ..
  have hre : extendGrade ℝ g = red := extendGrade_gradeOverSubfield ..
  intro p hp hgp
  exact point_bound_grade B0 hnd hbs hN hj (hd.mono_subfield (hok.trans hkk))
    (b:=l) (g:=g) (hbl.symm ▸ hb) Z0 hZ (hre.symm ▸ hgp) (hB0.symm ▸ hp)



theorem dim_le_of_point_bound (k : Subfield ℝ) [Countable k] (S : Set (N → ℝ)) (h : ℕ)
    (hb : ∀ x ∈ S, coordinateDim k x ≤ h) : dim S ≤ h := by
  classical
  apply Finset.sup_le
  intro J hJ
  have hopen : (interior (project ((↑) : J → N) S)).Nonempty := (Finset.mem_filter.mp hJ).2
  obtain ⟨x,hx,hr⟩ := exists_point_of_open (K:=k) ((↑) : J → N) hopen
  simpa only [Fintype.card_coe] using hr.trans (hb x hx)




theorem uniform_resection_envelope (N : Type*) [Fintype N] (fmt : ℕ) : ∃ D : ℕ,
    ∀ (old : Subfield ℝ) [Countable old] (Y : Set (N → ℝ)) (j : ℕ),
    Detects old Y j → HasFormat (RingHom.id ℝ) Y fmt → 3 ≤ j → 3 ≤ Fintype.card N →
    ∀ B : LinearMap.BilinForm ℝ (N → ℝ), B.Nondegenerate → B.IsSymm →
    ∀ blue red : (N → ℝ) →ₗ[ℝ] ℝ, (∀ x ∈ Y, blue x = 1) →
    let Z := bad B Y j
    let W := {p | p ∈ Z ∧ red p = 1}
    HasFormat (RingHom.id ℝ) Z D ∧ HasFormat (RingHom.id ℝ) W D ∧
      dim W ≤ Fintype.card N - 3 ∧
      (∃ k : Subfield ℝ, old ≤ k ∧ Countable k ∧ ∀ k' : Subfield ℝ, k ≤ k' → Countable k' →
        ∀ {I : Type} [Fintype I] (A : I × N → ℝ), AlgebraicIndependent k' A →
          dim (RealResection.slice A W) ≤ Fintype.card N - 3 - Fintype.card I) ∧
      ∀ U : Submodule ℝ (N → ℝ), (∀ p ∈ U, B p p = 0) →
        j-1 ≤ dim (Y ∩ (B.orthogonal U : Set _)) →
        2 ≤ finrank ℝ (U.map (B.orthogonal (span ℝ Y)).mkQ) → (U : Set _) ⊆ Z := by
  obtain ⟨D,hD⟩ := uniform_bad_format N fmt
  refine ⟨D,fun old _ Y j hd hfmt hj hN B hB hs blue red hblue => ?_⟩
  obtain ⟨k,hok,hcount,HK⟩ := exists_point_envelope old hd hj hN B hB hs blue red hblue
  let : Countable k := hcount
  obtain ⟨H,J⟩ := hD B Y j hfmt
  refine ⟨H, J red, dim_le_of_point_bound k _ _ (fun x hx => ?_),
    ⟨k,hok,hcount,fun k' hkk hk I _ A hi => ?_⟩, fun U hu ht htop => subset_bad_of_high B hB hs Y j U hu ht htop⟩
  · have := HK k le_rfl hcount x hx.1 hx.2
    omega
  · let : Countable k' := hk
    apply dim_slice_le_of_coordinateDim (K:=k') A hi
    intro p hp
    have := HK k' hkk hk p hp.1 hp.2
    omega

end
end Erdos1083.SecantEnvelope
