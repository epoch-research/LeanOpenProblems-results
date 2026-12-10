import Submission.AbelCoords104
import Submission.SlotRealization19
import Submission.CoordIndep19

/-! # Change of projection for an actual unary differential

In a characteristic-zero curve field, changing a nonconstant unary coordinate `x` to
another `t` changes the coefficient by the nonzero element `dx/dt` of `k(t,x)`.
No vector field on the ambient field is required to preserve this unary field.
-/

namespace Erdos104.UnaryChange19
open IntermediateField
open SlotRealization19 CoordIndep19

variable {k E : Type*} [Field k] [Field E] [Algebra k E] [CharZero k]

/-- Two nonconstant projections on an algebraic curve. This gives a single slope in the
actual unary field valid for *every* derivation of the larger field. -/
theorem exists_slope {t x : E} (hx : Transcendental k x) (hxt : IsAlgebraic k⟮t⟯ x) :
    ∃ s : E, s ∈ k⟮t,x⟯ ∧ IsAlgebraic k⟮t⟯ s ∧ s ≠ 0 ∧
      ∀ D : Derivation k E E, D x = s * D t := by
  let U := k⟮t,x⟯
  let T : U := AdjoinPair.gen₁ k t x
  let X : U := AdjoinPair.gen₂ k t x
  have hT : Transcendental k T := fun h ↦ (coord_exchange hx hxt).1 (h.algHom U.val)
  have hX : IsAlgebraic k⟮T⟯ X := (isAlgebraic_coord_map_iff U.val T X).mp hxt
  obtain ⟨δ, hd⟩ := AbelCoords104.exists_derivation (algebraicIndependent_iff_transcendental.mpr hT)
    (fun _ ↦ (1:U))
  have hdt : δ T = 1 := hd 0
  let s := U.val (δ X)
  have heval (D : Derivation k E E) : D x = s * D t := by
    let d : Derivation k U E := D.compAlgebraMap U
    let e : Derivation k U E := D t • (Algebra.linearMap U E).compDer δ
    have h₁ : (d-e) T = 0 := by
      change D t - D t * U.val (δ T) = 0
      simp [hdt]
    have h₂ := AbelCoords104.vanishes_of_isAlgebraic_adjoin (d-e) (by simpa using h₁) hX
    change D x - D t * s = 0 at h₂
    exact (sub_eq_zero.mp h₂).trans (mul_comm ..)
  have hne : s ≠ 0 := by
    obtain ⟨D, hD⟩ := AbelCoords104.exists_derivation (algebraicIndependent_iff_transcendental.mpr hx)
      (fun _ ↦ (1:E))
    have hone : D x = 1 := hD 0
    intro hs
    simpa [hs,hone] using heval D
  let C := algebraicClosure k⟮t⟯ E
  have hu : U ≤ C.restrictScalars k := by
    rw [adjoin_le_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨C.algebraMap_mem (AdjoinSimple.gen k t), mem_algebraicClosure_iff.mpr hxt⟩
  exact ⟨s,(δ X).property, mem_algebraicClosure_iff.mp (hu (δ X).property), hne, heval⟩


/-- A separated, everywhere nonzero differential relation on a finite tuple of
coordinates. Algebraic coefficients suffice; rationality is not claimed. -/
def Separated (k : Type*) [Field k] {E ι : Type*} [Field E] [Algebra k E] [Fintype ι]
    (x : ι → E) : Prop :=
  ∃ b : ι → E, (∀ i, IsAlgebraic k⟮x i⟯ (b i)) ∧ (∀ i, b i ≠ 0) ∧
    ∀ D : Derivation k E E, ∑ i, b i * D (x i) = 0

variable {ι L : Type*} [Fintype ι] [Field L] [Algebra k L]

/-- Coordinates may be changed on all slots independently. -/
theorem Separated.change {x t : ι → E} (h : Separated k x) (hx : ∀ i, Transcendental k (x i))
    (hxt : ∀ i, IsAlgebraic k⟮t i⟯ (x i)) : Separated k t := by
  obtain ⟨b, hb, hn, hrel⟩ := h
  choose s _ hs hsn hd using fun i ↦ exists_slope (hx i) (hxt i)
  refine ⟨fun i ↦ b i * s i, fun i ↦ (isAlgebraic_coord_trans (hxt i) (hb i)).mul (hs i),
    fun i ↦ mul_ne_zero (hn i) (hsn i), fun D ↦ ?_⟩
  simpa only [hd _ D, mul_assoc] using hrel D

omit [CharZero k] in
/-- Change of ambient field does not require an algebraic extension and does not require
any derivation to preserve the image subfield. -/
theorem Separated.map {x : ι → E} (h : Separated k x) (φ : E →ₐ[k] L) :
    Separated k (φ ∘ x) := by
  obtain ⟨b, hb, hn, hrel⟩ := h
  exact ⟨φ ∘ b, fun i ↦ (isAlgebraic_coord_map_iff φ _ _).mpr (hb i),
    fun i ↦ (map_ne_zero φ).mpr (hn i), sum_derivation_map φ Finset.univ b x hrel⟩

omit [CharZero k] in
/-- Put a form found on some algebraic extension of `F` back in the original
algebraically closed realization. Only the coordinates, not the coefficients, need
have been defined in `F`. This does not embed the large realization *into* a closure. -/
theorem Separated.of_alg_extension {F : Type*} [Field F] [Algebra k F] [Algebra F E]
    [IsScalarTower k F E] [Algebra F L] [IsScalarTower k F L] [Algebra.IsAlgebraic F E]
    [IsAlgClosed L] {x : ι → F} (h : Separated k (algebraMap F E ∘ x)) :
    Separated k (algebraMap F L ∘ x) := by
  let f : E →ₐ[F] L := IsAlgClosed.lift
  have eq : (f.restrictScalars k) ∘ (algebraMap F E ∘ x) = algebraMap F L ∘ x := by
    funext i
    exact f.commutes (x i)
  rw [← eq]
  exact h.map (f.restrictScalars k)

omit [CharZero k] in
/-- The actual signed-three-term format of the finite-extension separation theorem.
The third slot in the sum has coefficient `-g`. -/
theorem separated_three {u v z a b g : E} (ha : a ≠ 0) (hb : b ≠ 0) (hg : g ≠ 0)
    (hua : IsAlgebraic k⟮u⟯ a) (hvb : IsAlgebraic k⟮v⟯ b) (hzg : IsAlgebraic k⟮z⟯ g)
    (hD : ∀ D : Derivation k E E, a * D u + b * D v = g * D z) :
    Separated k ![u,v,z] := by
  refine ⟨![a,b,-g], ?_, ?_, fun D ↦ ?_⟩
  · intro i; fin_cases i
    · exact hua
    · exact hvb
    · exact hzg.neg
  · intro i; fin_cases i
    · exact ha
    · exact hb
    · exact neg_ne_zero.mpr hg
  · rw [Fin.sum_univ_three]
    change a * D u + b * D v + -g * D z = 0
    rw [hD D]; ring

end Erdos104.UnaryChange19
