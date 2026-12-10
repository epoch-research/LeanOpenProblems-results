import Submission.Proof.PacketPlaneChart

/-! # Every scalar sheet with the remaining parameters generic
The unary residue embedding is arbitrary. The unused right parameters can
retain their original independent numerical values. This avoids both a
smooth-pullback assumption and an irreducible-fiber assumption. -/
namespace Audit104.PacketPlane
noncomputable section
open IntermediateField ChordDivisor Set
variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
variable {P Q : IntermediateField k Ω}

/-- A realization on the complete left and right fields, not just their
one-variable subfields. The residue right map and the Laurent map differ. -/
structure Fiber (t : Q) (j : curveField k t →ₐ[k] P) where
  b : Q →ₐ[k] Ω
  prescribed : ∀ u : curveField k t, b u = (j u : Ω)
  apart : ∀ v : Q, Transcendental (curveField k t) v → Transcendental P (b v)
  horizontal : ∀ d : Derivation k P P, (∀ u, d (j u) = 0) → ∃ D : Derivation k Ω Ω,
    (∀ x : P, D (x:Ω) = d x) ∧ ∀ y, D (b y) = 0
  chart : Chart P Q P.val b t

private theorem extend_residue {U L : Type*} [Field U] [Field L] [Algebra k U] [Algebra k L]
    [Algebra U L] [IsScalarTower k U L] [IsAlgClosed U] [CharZero U] [IsAlgClosed Ω]
    (j : U →ₐ[k] P) {ι : Type*} {v : ι → L} (hv : IsTranscendenceBasis U v)
    {w : ι → Ω} (free : AlgebraicIndependent P w) :
    ∃ b : L →ₐ[k] Ω, b ∘ v = w ∧ (∀ u, b (algebraMap U L u) = (j u : Ω)) ∧
      ∀ z : L, Transcendental U z → Transcendental P (b z) := by
  let _ : Algebra U P := j.toRingHom.toAlgebra
  let _ : Algebra U Ω := (P.val.comp j).toRingHom.toAlgebra
  have : IsScalarTower U P Ω := .of_algebraMap_eq' rfl
  have : IsScalarTower k U Ω := .of_algebraMap_eq fun a ↦ by change _ = P.val (j _); rw [j.commutes,P.val.commutes]
  obtain ⟨g,hg⟩ := embed_basis (k := U) hv (free.restrictScalars (algebraMap U P).injective)
  have bg : g ∘ v = w := funext hg
  refine ⟨g.restrictScalars k,bg,g.commutes,?_⟩
  intro z hz
  have h := alg_free_of_linear (A := P) (j := g) (algebraicIndependent_unique_type_iff (x := fun _ : Unit ↦ z) |>.mpr hz)
    (fun hw ↦ linear_free hv g (bg ▸ free) hw)
  exact h.transcendental ()

variable [IsAlgClosed k] [CharZero k] [IsAlgClosed Ω] [IsAlgClosed Q]

theorem fiber {t : Q} (ht : Transcendental k t) (ind : PairFree P Q)
    (j : curveField k t →ₐ[k] P) : Nonempty (Fiber t j) := by
  let U := curveField k t
  have : IsAlgClosed U := curveField_closed t
  have := Algebra.charZero_of_charZero k U
  have := Algebra.charZero_of_charZero k P
  have := Algebra.charZero_of_charZero k Q
  obtain ⟨ι,v,hv⟩ := exists_isTranscendenceBasis' U Q
  have hb : IsTranscendenceBasis k (fun o : Option ι ↦ o.elim t v) :=
    (isTranscendenceBasis_equiv' (Equiv.optionEquivSumPUnit ι)
      (f := Sum.elim v (algebraMap U Q ∘ (fun _ : Unit ↦ clock k t)))
      (g := fun o : Option ι ↦ o.elim t v) (funext fun o ↦ by cases o <;> rfl)).2
      ((clock_parameter ht).sumElim_comp hv)
  have free := PairFree.indep P Q ind (hv.1.restrictScalars (algebraMap k U).injective)
  obtain ⟨b,bg,Ueq,apart⟩ := extend_residue j hv free
  have free' : AlgebraicIndependent P (b ∘ v) := bg ▸ free
  obtain ⟨S⟩ := stacked_chart hb ind P.val b free'
  refine ⟨⟨b,Ueq,apart,?_,S⟩⟩
  intro d dj
  obtain ⟨D,hD,hvD⟩ := extend_killing_family (E := Ω) d free'
  refine ⟨D,hD,SliceLine.stationary_of_parameters _ hb b (AlgHom.id k Ω) D ?_⟩
  intro o; cases o with
  | none => change D (b t) = 0; rw [show b t = (j (clock k t) : Ω) from Ueq (clock k t)]; exact (hD _).trans (by rw [dj,map_zero])
  | some i => exact hvD i

end
end Audit104.PacketPlane
