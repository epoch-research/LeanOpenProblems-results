import Submission.Proof.ChordDivisor
import Mathlib.FieldTheory.LinearDisjoint

/-! # Independence of the two complete marginal fields
A transcendence basis of a marginal can be replaced *after* the pair test.
In particular no pre-selected isotropic scalar has to belong to the tested basis. -/
namespace Audit104.PacketPlane
noncomputable section
open IntermediateField Module Set
open scoped TensorProduct
variable {k A B E : Type*} [Field k] [Field A] [Field B] [Field E]
  [Algebra k A] [Algebra k B] [Algebra k E]

/-- Extend a coefficient derivation with an entire independent family stationary. -/
theorem extend_killing_family [CharZero A] [Algebra A E] [IsScalarTower k A E]
    (D : Derivation k A A) {ι : Type*} {v : ι → E} (hv : AlgebraicIndependent A v) :
    ∃ d : Derivation k E E, (∀ c : A, d (algebraMap A E c) = algebraMap A E (D c)) ∧
      ∀ i, d (v i) = 0 := by
  obtain ⟨s,hs,hb⟩ := exists_isTranscendenceBasis_superset hv.to_subtype_range
  obtain ⟨d,hd,hv'⟩ := JetDeform.extend_killing_basis D ((↑) : s → E) hb
  exact ⟨d,hd,fun i ↦ hv' ⟨v i,hs ⟨i,rfl⟩⟩⟩
variable [IsAlgClosed k] [CharZero k] [Algebra A E] [IsScalarTower k A E]

theorem independent_fin {ι : Type*} {v₀ : ι → B} (ht : IsTranscendenceBasis k v₀) (j : B →ₐ[k] E)
    (hind : AlgebraicIndependent A (j ∘ v₀)) {n : ℕ} (v : Fin n → B) (hv : LinearIndependent k v) :
    LinearIndependent A (j ∘ v) := by
  classical
  have := Algebra.charZero_of_charZero k A
  have := Algebra.charZero_of_charZero k B
  induction n with
  | zero => exact linearIndependent_empty_type
  | succ n ih =>
    obtain ⟨htail,h0⟩ := linearIndependent_finSucc.mp hv
    have hi := ih (Fin.tail v) htail
    refine linearIndependent_finSucc.mpr ⟨hi, fun hmem ↦ h0 ?_⟩
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hmem
    have hc' : ∑ i, algebraMap A E (c i) * j (v i.succ) = j (v 0) := by
      simpa only [Algebra.smul_def, Fin.tail, Function.comp_apply] using hc
    have hconst (i : Fin n) : IsAlgebraic k (c i) := by
      by_contra hn
      obtain ⟨d,hd⟩ := Nonstationary.exists_derivation_one hn
      obtain ⟨D,hD,hDt⟩ := extend_killing_family d hind
      have hB := SliceLine.stationary_of_parameters _ ht j (AlgHom.id k E) D hDt
      have hz := congrArg D hc'
      simp only [map_sum, D.leibniz, smul_eq_mul, hD, hB, mul_zero, zero_add] at hz
      have hz' : ∑ l, (d (c l)) • (j ∘ Fin.tail v) l = 0 := by
        simpa only [Algebra.smul_def, Function.comp_apply, Fin.tail, mul_comm] using hz
      have he := Fintype.linearIndependent_iff.mp hi _ hz' i
      exact one_ne_zero (hd.symm.trans he)
    have hbot := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure k A)
    have hc'' (i : Fin n) : ∃ r : k, algebraMap k A r = c i :=
      IntermediateField.mem_bot.mp (hbot ▸ mem_algebraicClosure_iff.mpr (hconst i))
    choose r hr using hc''
    apply (Submodule.mem_span_range_iff_exists_fun _).mpr
    refine ⟨r, j.injective ?_⟩
    change j (∑ i, r i • v i.succ) = j (v 0)
    simpa only [← hr, ← IsScalarTower.algebraMap_apply, map_sum, map_smul,
      Algebra.smul_def, map_mul, j.commutes] using hc'

theorem linear_free {ι : Type*} {v : ι → B} (hv : IsTranscendenceBasis k v) (j : B →ₐ[k] E)
    (free : AlgebraicIndependent A (j ∘ v)) {ι' : Type*} {w : ι' → B} (hw : LinearIndependent k w) :
    LinearIndependent A (j ∘ w) := by
  classical
  apply linearIndependent_iff_finset_linearIndependent.mpr
  intro s
  let e := (Fintype.equivFin s).symm
  apply (linearIndependent_equiv e).mp
  exact independent_fin hv j free (w ∘ Subtype.val ∘ e) (hw.comp _ (Subtype.val_injective.comp e.injective))

theorem tensor_free {ι : Type*} {v : ι → B} (hv : IsTranscendenceBasis k v) (j : B →ₐ[k] E)
    (free : AlgebraicIndependent A (j ∘ v)) : Function.Injective
    (Algebra.TensorProduct.lift (IsScalarTower.toAlgHom k A E) j (fun _ _ ↦ .all ..)) := by
  classical
  let l := Algebra.TensorProduct.lift (Algebra.ofId A E) j (fun _ _ ↦ .all ..)
  let b := Module.Free.chooseBasis k B
  change Function.Injective l.toLinearMap
  apply LinearMap.injective_of_linearIndependent (b.baseChange A).span_eq
  have he : l ∘ (b.baseChange A) = j ∘ b := by ext i; simp [l]
  change LinearIndependent A (l ∘ (b.baseChange A)); rw [he]
  exact linear_free hv j free b.linearIndependent

variable {Ω : Type*} [Field Ω] [Algebra k Ω] (P Q : IntermediateField k Ω)

/-- Input for the symbolic tests: ordinary independence of fields, not joint
independence of all three marginals. -/
abbrev PairFree := P.LinearDisjoint Q

theorem pairFree_of_basis {ι : Type*} {v : ι → Q} (hv : IsTranscendenceBasis k v)
    (free : AlgebraicIndependent P (Q.val ∘ v)) : PairFree P Q :=
  IntermediateField.LinearDisjoint.of_basis_right (Module.Free.chooseBasis k Q)
    (linear_free hv Q.val free (Module.Free.chooseBasis k Q).linearIndependent)

omit [IsAlgClosed k] [CharZero k] in
theorem PairFree.separate (h : PairFree P Q) : ChordDivisor.Separate P Q :=
  Subalgebra.linearDisjoint_iff_injective.mp (IntermediateField.linearDisjoint_iff'.mp h)

omit [IsAlgClosed k] [CharZero k] [Algebra k A] [IsScalarTower k A E] in
/-- Testing monomials converts linear disjointness back to free choice of
*any* independent readings on the moving side. -/
theorem alg_free_of_linear {ι : Type*} {j : B →ₐ[k] E} {v : ι → B}
    (hv : AlgebraicIndependent k v)
    (free : ∀ {w : (ι →₀ ℕ) → B}, LinearIndependent k w → LinearIndependent A (j ∘ w)) :
    AlgebraicIndependent A (j ∘ v) := by
  classical
  let bk := MvPolynomial.basisMonomials ι k
  let ba := MvPolynomial.basisMonomials ι A
  have h := free (bk.linearIndependent.map' (MvPolynomial.aeval v).toLinearMap
    (LinearMap.ker_eq_bot.mpr hv))
  change Function.Injective (MvPolynomial.aeval (R := A) (j ∘ v)).toLinearMap
  apply LinearMap.injective_of_linearIndependent ba.span_eq
  have e : (MvPolynomial.aeval (R := A) (j ∘ v)).toLinearMap ∘ ba = j ∘ (MvPolynomial.aeval v).toLinearMap ∘ bk := by
    funext m
    simp [bk,ba,MvPolynomial.coe_basisMonomials,MvPolynomial.aeval_monomial,Finsupp.prod,Function.comp_def]
  rw [e]; exact h

omit [IsAlgClosed k] [CharZero k] in
theorem PairFree.indep (h : PairFree P Q) {ι : Type*} {v : ι → Q}
    (hi : AlgebraicIndependent k v) : AlgebraicIndependent P (Q.val ∘ v) :=
  alg_free_of_linear hi h.linearIndependent_right

omit [IsAlgClosed k] [CharZero k] in
/-- Assign all independent parameters before extending to all algebraic entries. -/
theorem embed_basis [IsAlgClosed E] {ι : Type*} {v : ι → B} {w : ι → E}
    (hv : IsTranscendenceBasis k v) (hw : AlgebraicIndependent k w) :
    ∃ b : B →ₐ[k] E, ∀ i, b (v i) = w i := by
  let e := hv.1.aevalEquivField.symm.trans hw.aevalEquivField
  let g := (adjoin k (range w)).val.comp e.toAlgHom
  have := hv.isAlgebraic_field
  obtain ⟨b,hb⟩ := (IsAlgClosed.surjective_domRestrict_of_isAlgebraic (E := B)) g
  let X (i : ι) := algebraMap (MvPolynomial ι k) (FractionRing (MvPolynomial ι k)) (MvPolynomial.X i)
  have valX (i : ι) : (hv.1.aevalEquivField (X i) : B) = v i := by simp [X]
  refine ⟨b,fun i ↦ ?_⟩
  have he := AlgHom.congr_fun hb (hv.1.aevalEquivField (X i))
  change b (hv.1.aevalEquivField (X i)) = (hw.aevalEquivField (hv.1.aevalEquivField.symm _) : E) at he
  simpa [valX,X] using he

end
end Audit104.PacketPlane
