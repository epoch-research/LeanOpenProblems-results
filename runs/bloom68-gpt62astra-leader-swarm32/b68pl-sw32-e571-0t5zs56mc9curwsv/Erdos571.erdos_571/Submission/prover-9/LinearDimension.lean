import FormalConjecturesUtil
/-! Counting field parameters subject to independent linear constraints. -/
noncomputable section
namespace Erdos571.Lower
open Function Set Module
open scoped BigOperators IntermediateField.algebraAdjoinAdjoin

theorem card_indep_le_of_mem_adjoin {F K ι κ : Type*} [Field F] [Field K] [Algebra F K]
    [Fintype ι] [Fintype κ] (v : κ → K) (u : ι → K) (hu : AlgebraicIndependent F u)
    (huv : ∀ i, u i ∈ IntermediateField.adjoin F (range v)) :
    Fintype.card ι ≤ Fintype.card κ := by
  let m := AlgebraicIndependent.matroid F K
  have hI : m.Indep (range u) := AlgebraicIndependent.matroid_indep_iff.2 hu.to_subtype_range
  have hsub : range u ⊆ m.closure (range v) := by
    rintro _ ⟨i, rfl⟩
    rw [show m = _ from rfl, AlgebraicIndependent.matroid_closure_eq]
    apply (Subalgebra.mem_algebraicClosure _ K).2
    exact (Algebra.IsAlgebraic.isAlgebraic (R := Algebra.adjoin F (range v))
      (⟨u i, huv i⟩ : IntermediateField.adjoin F (range v))).algebraMap
  have h := calc
    ENat.card ι ≤ (range u).encard := hu.injective.encard_range
    _ ≤ m.eRk (m.closure (range v)) := hI.encard_le_eRk_of_subset hsub
    _ = m.eRk (range v) := m.eRk_closure_eq _
    _ ≤ (range v).encard := m.eRk_le_encard _
    _ ≤ ENat.card κ := by simpa using encard_image_le v (univ : Set κ)
  simpa using h
private theorem sumExtend_inl {F H ι : Type*} [Field F] [AddCommGroup H] [Module F H]
    {m : ι → H} (h : LinearIndependent F m) (i : ι) :
    Module.Basis.sumExtend h (.inl i) = m i := by
  rw [Module.Basis.sumExtend, Module.Basis.reindex_apply, Module.Basis.extend_apply_self]; rfl

theorem indep_count_le_of_linear_constraints
    {F K A B E V S : Type*} [Field F] [Field K] [Algebra F K]
    [Fintype A] [Fintype B] [Fintype E] [Fintype V] [Fintype S]
    (z : V → K) (c : (A × B) → K) (fresh : S → K)
    (hind : AlgebraicIndependent F (Sum.elim c fresh))
    (hfresh : ∀ s, fresh s ∈ IntermediateField.adjoin F (range z))
    (m : E → B → IntermediateField.adjoin F (range z))
    (hm : LinearIndependent (IntermediateField.adjoin F (range z)) m)
    (heq : ∀ i a, (∑ j, (m i j : K) * c (a,j)) ∈ IntermediateField.adjoin F (range z)) :
    Fintype.card S + Fintype.card A * Fintype.card E ≤ Fintype.card V := by
  classical
  let k := IntermediateField.adjoin F (range z)
  let β := Module.Basis.sumExtend hm
  let C := (Module.Basis.sumExtendIndex hm : Type _)
  let : Finite (E ⊕ C) := Module.Finite.finite_basis β
  let : Finite C := Finite.of_injective (Sum.inr : C → E ⊕ C) Sum.inr_injective
  let := Fintype.ofFinite C
  have hdim : Fintype.card E + Fintype.card C = Fintype.card B := by
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum] using
      (Module.finrank_eq_card_basis β).symm
  let L : A → (B → k) →ₗ[k] K := fun a =>
    { toFun := fun v => ∑ j, (v j : K) * c (a,j)
      map_add' := by intro x y; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by intro t x; simp [Algebra.smul_def, Finset.mul_sum, mul_assoc] }
  let w : V ⊕ A × C → K := Sum.elim z (fun p => L p.1 (β (.inr p.2)))
  let k' := IntermediateField.adjoin F (range w)
  have hkk' : k ≤ k' := IntermediateField.adjoin_le_iff.2 <| by
    rintro _ ⟨v, rfl⟩; exact IntermediateField.subset_adjoin _ _ ⟨.inl v, rfl⟩
  have hL (a : A) (t : E ⊕ C) : L a (β t) ∈ k' := by
    cases t with
    | inl i =>
      rw [show β (.inl i) = m i from sumExtend_inl hm i]
      exact hkk' (heq i a)
    | inr i => exact IntermediateField.subset_adjoin _ _ ⟨.inr (a,i), rfl⟩
  have hgen (a : A) (x : B → k) : L a x ∈ k' := by
    rw [← β.sum_repr x, map_sum]
    refine k'.sum_mem fun i _ => ?_
    rw [map_smul, Algebra.smul_def]
    exact k'.mul_mem (hkk' ((β.repr x i).2)) (hL a i)
  have h := card_indep_le_of_mem_adjoin w (Sum.elim c fresh) hind (by
    rintro (⟨a,b⟩|s)
    · change c (a,b) ∈ k'
      convert hgen a (Pi.single b 1) using 1
      simp [L, Pi.single_apply, apply_ite Subtype.val, ite_mul]
    · exact hkk' (hfresh s))
  simp only [Fintype.card_sum, Fintype.card_prod] at h
  rw [← hdim, Nat.mul_add] at h
  omega
end Erdos571.Lower
