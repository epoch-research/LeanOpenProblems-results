import Mathlib

namespace Erdos571.Flower

open Function Set AlgebraicIndependent
variable {R K : Type} [Field R] [Field K] [Algebra R K]

lemma independent_le_generators {I J : Type} [Fintype I] [Fintype J]
    (u : I → K) (v : J → K) (hi : AlgebraicIndependent R u)
    (hmem : ∀ i, u i ∈ IntermediateField.adjoin R (range v)) : Fintype.card I ≤ Fintype.card J := by
  let M := matroid R K
  have hi' : M.Indep (range u) := matroid_indep_iff.mpr hi.to_subtype_range
  have hcl : range u ⊆ M.closure (range v) := by
    rintro _ ⟨i,rfl⟩
    rw [show M.closure (range v) = _ from matroid_closure_eq (R := R) (A := K)]
    rw [SetLike.mem_coe, Subalgebra.mem_algebraicClosure, ← IntermediateField.isAlgebraic_adjoin_iff]
    exact isAlgebraic_algebraMap (A := K) (⟨_, hmem i⟩ : IntermediateField.adjoin R (range v))
  have H := M.eRk_mono hcl
  rw [M.eRk_closure_eq, hi'.eRk_eq_encard] at H
  have Hr : (range v).encard ≤ ENat.card J := by simpa using encard_image_le v (univ : Set J)
  simpa using ((hi.injective.encard_range.trans H).trans (M.eRk_le_encard _)).trans Hr

lemma countable_adjoin (R) [Field R] [Algebra R K] [Countable R]
    {I : Type} [Countable I] (u : I → K) : Countable (Algebra.adjoin R (range u)) := by
  rw [Algebra.adjoin_range_eq_range_aeval]
  let : Countable (MvPolynomial I R) := (AddMonoidAlgebra.coeffEquiv (R := R) (M := I →₀ ℕ)).injective.countable
  exact (MvPolynomial.aeval (R := R) u).rangeRestrict_surjective.countable

lemma exists_independent_choice [Countable R] {I A P : Type} [Fintype I] [Finite A] [Uncountable P]
    (u : I → K) (hu : AlgebraicIndependent R u) (x : P → A → K) (hx : Injective x)
    (k : ℕ) : ∃ p : Fin k → P, ∃ c : Fin k → A, Injective p ∧
    AlgebraicIndependent R (Sum.elim u fun i ↦ x (p i) (c i)) := by
  classical
  induction k with
  | zero =>
    refine ⟨Fin.elim0, Fin.elim0, isEmptyElim, ?_⟩
    let e := Equiv.sumEmpty I (Fin 0)
    convert hu.comp (fun z ↦ e z) e.injective using 1
    ext (i|i)
    · rfl
    · exact i.elim0
  | succ k ih =>
    obtain ⟨p, c, hp, h⟩ := ih
    let v := Sum.elim u (fun i : Fin k ↦ x (p i) (c i))
    let S := Algebra.adjoin R (range v)
    let : Countable S := countable_adjoin R v
    let D := {z : K | IsAlgebraic S z} ∪ range (fun z : Fin k × A ↦ x (p z.1) z.2)
    have hd : D.Countable := (Algebraic.countable S K).union (countable_range _)
    let : Countable D := hd
    have H : ∃ t a, x t a ∉ D := by
      by_contra! hall
      have f : Injective (fun t : P ↦ fun a : A ↦ (⟨x t a, hall t a⟩ : D)) := by
        intro a b hab
        exact hx <| funext fun i ↦ congrArg Subtype.val <| congrFun hab i
      exact not_countable (α := P) f.countable
    obtain ⟨t, a, hta⟩ := H
    have ht : t ∉ range p := by
      rintro ⟨i, rfl⟩
      exact hta (.inr ⟨(i,a), rfl⟩)
    refine ⟨Fin.cons t p, Fin.cons a c, ?_, ?_⟩
    · exact Fin.cons_injective_iff.mpr ⟨ht,hp⟩
    have hpre : AlgebraicIndependent R (fun j : Option (I ⊕ Fin k) ↦ j.elim (x t a) v) :=
      (h.option_iff_transcendental _).2 fun h' ↦ hta (.inl h')
    let g : I ⊕ Fin (k+1) → Option (I ⊕ Fin k) := Sum.elim (some ∘ Sum.inl)
      (Fin.cases none (some ∘ Sum.inr))
    have hg : Injective g := by
      intro i j h
      rcases i with i|i <;> rcases j with j|j
      · simpa [g] using h
      · cases j using Fin.cases <;> simp [g] at h
      · cases i using Fin.cases <;> simp [g] at h
      · cases i using Fin.cases <;> cases j using Fin.cases <;> simp_all [g]
    convert hpre.comp g hg using 1
    ext i
    rcases i with i|i
    · rfl
    · cases i using Fin.cases <;> simp [g,v, Function.comp_def]

lemma exists_independent_family (R K : Type) [Field R] [Countable R] [Field K] [Algebra R K] [Uncountable K]
    (I : Type) [Fintype I] : ∃ u : I → K, AlgebraicIndependent R u := by
  classical
  let z : Fin 0 → K := Fin.elim0
  have hz : AlgebraicIndependent R z := algebraicIndependent_empty_type_iff.mpr (algebraMap R K).injective
  have hid : Injective (fun t : K ↦ fun _ : Unit ↦ t) := fun _ _ h ↦ congrFun h ()
  obtain ⟨u,_,_,hu⟩ := exists_independent_choice z hz _ hid (Fintype.card I)
  let e := Fintype.equivFin I
  exact ⟨u ∘ e, hu.comp (Sum.inr ∘ e) (Sum.inr_injective.comp e.injective)⟩

end Erdos571.Flower
