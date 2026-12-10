import Mathlib.ModelTheory.Satisfiability
import Mathlib.ModelTheory.Algebra.Field.CharP
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

namespace TuranLower.ModelTheory

open FirstOrder FirstOrder.Language

universe v w

/-- Compactness with an indexed set of sentences, allowing finite models in any universe. -/
theorem compactness_indexed {L : Language.{0, 0}} {ι : Type} (T : L.Theory)
    (φ : ι → L.Sentence)
    (h : ∀ a : Finset ι, (T ∪ φ '' (a : Set ι)).IsSatisfiable) :
    (T ∪ Set.range φ).IsSatisfiable := by
  classical
  rw [Theory.isSatisfiable_iff_isFinitelySatisfiable]
  intro t ht
  have hh : ∀ q ∈ t, ∃ a : Finset ι, q ∈ T ∪ φ '' (a : Set ι) := by
    intro q hq
    rcases ht hq with hq | ⟨i, rfl⟩
    · exact ⟨∅, Or.inl hq⟩
    · exact ⟨{i}, Or.inr ⟨i, by simp, rfl⟩⟩
  choose a ha using hh
  let b := t.biUnion fun q => if hq : q ∈ t then a q hq else ∅
  apply (h b).mono
  intro q hq
  rcases ha q hq with hq' | ⟨i, hi, he⟩
  · exact Or.inl hq'
  · refine Or.inr ⟨i, ?_, he⟩
    change i ∈ b
    dsimp only [b]
    apply Finset.mem_biUnion.mpr
    refine ⟨q, hq, ?_⟩
    split_ifs with hq
    · exact hi
    · contradiction

/-- A finite-realization criterion for a set of formulas, over a fixed theory.
The resulting model and its variable assignment live in the smallest universe. -/
theorem compactness_formulas {L : Language.{0, 0}} {α ι : Type} (T : L.Theory)
    (φ : ι → L.Formula α)
    (h : ∀ a : Finset ι, ∃ (K : Type v) (_ : L.Structure K) (_ : Nonempty K),
      K ⊨ T ∧ ∃ x : α → K, ∀ i ∈ a, (φ i).Realize x) :
    ∃ (K : Type) (_ : L.Structure K) (_ : Nonempty K),
      K ⊨ T ∧ ∃ x : α → K, ∀ i, (φ i).Realize x := by
  classical
  let T' := (L.lhomWithConstants α).onTheory T
  have hs : (T' ∪ Set.range (fun i => Formula.equivSentence (φ i))).IsSatisfiable := by
    apply compactness_indexed
    intro a
    obtain ⟨K, str, ne, hK, x, hx⟩ := h a
    letI := str
    letI := ne
    letI := hK
    letI := constantsOn.structure x
    haveI : K ⊨ T' ∪ (fun i => Formula.equivSentence (φ i)) '' (a : Set ι) := by
      apply Theory.model_union_iff.mpr
      refine ⟨(LHom.onTheory_model (L.lhomWithConstants α) T).mpr hK, ?_⟩
      rw [Theory.model_iff]
      rintro _ ⟨i, hi, rfl⟩
      apply (Formula.realize_equivSentence K (φ i)).mpr
      exact hx i hi
    exact Theory.Model.isSatisfiable K
  obtain ⟨N⟩ := hs
  letI : L.Structure N := (L.lhomWithConstants α).reduct N
  haveI : N ⊨ T' := N.is_model.mono Set.subset_union_left
  have hN : N ⊨ T := (LHom.onTheory_model (L.lhomWithConstants α) T).mp inferInstance
  refine ⟨N, inferInstance, inferInstance, hN, (fun a => (L.con a : N)), ?_⟩
  intro i
  apply (Formula.realize_equivSentence N (φ i)).mp
  exact Theory.realize_sentence_of_mem
    (T' ∪ Set.range (fun i => Formula.equivSentence (φ i))) (Or.inr ⟨i, rfl⟩)

/-- A characteristic-two version, exposing the ordinary field structure. -/
theorem compactness_charTwo {α ι : Type} (φ : ι → Language.ring.Formula α)
    (h : ∀ a : Finset ι, ∃ (K : Type v) (_ : Field K) (_ : Ring.CompatibleRing K)
      (_ : CharP K 2), ∃ x : α → K, ∀ i ∈ a, (φ i).Realize x) :
    ∃ (K : Type) (_ : Field K) (_ : Ring.CompatibleRing K) (_ : CharP K 2),
      ∃ x : α → K, ∀ i, (φ i).Realize x := by
  have hh : ∀ a : Finset ι, ∃ (K : Type v) (_ : Language.ring.Structure K) (_ : Nonempty K),
      K ⊨ Theory.fieldOfChar 2 ∧ ∃ x : α → K, ∀ i ∈ a, (φ i).Realize x := by
    intro a
    obtain ⟨K, f, c, p, x, hx⟩ := h a
    letI := f
    letI := c
    letI := p
    exact ⟨K, inferInstance, inferInstance, inferInstance, x, hx⟩
  obtain ⟨K, str, ne, hK, x, hx⟩ := compactness_formulas (Theory.fieldOfChar 2) φ hh
  letI := str
  letI := ne
  letI := hK
  haveI : K ⊨ Theory.field := hK.mono Set.subset_union_left
  letI := Field.fieldOfModelField K
  letI := Field.compatibleRingOfModelField K
  letI := Field.charP_of_model_fieldOfChar 2 K
  exact ⟨K, inferInstance, inferInstance, inferInstance, x, hx⟩

end TuranLower.ModelTheory
