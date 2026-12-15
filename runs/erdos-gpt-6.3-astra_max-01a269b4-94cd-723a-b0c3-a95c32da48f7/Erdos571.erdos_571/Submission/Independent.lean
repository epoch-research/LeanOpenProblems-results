import Mathlib

/-!
# Selecting algebraically independent scalars

We use the algebraic matroid in a field extension. Its closure of a finite
set is countable if the ground field is countable. A useful consequence:
from uncountably many distinct vectors we may select an arbitrary finite
number, gaining at least one independent coordinate with each vector.
-/

namespace Erdos571.Generic
open Finset Function AlgebraicIndependent
open scoped Classical
noncomputable section

abbrev Labels := Set ℕ

theorem labels_uncountable : ¬Countable Labels := by
  intro hc
  obtain ⟨f,hf⟩ := exists_surjective_nat Labels
  exact cantor_surjective f hf

variable {K E : Type} [Field K] [Field E] [Algebra K E]

/-- A set of algebraically independent elements cannot be recovered from fewer
scalars by field operations. -/
theorem no_compression {I : Type} [Fintype I] (g : I → E) {u : Finset E}
    (hu : (matroid K E).Indep ↑u)
    (h : ∀ x ∈ u, x ∈ IntermediateField.adjoin K (Set.range g)) :
    #u ≤ Fintype.card I := by
  have hc : (u : Set E) ⊆ (matroid K E).closure (Set.range g) := by
    rw [matroid_closure_eq]
    intro x hx
    apply (Subalgebra.mem_algebraicClosure ..).mpr
    obtain ⟨a,ha,b,hb,rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp (h x hx)
    rw [div_eq_mul_inv]
    exact (isAlgebraic_algebraMap (A := E) (⟨a,ha⟩ : Algebra.adjoin K (Set.range g))).mul
      (isAlgebraic_algebraMap (A := E) (⟨b,hb⟩ : Algebra.adjoin K (Set.range g))).inv
  have he := hu.encard_le_eRk_of_subset hc
  rw [Matroid.eRk_closure_eq] at he
  have hr : (Set.range g).encard ≤ (Fintype.card I : ℕ∞) := by
    rw [← Set.image_univ]
    simpa only [Set.encard_univ,ENat.card_eq_coe_fintype_card] using
      Set.encard_image_le g Set.univ
  have hle := he.trans (((matroid K E).eRk_le_encard _).trans hr)
  rwa [Set.encard_coe_eq_coe_finsetCard,ENat.natCast_le_natCast] at hle

variable [Countable K]

lemma countable_adjoin (K : Type) [Field K] [Countable K] [Algebra K E] (s : Finset E) :
    Countable ↥(Algebra.adjoin K (s : Set E)) := by
  have poly : Countable (MvPolynomial (↥s) K) := Cardinal.mk_le_aleph0_iff.mp
    (MvPolynomial.cardinalMk_le_max.trans (max_le
      (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
  have hr := (Set.countable_range (MvPolynomial.aeval (R := K) (Subtype.val : s → E)))
  rw [← AlgHom.coe_range,← Algebra.adjoin_range_eq_range_aeval,Subtype.range_coe] at hr
  exact hr.to_subtype

lemma countable_closure (K : Type) [Field K] [Countable K] [Algebra K E] (s : Finset E) :
    ((matroid K E).closure ↑s).Countable := by
  rw [matroid_closure_eq]
  have := countable_adjoin K s
  exact (Algebraic.countable (Algebra.adjoin K (s : Set E)) E).mono fun x hx =>
    (Subalgebra.mem_algebraicClosure ..).mp hx

variable {D : Type} [Fintype D] {X : Labels → D → E}

omit [Field E] in
lemma fresh (hX : Injective X) (u : Finset Labels) (s : Set E) (hs : s.Countable) :
    ∃ i ∉ u, ∃ d, X i d ∉ s := by
  by_contra! h
  let t := s ∪ Set.range (fun z : (↥u × D) => X z.1.val z.2)
  have ht : Countable t := (hs.union (Set.countable_range _)).to_subtype
  have hmem (i : Labels) (d : D) : X i d ∈ t := by
    by_cases hi : i ∈ u
    · exact .inr ⟨(⟨i,hi⟩,d),rfl⟩
    · exact .inl (h i hi d)
  let f (i : Labels) (d : D) : t := ⟨X i d, hmem i d⟩
  have hinj : Injective f := fun _ _ e => hX (funext fun d => congrArg Subtype.val (congrFun e d))
  exact labels_uncountable hinj.countable

/-- Each selected vector supplies a new transcendental over what was selected
previously. -/
theorem gain {s : Finset E} (hs : (matroid K E).Indep ↑s) (hX : Injective X) (n : ℕ) :
    ∃ u : Finset Labels, ∃ t : Finset E, #u = n ∧ #t = #s+n ∧ (matroid K E).Indep ↑t ∧
      ∀ x ∈ t, x ∈ s ∨ ∃ i ∈ u, ∃ d, x = X i d := by
  induction n with
  | zero => exact ⟨∅,s,rfl,rfl,hs,fun x h => .inl h⟩
  | succ n ih =>
    obtain ⟨u,t,hu,ht,hi,hts⟩ := ih
    obtain ⟨l,hl,d,hd⟩ := fresh hX u _ (countable_closure K t)
    have hn : X l d ∉ t := fun h => hd ((matroid K E).mem_closure_of_mem
      (show X l d ∈ (t : Set E) from h) (by rw [matroid_e]; exact Set.subset_univ _))
    refine ⟨insert l u,insert (X l d) t,by rw [card_insert_of_notMem hl,hu],
      by rw [card_insert_of_notMem hn,ht,add_assoc],?_,?_⟩
    · rw [coe_insert]
      exact hi.insert_indep_iff.mpr (.inl ⟨by rw [matroid_e]; trivial,hd⟩)
    · intro x hx
      rcases mem_insert.mp hx with rfl|h
      · exact .inr ⟨l,mem_insert_self ..,d,rfl⟩
      rcases hts x h with h|⟨i,hi,e⟩
      · exact .inl h
      · exact .inr ⟨i,mem_insert_of_mem hi,e⟩

/-- Draw a finite family of independent parameters from any uncountable set
of values. -/
theorem generic_params (K : Type) [Field K] [Countable K] [Algebra K E]
    (I : Type) [Fintype I] {f : Labels → E} (hf : Injective f) :
    ∃ g : I → Labels, ∃ s : Finset E, #s = Fintype.card I ∧ (matroid K E).Indep ↑s ∧
      ∀ x ∈ s, ∃ i, x = f (g i) := by
  let X (l : Labels) (_ : Unit) := f l
  have hx : Injective X := fun _ _ h => hf (congrFun h ())
  obtain ⟨u,s,hu,hs,hi,hmem⟩ := gain (s := ∅)
    (K := K) (by rw [coe_empty]; exact Matroid.empty_indep _) hx (Fintype.card I)
  let e : I ≃ u := Fintype.equivOfCardEq (by rw [Fintype.card_coe,hu])
  refine ⟨fun i => (e i).val,s,by simpa using hs,hi,?_⟩
  intro x hx
  obtain h|⟨l,hl,d,h⟩ := hmem x hx
  · exact (notMem_empty _ h).elim
  · obtain ⟨i,he⟩ := e.surjective ⟨l,hl⟩
    exact ⟨i,by dsimp only; rw [he]; exact h⟩

end
end Erdos571.Generic
