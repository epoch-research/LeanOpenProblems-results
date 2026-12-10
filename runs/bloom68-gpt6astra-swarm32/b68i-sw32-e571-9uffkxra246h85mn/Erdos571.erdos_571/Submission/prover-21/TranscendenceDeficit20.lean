import FormalConjecturesUtil

/-! Independent linear coefficient relations give a transcendence-degree deficit. -/
open scoped BigOperators
open Algebra
namespace Erdos571Algebra

lemma trdeg_le_span_finrank {K L ι : Type*} [Field K] [Field L] [Algebra K L]
    [Fintype ι] (x : ι → L)
    [Algebra.IsAlgebraic (Algebra.adjoin K (Set.range x)) L] :
    Algebra.trdeg K L ≤ (Module.finrank K (Submodule.span K (Set.range x)) : Cardinal) := by
  classical
  obtain ⟨s, hs, hbase⟩ := exists_isTranscendenceBasis_subset (R := K) (Set.range x)
  have hsf : s.Finite := (Set.finite_range x).subset hs
  letI : Fintype s := hsf.fintype
  letI : FiniteDimensional K (Submodule.span K (Set.range x)) :=
    FiniteDimensional.span_of_finite K (Set.finite_range x)
  let y : s → Submodule.span K (Set.range x) := fun z =>
    ⟨z.val, Submodule.subset_span (hs z.property)⟩
  have hy : LinearIndependent K y := by
    apply LinearIndependent.of_comp (Submodule.subtype (Submodule.span K (Set.range x)))
    exact hbase.1.linearIndependent
  have hc := hy.fintype_card_le_finrank
  rw [← hbase.cardinalMk_eq_trdeg, Cardinal.mk_fintype]
  exact_mod_cast hc

lemma trdeg_add_card_le_of_linear_relations {K L ι J : Type*}
    [Field K] [Field L] [Algebra K L] [Fintype ι] [Fintype J]
    (x : ι → L) (r : J → (ι →₀ K)) (hr : LinearIndependent K r)
    (heq : ∀ j, Finsupp.linearCombination K x (r j) = 0)
    [Algebra.IsAlgebraic (Algebra.adjoin K (Set.range x)) L] :
    Algebra.trdeg K L + (Fintype.card J : Cardinal) ≤ (Fintype.card ι : Cardinal) := by
  classical
  let f := Finsupp.linearCombination K x
  let y : J → LinearMap.ker f := fun j => ⟨r j, heq j⟩
  have hy : LinearIndependent K y := by
    apply LinearIndependent.of_comp (Submodule.subtype (LinearMap.ker f))
    exact hr
  have hk := hy.fintype_card_le_finrank
  have hd := f.finrank_range_add_finrank_ker
  dsimp only [f] at hd hk
  rw [Finsupp.range_linearCombination K, Module.finrank_finsupp_self] at hd
  have hn : Module.finrank K (Submodule.span K (Set.range x)) + Fintype.card J ≤
      Fintype.card ι := by omega
  have ht := trdeg_le_span_finrank (K := K) x
  calc
    Algebra.trdeg K L + (Fintype.card J : Cardinal) ≤
        (Module.finrank K (Submodule.span K (Set.range x)) : Cardinal) + Fintype.card J :=
      add_le_add ht le_rfl
    _ ≤ (Fintype.card ι : Cardinal) := by exact_mod_cast hn

end Erdos571Algebra
#print axioms Erdos571Algebra.trdeg_add_card_le_of_linear_relations
