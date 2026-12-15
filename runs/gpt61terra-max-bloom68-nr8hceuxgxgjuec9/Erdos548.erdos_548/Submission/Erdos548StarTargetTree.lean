import Submission.Erdos548StarIncidence

/-! Verification that the explicitly labeled star-of-stars target is a tree
with p + Σr_i edges. -/
open Finset SimpleGraph Erdos548StarIncidence Erdos548StarMajorization
open scoped Classical BigOperators
namespace Erdos548StarTargetTree
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option linter.unusedSectionVars false

theorem card_vertices (p : ℕ) (r : ℕ → ℕ) :
    Fintype.card (Vertices p r) = 1+p+branchPrefix r p := by
  simp [Vertices,Leaf,Fintype.card_option,Fintype.card_sum,Fintype.card_sigma,
    branchPrefix,Fin.sum_univ_eq_sum_range]
  omega

theorem center_degree (p : ℕ) (r : ℕ → ℕ) :
    (target p r).degree (Erdos548StarIncidence.center p r) = p := by
  let f : Fin p → ↥((target p r).neighborSet (Erdos548StarIncidence.center p r)) :=
    fun i => ⟨stem p r i,center_stem_adj p r i⟩
  have hi : Function.Injective f := by
    intro i j he
    have hv := congrArg Subtype.val he
    simpa [f,stem] using hv
  have hs : Function.Surjective f := by
    rintro ⟨v,hv⟩
    cases v with
    | none => simp [target,Erdos548StarIncidence.center,stem,leaf,SimpleGraph.fromRel_adj] at hv
    | some v =>
      cases v with
      | inl j => exact ⟨j,rfl⟩
      | inr z => simp [target,Erdos548StarIncidence.center,stem,leaf,SimpleGraph.fromRel_adj] at hv
  have hh := Fintype.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)
  rw [Fintype.card_fin,(target p r).card_neighborSet_eq_degree] at hh
  exact hh.symm

theorem stem_degree (p : ℕ) (r : ℕ → ℕ) (i : Fin p) :
    (target p r).degree (stem p r i) = r i.val+1 := by
  let f : Option (Fin (r i.val)) → ↥((target p r).neighborSet (stem p r i)) :=
    fun z => match z with
    | none => ⟨Erdos548StarIncidence.center p r,(center_stem_adj p r i).symm⟩
    | some j => ⟨leaf p r ⟨i,j⟩,stem_leaf_adj p r ⟨i,j⟩⟩
  have hi : Function.Injective f := by
    intro u v he
    have hv := congrArg Subtype.val he
    cases u <;> cases v <;> simp_all [f,Erdos548StarIncidence.center,stem,leaf]
  have hs : Function.Surjective f := by
    rintro ⟨v,hv⟩
    cases v with
    | none => exact ⟨none,rfl⟩
    | some v =>
      cases v with
      | inl j => simp [target,Erdos548StarIncidence.center,stem,leaf,SimpleGraph.fromRel_adj] at hv
      | inr z =>
        rcases z with ⟨j,l⟩
        have hij : i = j := by
          simp [target,Erdos548StarIncidence.center,stem,leaf,SimpleGraph.fromRel_adj] at hv
          exact hv.1.symm
        subst j
        exact ⟨some l,rfl⟩
  have hh := Fintype.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)
  rw [Fintype.card_option,Fintype.card_fin,(target p r).card_neighborSet_eq_degree] at hh
  exact hh.symm

theorem leaf_degree (p : ℕ) (r : ℕ → ℕ) (z : Leaf p r) :
    (target p r).degree (leaf p r z) = 1 := by
  let f : Unit → ↥((target p r).neighborSet (leaf p r z)) :=
    fun _ => ⟨stem p r z.1,(stem_leaf_adj p r z).symm⟩
  have hi : Function.Injective f := by intro u v he; cases u; cases v; rfl
  have hs : Function.Surjective f := by
    rintro ⟨v,hv⟩
    cases v with
    | none => simp [target,Erdos548StarIncidence.center,stem,leaf,SimpleGraph.fromRel_adj] at hv
    | some v =>
      cases v with
      | inl i =>
        have hi : i = z.1 := by
          simp [target,Erdos548StarIncidence.center,stem,leaf,SimpleGraph.fromRel_adj] at hv
          obtain ⟨a,ha⟩ := hv
          exact (congrArg Sigma.fst ha).symm
        subst i
        exact ⟨(),rfl⟩
      | inr z' => simp [target,Erdos548StarIncidence.center,stem,leaf,SimpleGraph.fromRel_adj] at hv
  have hh := Fintype.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)
  rw [Fintype.card_unit,(target p r).card_neighborSet_eq_degree] at hh
  exact hh.symm

theorem sum_degrees (p : ℕ) (r : ℕ → ℕ) :
    (∑ v : Vertices p r, (target p r).degree v) = 2*(p+branchPrefix r p) := by
  rw [Fintype.sum_option,Fintype.sum_sum_type,Fintype.sum_sigma]
  change (target p r).degree (Erdos548StarIncidence.center p r) +
    ((∑ i : Fin p, (target p r).degree (stem p r i)) +
      ∑ i : Fin p, ∑ j : Fin (r i.val), (target p r).degree (leaf p r ⟨i,j⟩)) = _
  simp only [center_degree,stem_degree,leaf_degree,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul,Finset.sum_add_distrib,Nat.mul_one]
  simp only [Fin.sum_univ_eq_sum_range]
  dsimp [branchPrefix]
  omega

theorem edge_count (p : ℕ) (r : ℕ → ℕ) :
    (target p r).edgeFinset.card = p+branchPrefix r p := by
  have hs := (target p r).sum_degrees_eq_twice_card_edges
  rw [sum_degrees] at hs
  omega

theorem connected (p : ℕ) (r : ℕ → ℕ) : (target p r).Connected := by
  apply (connected_iff_exists_forall_reachable (target p r)).mpr
  refine ⟨Erdos548StarIncidence.center p r,?_⟩
  intro v
  cases v with
  | none => exact Reachable.rfl
  | some v =>
    cases v with
    | inl i => exact (center_stem_adj p r i).reachable
    | inr z => exact (center_stem_adj p r z.1).reachable.trans (stem_leaf_adj p r z).reachable

theorem target_tree (p : ℕ) (r : ℕ → ℕ) : (target p r).IsTree := by
  apply isTree_iff_connected_and_card.mpr
  refine ⟨connected p r,?_⟩
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,← edgeFinset_card,
    edge_count,card_vertices]
  omega

#print axioms target_tree
#print axioms edge_count
end Erdos548StarTargetTree
