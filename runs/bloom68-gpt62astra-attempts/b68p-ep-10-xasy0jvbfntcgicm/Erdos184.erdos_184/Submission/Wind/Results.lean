import Submission.Wind.Partition
import Submission.Wind.EvenReduction

/-! # Even graphs: winding partition; bipartite graphs: linear decomposition

No use is made of the Erdős 184 conjecture or its negation in `Submission.Spec`.
Only its piece predicate `EG184Reduction.Piece` is used. A stronger cycle-only
conclusion is available when the degrees are even.
-/
namespace EG184Winding
open SimpleGraph Equiv Function Finset Filter
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- Integral form of the winding bound, valid also for the empty graph. -/
theorem exists_amortized_partition (r : V → ℕ) (hr : Injective r) (he : ∀ v, Even (G.degree v)) :
    ∃ P : CyclePartition G, P.orientation.cost r P.next ≤ Fintype.card V - 1 + P.family.card := by
  obtain ⟨O,p,hp,small⟩ := low_cost_orientation r hr he
  obtain ⟨q,hq,hs,budget⟩ := O.simplify_circuits r hp
  let P : CyclePartition G := ⟨O,q,hq,hs⟩
  refine ⟨P,?_⟩
  rw [P.family_card]
  change O.cost r q ≤ Fintype.card V - 1 + count q
  cases isEmpty_or_nonempty G.edgeSet with
  | inl h => simp [Orientation.cost]
  | inr h => have pos : 0 < count p := Fintype.card_pos; omega

/-- Total normalized circular winding of the physical family equals its total
integer descent count. -/
theorem CyclePartition.sum_winding (P : CyclePartition G) (label : V ≃ Fin (Fintype.card V)) :
    (∑ H : P.family, P.winding label H) = (P.orientation.cost (fun v => (label v).val) P.next : ℚ) := by
  rw [← Equiv.sum_comp P.partEquiv (P.winding label)]
  simp only [CyclePartition.winding, Equiv.symm_apply_apply, P.orientation.winding_eq_count label P.follows]
  exact_mod_cast P.orientation.sum_windingCount (fun v => (label v).val) P.next

/-- **Winding partition theorem.** For *each prescribed labeling*, a partition
into oriented simple cycles satisfies `∑ (W(C) - 1) ≤ n - 1`. Here the sum is
over exactly the members of the physical subgraph family, and `W` is the
rational sum of normalized circular two-step increments, not an upper bound on it.
The RHS uses natural subtraction to include the zero-vertex case. -/
theorem exists_winding_partition (label : V ≃ Fin (Fintype.card V)) (he : ∀ v, Even (G.degree v)) :
    ∃ P : CyclePartition G,
      (∀ H ∈ P.family, H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∧
      G.IsDecomposition P.family ∧
      (∑ H : P.family, (P.winding label H - 1)) ≤ ((Fintype.card V - 1 : ℕ) : ℚ) := by
  obtain ⟨P,hP⟩ := exists_amortized_partition (fun v => (label v).val) (Fin.val_injective.comp label.injective) he
  refine ⟨P,P.family_cycle,P.isDecomposition,?_⟩
  rw [sum_sub_distrib,P.sum_winding]
  simp only [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,mul_one]
  apply sub_le_iff_le_add.mpr
  exact_mod_cast hP

/-- A finite bipartite graph with even degrees is an edge-disjoint union of at
most `n - 1` connected 2-regular subgraphs. No singletons are needed. -/
theorem even_bipartite_cycles (G : SimpleGraph V) (he : ∀ v, Even (G.degree v)) (hb : G.IsBipartite) :
    ∃ D : Finset G.Subgraph, (∀ H ∈ D, H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∧
      G.IsDecomposition D ∧ D.card ≤ Fintype.card V - 1 := by
  let r (v : V) := (Fintype.equivFin V v).val
  have hr : Injective r := Fin.val_injective.comp (Fintype.equivFin V).injective
  obtain ⟨P,hP⟩ := exists_amortized_partition r hr he
  have h := sum_le_sum (s := univ) (fun (C : Circuit P.next) _ =>
    P.orientation.two_le_windingCount_of_bipartite r hr P.follows hb C)
  rw [sum_const,card_univ,nsmul_eq_mul,P.orientation.sum_windingCount] at h
  change count P.next * 2 ≤ _ at h
  rw [← P.family_card] at h
  exact ⟨P.family,P.family_cycle,P.isDecomposition,by omega⟩

/-- Regularity does not depend on the enumeration of the neighbor sets. -/
private lemma regular_transfer {U : Type*} {K : SimpleGraph U} {a b : K.LocallyFinite}
    (h : @SimpleGraph.IsRegularOfDegree _ K a 2) : @SimpleGraph.IsRegularOfDegree _ K b 2 :=
  Subsingleton.elim a b ▸ h

private lemma even_transfer {U : Type*} {K : SimpleGraph U} {v : U} {a b : Fintype (K.neighborSet v)}
    (h : Even (@SimpleGraph.degree _ K v a)) : Even (@SimpleGraph.degree _ K v b) :=
  Subsingleton.elim a b ▸ h

/-- Even bipartite case with exactly the piece and decomposition predicates of
`Submission.Spec.lean` and real-valued bound `n`. -/
theorem even_bipartite (G : SimpleGraph V) (he : ∀ v, Even (G.degree v)) (hb : G.IsBipartite) :
    ∃ D : Finset G.Subgraph, (∀ H ∈ D, EG184Reduction.Piece H.coe) ∧
      G.IsDecomposition D ∧ (D.card : ℝ) ≤ (Fintype.card V : ℝ) := by
  obtain ⟨D,h,hd,hc⟩ := even_bipartite_cycles G he hb
  exact ⟨D,fun H hH => Or.inl ⟨(h H hH).1,regular_transfer (h H hH).2⟩,hd,by exact_mod_cast hc.trans (Nat.sub_le ..)⟩

/-- Without even degrees: discard a parity forest, partition the even remainder,
then restore its discarded edges as singleton pieces. -/
theorem bipartite (G : SimpleGraph V) (hb : G.IsBipartite) :
    ∃ D : Finset G.Subgraph, (∀ H ∈ D, EG184Reduction.Piece H.coe) ∧
      G.IsDecomposition D ∧ D.card ≤ 2 * (Fintype.card V - 1) := by
  obtain ⟨F,hF,_,hc,he⟩ := EG184Reduction.even_remainder G
  have hb' : (G \ F).IsBipartite := Colorable.of_hom (Hom.ofLE sdiff_le) hb
  obtain ⟨D,hD,hd,hk⟩ := even_bipartite_cycles (G \ F) (fun v => even_transfer (he v)) hb'
  obtain ⟨L,hL,hdec,hl⟩ := EG184Reduction.extend_by_edges hF (D := D) (fun H hH => Or.inl ⟨(hD H hH).1,regular_transfer (hD H hH).2⟩) hd
  exact ⟨L,hL,hdec,by omega⟩

universe u
/-- The full shape of the specification, restricted only by bipartiteness;
`f(n) = 2n` works without a parity hypothesis. -/
theorem bipartite_spec : ∃ f : ℕ → ℝ,
    (f =O[atTop] fun n : ℕ => (n : ℝ)) ∧
    ∀ {U : Type u} [Fintype U] [DecidableEq U] (G : SimpleGraph U), G.IsBipartite →
      ∃ D : Finset G.Subgraph, (∀ H ∈ D, EG184Reduction.Piece H.coe) ∧
        G.IsDecomposition D ∧ (D.card : ℝ) ≤ f (Fintype.card U) := by
  refine ⟨fun n => 2*(n : ℝ), (Asymptotics.isBigO_refl _ _).const_mul_left _,?_⟩
  intro U _ _ G hb
  obtain ⟨D,hD,hd,hc⟩ := bipartite G hb
  exact ⟨D,hD,hd,by change (#D : ℝ) ≤ 2 * (Fintype.card U : ℝ); exact_mod_cast hc.trans (Nat.mul_le_mul_left 2 (Nat.sub_le ..))⟩
end
end EG184Winding
