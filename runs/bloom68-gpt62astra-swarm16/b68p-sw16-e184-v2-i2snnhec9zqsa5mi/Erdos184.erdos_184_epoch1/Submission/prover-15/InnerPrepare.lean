import Submission.InnerGraphs
import Submission.InnerPrepAPI
import Submission.Boundary
import Submission.PairingIndex

/-! # Preparing paths on a target set inside the strong bridge components -/
namespace Erdos184.Inner
open SimpleGraph
open scoped Classical
variable {V I : Type*} [Fintype V] [Fintype I]

/-- The input path decomposition fact is kept as an argument, as the
packaging below is independent of how this decomposition is obtained. -/
theorem prepare_of_partition
    (partition : ∀ H : SimpleGraph V, ∃ D : Finset (PackedPath H),
      Set.PairwiseDisjoint (D : Set (PackedPath H)) (fun P ↦ P.walk.edgeSet) ∧
      (⋃ P ∈ D, P.walk.edgeSet) = H.edgeSet ∧ D.card ≤ 6 * Fintype.card V ∧
      ∀ v, (D.filter fun p ↦ p.src = v ∨ p.dst = v).card ≤ 6)
    (G : SimpleGraph V) (U : Finset V) (label : V → I) (T : ℕ) (A : Finset V) (L Δ : ℕ)
    (hAU : A ⊆ U) (hL : 0 < L) (hΔ : ∀ v ∈ A, (Bridge.weak G U label T).degree v < Δ) :
    ∃ W : Prepared G A (fun u v ↦ (Bridge.strong G U label T).Reachable (label u) (label v)) Δ,
      W.s + 2 * W.p ≤ 12 * Fintype.card V + Fintype.card I ^ 2 * T / L ∧
      W.E.card ≤ Fintype.card I ^ 2 * (L+1) * Δ * L := by
  classical
  let H := strongInside G U label T A
  let B := weakInside G U label T A
  have hHG : H ≤ G := strongInside_le ..
  have hBG : B ≤ G := weakInside_le ..
  obtain ⟨D,hdisD,hcovD,hsizeD,hloadD⟩ := partition H
  obtain ⟨J,hdisJ,hcovJ,hsizeJ,_⟩ := partition B
  have hdeg (x : V) : B.degree x ≤ Δ := weakInside_degree G U label T A hAU hΔ x
  obtain ⟨F,hdisF,hcovF,hsizeF,_,hloadF,Q,hexc⟩ := Boundary.prepare B label L Δ hL hdeg J hdisJ hcovJ
  let single (i : Fin D.card) : PackedPath H := (D.equivFin.symm i).val
  have hs_mem (i : Fin D.card) : single i ∈ D := (D.equivFin.symm i).property
  have hs_inj : Function.Injective single := Subtype.val_injective.comp D.equivFin.symm.injective
  let one := fun i ↦ promote hHG (single i)
  let left := fun j ↦ promote hBG (Q.item (j,true))
  let right := fun j ↦ promote hBG (Q.item (j,false))
  let E := Q.rest.biUnion Boundary.pEdges
  have hbS (i : Fin D.card) : (Gluing.base one left right (.inl i)) = promote hHG (single i) := rfl
  have hbF (z : Fin Q.pairs.length × Bool) : (Gluing.base one left right (.inr z)) = promote hBG (Q.item z) := by
    rcases z with ⟨i,b⟩; cases b <;> rfl
  have hsep (a : PackedPath H) (b : PackedPath B) : Disjoint a.walk.edgeSet b.walk.edgeSet :=
    (inside_disjoint G U label T A).mono a.walk.edges_subset_edgeSet b.walk.edges_subset_edgeSet
  have hval (i : Fin Q.pairs.length) : Boundary.compatible label (Q.item (i,true)) (Q.item (i,false)) := Q.valid_at i
  let W : Prepared G A (fun u v ↦ (Bridge.strong G U label T).Reachable (label u) (label v)) Δ := {
    s := D.card
    p := Q.pairs.length
    one := one
    left := left
    right := right
    E := E
    inside := by
      rintro (i|z) v
      · rw [hbS,promote_support]; exact strongInside_support _ v
      · rw [hbF,promote_support]; exact weakInside_support _ v
    disj := by
      rintro (i|z) (j|w) hij
      · rw [hbS,hbS,promote_edgeSet,promote_edgeSet]
        exact hdisD (hs_mem i) (hs_mem j) (fun he ↦ hij (congrArg Sum.inl (hs_inj he)))
      · rw [hbS,hbF,promote_edgeSet,promote_edgeSet]; exact hsep _ _
      · rw [hbS,hbF,promote_edgeSet,promote_edgeSet]; exact (hsep _ _).symm
      · rw [hbF,hbF,promote_edgeSet,promote_edgeSet]
        exact hdisF (Q.item_mem z) (Q.item_mem w) (fun he ↦ hij (congrArg Sum.inr (Q.item_injective he)))
    coverage := by
      intro x hx y hy hxy
      obtain h|h := inside_cover G U label T A hx hy hxy
      · have he : Sym2.mk x y ∈ H.edgeSet := h
        rw [← hcovD] at he
        simp only [Set.mem_iUnion, exists_prop] at he
        obtain ⟨a,ha,he⟩ := he
        let i := D.equivFin ⟨a,ha⟩
        have hi : single i = a := by simp [single,i]
        exact Or.inr ⟨.inl i, by rw [hbS,promote_edgeSet,hi]; exact he⟩
      · have he : Sym2.mk x y ∈ B.edgeSet := h
        rw [← hcovF] at he
        simp only [Set.mem_iUnion, exists_prop] at he
        obtain ⟨a,ha,he⟩ := he
        rcases Q.rest_or_item ha with hr|⟨z,rfl⟩
        · exact Or.inl (Finset.mem_biUnion.mpr ⟨a,hr,(Boundary.mem_pEdges a).mpr he⟩)
        · exact Or.inr ⟨.inr z, by rw [hbF,promote_edgeSet]; exact he⟩
    apart := by
      intro j
      simp only [left,right,promote_support]
      exact (hval j).2
    aligned := by
      rintro (i|⟨j,b⟩)
      · exact (strongInside_reachable (single i)).symm
      · obtain ⟨h₁,h₂⟩ := Prod.mk.inj (hval j).1
        cases b
        · change (Bridge.strong G U label T).Reachable (label (Q.item (j,false)).src) (label (Q.item (j,true)).src)
          rw [h₁]
        · change (Bridge.strong G U label T).Reachable (label (Q.item (j,true)).dst) (label (Q.item (j,false)).dst)
          rw [h₂]
    one_load := by
      intro v
      apply le_trans ?_ (hloadD v)
      apply Finset.card_le_card_of_injOn (f := single)
      · intro i hi
        exact Finset.mem_filter.mpr ⟨hs_mem i,(Finset.mem_filter.mp hi).2⟩
      · intro i _ j _ h; exact hs_inj h
    pair_load := by
      intro v
      apply le_trans ?_ ((hloadF v).trans (hdeg v))
      apply Finset.card_le_card_of_injOn (f := Q.item)
      · intro z hz
        apply Finset.mem_filter.mpr ⟨Q.item_mem z,?_⟩
        have hh := (Finset.mem_filter.mp hz).2
        change v ∈ (Gluing.base one left right (.inr z)).walk.support at hh
        rw [hbF,promote_support] at hh
        exact hh
      · intro z _ w _ h; exact Q.item_injective h }
  refine ⟨W,?_,?_⟩
  · change D.card + 2 * Q.pairs.length ≤ _
    have hb := Nat.div_le_div_right (c := L) (weakInside_card G U label T A hAU)
    have hlen := Q.twice_length_le
    change B.edgeFinset.card / L ≤ _ at hb
    omega
  · change E.card ≤ _
    have hm : (Finset.univ.image label).card ≤ Fintype.card I := Finset.card_le_univ _
    exact hexc.trans (by gcongr)

end Erdos184.Inner
