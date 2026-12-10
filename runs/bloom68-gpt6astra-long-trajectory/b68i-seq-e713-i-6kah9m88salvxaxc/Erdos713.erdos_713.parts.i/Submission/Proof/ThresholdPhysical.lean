import Submission.Proof.RetuneSource
import Submission.Proof.CoreProduct
import Submission.Proof.ContextBasic

/-! Physical all-root prices and one-incidence cuts.  The external pair set is
fixed, and every actual common root is counted, including zero-demand roots. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Finset SimpleGraph
open scoped Classical
namespace InitialThreshold
noncomputable section
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable
attribute [local instance 2000] WeakSector.graphDecidable

/-- The literal unordered root price of a fixed physical pair set. -/
def rootPrice (J : SimpleGraph V) (P : Finset (Sym2 V)) : ℝ :=
  ∑ p ∈ P, (Sector713.pairCodegree J p : ℝ)

lemma rootPrice_nonneg (J : SimpleGraph V) (P : Finset (Sym2 V)) :
    0 ≤ rootPrice J P := sum_nonneg (fun _ _ => Nat.cast_nonneg _)

lemma pairCodegree_eq (J : SimpleGraph V) {x z : V} (h : x ≠ z) :
    Sector713.pairCodegree J s(x,z) = Gibbs713.codegree J x z := by
  rw [Sector713.pairCodegree_eq J h, Retune713.codegree_sector]

lemma codegree_sum (J : SimpleGraph V) (x z : V) :
    (Gibbs713.codegree J x z : ℝ) =
      ∑ r : V, if J.Adj x r ∧ J.Adj z r then (1 : ℝ) else 0 := by
  unfold Gibbs713.codegree Gibbs713.commonRoots
  rw [card_eq_sum_ones, sum_filter]
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

/-- Fubini over actual common roots, with no clustering hypothesis. -/
lemma twice_rootPrice (J B : SimpleGraph V) :
    2 * rootPrice J B.edgeFinset =
      ∑ r : V, ∑ x ∈ J.neighborFinset r,
        (((J.neighborFinset r).filter (B.Adj x)).card : ℝ) := by
  rw [rootPrice, ← Sector713.sum_unoriented]
  calc
    _ = ∑ x : V, ∑ z : V, ∑ r : V,
        if B.Adj x z ∧ J.Adj x r ∧ J.Adj z r then (1 : ℝ) else 0 := by
      apply sum_congr rfl
      intro x _
      rw [neighborFinset_eq_filter, sum_filter]
      apply sum_congr rfl
      intro z _
      by_cases h : B.Adj x z
      · simp only [h, if_true, true_and, pairCodegree_eq J h.ne, codegree_sum]
      · simp [h]
    _ = ∑ x : V, ∑ r : V, ∑ z : V,
        if B.Adj x z ∧ J.Adj x r ∧ J.Adj z r then (1 : ℝ) else 0 := by
      apply sum_congr rfl
      intro x _
      rw [sum_comm]
    _ = ∑ r : V, ∑ x : V, ∑ z : V,
        if B.Adj x z ∧ J.Adj x r ∧ J.Adj z r then (1 : ℝ) else 0 := sum_comm
    _ = _ := by
      simp only [neighborFinset_eq_filter, card_eq_sum_ones, sum_filter,
        Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      apply sum_congr rfl
      intro r _
      apply sum_congr rfl
      intro x _
      by_cases hx : J.Adj r x
      · simp only [hx, if_true]
        apply sum_congr rfl
        intro z _
        by_cases hz : J.Adj r z <;> by_cases hb : B.Adj x z <;>
          simp [hx, hz, hb, J.adj_comm x r, J.adj_comm z r]
      · simp [hx, J.adj_comm x r]

/-- Equality with the sum of actual induced B-edge counts in all J-links. -/
lemma rootPrice_eq_induced_edges (J B : SimpleGraph V) :
    rootPrice J B.edgeFinset =
      ∑ r : V, (Sector713.edgesOn B (J.neighborFinset r) : ℝ) := by
  have h := twice_rootPrice J B
  have hlocal (r : V) :
      (∑ x ∈ J.neighborFinset r,
        (((J.neighborFinset r).filter (B.Adj x)).card : ℝ)) =
        2 * (Sector713.edgesOn B (J.neighborFinset r) : ℝ) := by
    have hn := Sector713.cross_self B (J.neighborFinset r)
    unfold Sector713.cross Sector713.degreeInto at hn
    exact_mod_cast hn
  simp_rw [hlocal] at h
  rw [← mul_sum] at h
  linarith

/-- The full unordered current price is at most 9e after local-nine cleanup.
No positive square-support restriction and no local-cluster premise occur. -/
theorem rootPrice_le_nine_edges (J B : SimpleGraph V)
    (h9 : SquareCore.LocalNine J B) :
    rootPrice J B.edgeFinset ≤ 9 * (J.edgeFinset.card : ℝ) := by
  have h : 2 * rootPrice J B.edgeFinset ≤ 18 * (J.edgeFinset.card : ℝ) := by
    rw [twice_rootPrice]
    calc
      _ ≤ ∑ r : V, ∑ _x ∈ J.neighborFinset r, (9 : ℝ) := by
        apply sum_le_sum
        intro r _
        apply sum_le_sum
        intro x hx
        exact_mod_cast h9 r x ((J.mem_neighborFinset _ _).mp hx)
      _ = 9 * ∑ r : V, (J.degree r : ℝ) := by
        simp only [sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul]
        rw [mul_sum]
        apply sum_congr rfl
        intro r _
        ring
      _ = _ := by
        have he := J.sum_degrees_eq_twice_card_edges
        have heR : (∑ r : V, (J.degree r : ℝ)) = 2 * (J.edgeFinset.card : ℝ) := by
          exact_mod_cast he
        rw [heR]
        ring
  linarith

lemma localNine_mono {H J B A : SimpleGraph V} (hHJ : H ≤ J) (hBA : B ≤ A)
    (h9 : SquareCore.LocalNine J A) : SquareCore.LocalNine H B := by
  intro r x hrx
  apply (card_le_card ?_).trans (h9 r x (hHJ hrx))
  intro z hz
  obtain ⟨hzH,hzB⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨(J.mem_neighborFinset _ _).mpr
    (hHJ ((H.mem_neighborFinset _ _).mp hzH)), hBA hzB⟩

/-- One selected actual incidence for every pair/root; the image and unions
identify duplicates, so no edge is charged more than its actual deletion. -/
def rootCut (J : SimpleGraph V) (P : Finset (Sym2 V)) : Finset (Sym2 V) :=
  P.biUnion fun p => (Sector713.roots J p).image fun r => s(p.out.1,r)

lemma rootCut_subset (J : SimpleGraph V) (P : Finset (Sym2 V)) :
    rootCut J P ⊆ J.edgeFinset := by
  intro e he
  obtain ⟨p,hp,he⟩ := mem_biUnion.mp he
  obtain ⟨r,hr,rfl⟩ := mem_image.mp he
  exact mem_edgeFinset.mpr
    (((Sector713.mem_roots J p r).mp hr).2 _ (Sym2.out_fst_mem p))

lemma rootCut_cost (J : SimpleGraph V) (P : Finset (Sym2 V)) :
    ((rootCut J P).card : ℝ) ≤ rootPrice J P := by
  have h : (rootCut J P).card ≤ ∑ p ∈ P, Sector713.pairCodegree J p := by
    exact card_biUnion_le.trans (sum_le_sum (fun p _ => card_image_le))
  unfold rootPrice
  exact_mod_cast h

/-- No current common root of any original selected pair survives. -/
lemma rootCut_kills (J : SimpleGraph V) (P : Finset (Sym2 V))
    {p : Sym2 V} (hp : p ∈ P) (r : V) :
    ¬ Sector713.IsWedge (J.deleteEdges (rootCut J P)) (p,r) := by
  intro h
  have he := h.2 _ (Sym2.out_fst_mem p)
  have hroot : r ∈ Sector713.roots J p :=
    (Sector713.mem_roots _ _ _).mpr (h.mono (J.deleteEdges_le _))
  have he' := (SimpleGraph.deleteEdges_adj).mp he
  exact he'.2 (mem_biUnion.mpr ⟨p,hp,mem_image.mpr ⟨r,hroot,rfl⟩⟩)

lemma edge_loss_of_cut (J : SimpleGraph V) (C : Finset (Sym2 V))
    (hC : C ⊆ J.edgeFinset) :
    (J.edgeFinset.card : ℝ) - ((J.deleteEdges C).edgeFinset.card : ℝ) = C.card := by
  have h : (J.deleteEdges C).edgeFinset.card + C.card = J.edgeFinset.card := by
    rw [J.edgeFinset_deleteEdges C]
    exact card_sdiff_add_card_eq_card hC
  have hR : ((J.deleteEdges C).edgeFinset.card : ℝ) + (C.card : ℝ) =
      J.edgeFinset.card := by exact_mod_cast h
  linarith

lemma edges_le_degree_cap (G : SimpleGraph V) {D : ℝ}
    (hd : ∀ x, (G.degree x : ℝ) ≤ D * Real.sqrt (Fintype.card V)) :
    (G.edgeFinset.card : ℝ) ≤ D / 2 * (Fintype.card V : ℝ) *
      Real.sqrt (Fintype.card V) := by
  have he : (∑ x : V, (G.degree x : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have h := sum_le_sum (s := (univ : Finset V)) (fun x _ => hd x)
  simp only [sum_const, card_univ, nsmul_eq_mul] at h
  nlinarith

end
end InitialThreshold
