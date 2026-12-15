import Submission.Erdos548StarIndependent
import Submission.Erdos548LeafBundle

/-! Triangle-free hosts, independent stems, and the star-of-stars rich-root
criterion.  This is a restricted target/host theorem, not unrestricted
Erdős--Sós. -/
open Finset SimpleGraph Erdos548BipartiteGeneral Erdos548StarMajorization
open Erdos548StarRichIncidence Erdos548StarIncidence Erdos548StarIndependent
open Erdos548CriticalCore Erdos548LeafBundle Erdos548RootedGreedy
open scoped Classical BigOperators
namespace Erdos548StarTriangleCore
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option linter.unusedSectionVars false

variable {W : Type} [Fintype W] [DecidableEq W]

/-- A double count of all darts when the two incidence sets overlap. -/
theorem cross_univ_univ (G : SimpleGraph W) [DecidableRel G.Adj] :
    cross G Finset.univ Finset.univ = 2*G.edgeFinset.card := by
  classical
  unfold cross
  calc
    (∑ a ∈ (Finset.univ : Finset W), (Finset.univ.filter (G.Adj a)).card) =
        ∑ a : W, G.degree a := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [← G.neighborFinset_eq_filter,G.card_neighborFinset_eq_degree]
    _ = 2*G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges

/-- Every sorted star of stars embeds in a triangle-free graph of strict
Erdős--Sós density once the usual half-minimum-degree core is supplied. -/
theorem triangle_free_star_of_stars_of_min_degree_and_dense
    (G : SimpleGraph W) [DecidableRel G.Adj] (k p : ℕ) (r : ℕ → ℕ)
    (hk : 1 ≤ k) (hedges : k = p+branchPrefix r p)
    (hsorted : ∀ i j, i ≤ j → j < p → r j ≤ r i)
    (htriangle : G.CliqueFree 3)
    (hmin : ∀ w : W, (k+1)/2 ≤ G.degree w)
    (hdense : (k-1)*Fintype.card W < 2*G.edgeFinset.card) :
    (target p r).IsContained G := by
  classical
  have hp : 1 ≤ p := by
    by_contra hn
    have hz : p = 0 := by omega
    subst p
    simp [branchPrefix] at hedges
    omega
  have hR : branchPrefix r p ≤ k-1 := by omega
  have hfilter (w : W) : ((Finset.univ : Finset W).filter (G.Adj w)).card = G.degree w := by
    rw [← G.neighborFinset_eq_filter,G.card_neighborFinset_eq_degree]
  by_cases hsmall : p ≤ (k+1)/2
  · have hmin' : ∀ b ∈ (Finset.univ : Finset W),
        p ≤ ((Finset.univ : Finset W).filter (G.Adj b)).card := by
      intro b hb
      rw [hfilter]
      exact hsmall.trans (hmin b)
    have hcross : branchPrefix r p*(Finset.univ : Finset W).card <
        cross G Finset.univ Finset.univ := by
      rw [Finset.card_univ,cross_univ_univ]
      exact (Nat.mul_le_mul_right _ hR).trans_lt hdense
    obtain ⟨b,hb,f,hfinj,hf⟩ := incidence_rich_branch_sequence G Finset.univ Finset.univ
      p r hsorted hmin' hcross
    have hstem : ∀ i, G.Adj b (f i) := fun i => (hf i).2.1
    have hrich : ∀ i : Fin p, branchTail r p i.val <
        ((Finset.univ : Finset W).filter (G.Adj (f i))).card := fun i => (hf i).2.2
    have hind : ∀ i j, ¬ G.Adj (f i) (f j) := by
      intro i j hij
      exact (G.isIndepSet_neighborSet_of_triangleFree htriangle b) (hstem i) (hstem j) hij.ne hij
    obtain ⟨copy,_,_⟩ := star_of_stars_of_rich_independent G Finset.univ b hb
      p r f hfinj hstem hrich hind
    exact ⟨copy⟩
  · have hRsmall : branchPrefix r p < (k+1)/2 := by omega
    obtain ⟨b,hb⟩ := exists_high_degree_of_dense G k hk hdense
    have hN : p ≤ (G.neighborFinset b).card := by
      rw [G.card_neighborFinset_eq_degree]
      omega
    obtain ⟨S,hSsub,hScard⟩ := Finset.exists_subset_card_eq hN
    have hStype : Fintype.card ↥S = p := by simpa using hScard
    let e : Fin p ≃ ↥S := (Fintype.equivFinOfCardEq hStype).symm
    let f : Fin p → W := fun i => (e i).val
    have hfinj : Function.Injective f := by
      intro i j hij
      exact e.injective (Subtype.ext hij)
    have hstem : ∀ i, G.Adj b (f i) := by
      intro i
      exact (G.mem_neighborFinset _ _).mp (hSsub (e i).property)
    have hrich : ∀ i : Fin p, branchTail r p i.val <
        ((Finset.univ : Finset W).filter (G.Adj (f i))).card := by
      intro i
      rw [hfilter]
      have ht := prefix_add_tail r p i.val (by have := i.isLt; omega)
      have hm := hmin (f i)
      omega
    have hind : ∀ i j, ¬ G.Adj (f i) (f j) := by
      intro i j hij
      exact (G.isIndepSet_neighborSet_of_triangleFree htriangle b) (hstem i) (hstem j) hij.ne hij
    obtain ⟨copy,_,_⟩ := star_of_stars_of_rich_independent G Finset.univ b
      (Finset.mem_univ b) p r f hfinj hstem hrich hind
    exact ⟨copy⟩

/-- The strict-density conclusion for the explicit star-of-stars target in
any finite triangle-free host, by passing to a minimal positive core. -/
theorem triangle_free_star_of_stars_strict
    (G : SimpleGraph W) [DecidableRel G.Adj] (k p : ℕ) (r : ℕ → ℕ)
    (hk : 1 ≤ k) (hedges : k = p+branchPrefix r p)
    (hsorted : ∀ i j, i ≤ j → j < p → r j ≤ r i)
    (htriangle : G.CliqueFree 3)
    (hdense : (k-1)*Fintype.card W < 2*G.edgeFinset.card) :
    (target p r).IsContained G := by
  classical
  obtain ⟨S,_hSne,hpos,hinc⟩ := graph_has_critical_core G (k-1) hdense
  let H : SimpleGraph ↥(S : Set W) := G.induce (S : Set W)
  have hHpos : (k-1)*Fintype.card ↥(S : Set W) < 2*H.edgeFinset.card := by
    rw [Set.fintypeCard_eq_ncard,Set.ncard_coe_finset]
    change (k-1)*S.card < 2*(G.induce (S : Set W)).edgeFinset.card
    rw [← card_filter_edgeFinset_toFinset_subset S]
    exact hpos
  have hHmin : ∀ z : ↥(S : Set W), (k+1)/2 ≤ H.degree z := by
    intro z
    have hlo := critical_implies_min_degree G S k hk hinc z.val z.property
    have heq := induced_degree_eq_filter G S z
    change H.degree z = _ at heq
    rw [← heq] at hlo
    exact hlo
  have hHtri : H.CliqueFree 3 :=
    CliqueFree.comap ⟨SimpleGraph.Copy.induce G (S : Set W)⟩ htriangle
  have hcopy := triangle_free_star_of_stars_of_min_degree_and_dense H k p r
    hk hedges hsorted hHtri hHmin hHpos
  exact hcopy.trans ⟨SimpleGraph.Copy.induce G (S : Set W)⟩

#print axioms cross_univ_univ
#print axioms triangle_free_star_of_stars_of_min_degree_and_dense
#print axioms triangle_free_star_of_stars_strict
end Erdos548StarTriangleCore
