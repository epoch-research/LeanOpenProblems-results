import Submission.HN.ResearchDense4.RepairPaint
import Submission.HN.ResearchDense4.RepairAnchors
import Submission.HN.ResearchDense4.RepairNormalize

/-! One pass of simultaneous chart surgery, including points on patch frontiers. -/
namespace HN4
open Set Metric

/-- Exact generic topological input; in particular the radii and tests may
vary with every anchor and the closures are locally finite in the plane. -/
abbrev NeighborhoodInput : Prop := ∀ {K : Set Plane}, IsClosed K → IsTotallyDisconnected K →
  ∀ (R : K → ℝ), (∀ x, 0 < R x) → ∀ (M : K → Set Plane), (∀ x, IsCompact (M x)) →
    (∀ x, IsTotallyDisconnected (M x)) → (∀ x : K, K ∩ closedBall x.val (R x) ⊆ M x) →
      ∃ (ι : Type) (_ : Countable ι) (p : ι → K) (G : ι → Set Plane),
        (∀ i, IsOpen (G i)) ∧ LocallyFinite (fun i => closure (G i)) ∧
        Pairwise (fun i j => Disjoint (closure (G i)) (closure (G j))) ∧
        (∀ i, closure (G i) ⊆ ball (p i).val (R (p i))) ∧ K ⊆ (⋃ i, G i) ∧
        (∀ i, Disjoint (frontier (G i)) (M (p i)))

namespace Chart
/-- The entire locally finite family of patches is applied to the *same* old
chart and is regularized just once, after boundary and properness control. -/
theorem simultaneous_pass (N : NeighborhoodInput) (C : Chart) (A : PaintGuard C)
    {n : ℕ} (hn : 2 ≤ n) (anchors : ∀ p : C.excess n, Nonempty (Anchor C A n p)) :
    ∃ D : Chart, ∀ x, (D.L x).card ≤ n := by
  classical
  let B (p : C.excess n) := (anchors p).some
  obtain ⟨ι,_,p,G,ho,hl,hsep,hball,hcover,hfront⟩ :=
    N (C.isClosed_excess n) (C.td_excess hn) (fun p => (B p).R) (fun p => (B p).pos)
      (fun p => (B p).M) (fun p => (B p).compact) (fun p => (B p).td) (fun p => (B p).contains)
  let P : Patches ι := ⟨G,ho,hl,hsep,fun i => (B (p i)).f⟩
  have hlegal (j : Label) : P.paint C j ⊆ A.sites j := by
    intro x hx; rcases hx with hx | hx
    · exact A.old j hx.2
    · obtain ⟨i,hi,hloc⟩ := mem_iUnion.mp hx
      obtain ⟨⟨k,hk⟩,hxk⟩ := mem_iUnion.mp hloc
      exact hk ▸ (B (p i)).legal x (hball i (subset_closure hi)) k hxk
  let D := Chart.normalizePaint (P.paint C) (P.open_paint C) (P.disjoint_paint C) (P.dense_paint C)
    (fun hx hy => A.proper (hlegal _ hx) (hlegal _ hy))
  have hF {x : Plane} {j : Label} (hj : j ∈ D.L x) : x ∈ closure (P.paint C j) := by
    simpa [D] using D.mem_L.mp hj
  refine ⟨D,fun x => ?_⟩
  by_cases hcl : ∃ i, x ∈ closure (G i)
  · obtain ⟨i,hi⟩ := hcl
    have hb := ball_subset_closedBall (hball i hi)
    by_cases hg : x ∈ G i
    · apply (Finset.card_le_card ?_).trans ((B (p i)).inner x hb)
      intro j hj; rcases P.closure_paint C (hF hj) with h | ⟨k,hk,hj⟩
      · exact False.elim (P.inside_not_closure_outside hg h.1)
      · obtain rfl := P.index_eq hi hk; exact hj
    · have hfr : x ∈ frontier (G i) := (ho i).frontier_eq.symm ▸ ⟨hi,hg⟩
      apply (Finset.card_le_card ?_).trans ((B (p i)).edge x hb (disjoint_left.mp (hfront i) hfr))
      intro j hj; rcases P.closure_paint C (hF hj) with h | ⟨k,hk,hj⟩
      · exact Finset.mem_union_left _ h.2
      · obtain rfl := P.index_eq hi hk; exact Finset.mem_union_right _ hj
  · have hlow : ¬ x ∈ C.excess n := by
      intro hx; obtain ⟨i,hi⟩ := mem_iUnion.mp (hcover hx)
      exact hcl ⟨i,subset_closure hi⟩
    apply (Finset.card_le_card ?_).trans (le_of_not_gt hlow : (C.L x).card ≤ n)
    intro j hj; rcases P.closure_paint C (hF hj) with h | ⟨i,hi,_⟩
    · exact h.2
    · exact False.elim (hcl ⟨i,hi⟩)

end Chart
end HN4
