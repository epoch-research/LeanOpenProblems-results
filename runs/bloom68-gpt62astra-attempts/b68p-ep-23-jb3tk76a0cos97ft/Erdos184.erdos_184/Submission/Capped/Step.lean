import Submission.Capped.Interval
import Submission.Capped.Loads
import Submission.PackOps

/-! The packing for one path, relative to a set `F` of previously spent
connector edges. The new edges come only from `K \ F`. -/

noncomputable section
open SimpleGraph ErdosGallaiPathPartition Finset
namespace EG.Capped
variable {V : Type*} {G : SimpleGraph V}

open Classical in
structure Step (p : PathPiece G) (D : Finset V) (K F : ES V) (B L : ℕ) where
  pack : Pack G
  fresh : ES V
  fresh_sub : fresh ⊆ K \ F
  length_bound : fresh.card ≤ L
  cap : ∀ z ∈ D, load (F ∪ fresh) z ≤ B
  charge : (∑ z ∈ D, load fresh z) ≤ 2
  cost : pack.parts.card ≤ 3
  used : pack.used ⊆ PathE p ∪ fresh
  covers : ∀ e ∈ PathE p, Hits (eligible D F B) e → e ∈ pack.used

private lemma start_not_tail {x y : V} {w : G.Walk x y} (hw : w.IsPath) : x ∉ w.support.tail := by
  have h := hw.support_nodup
  rw [← w.cons_tail_support] at h
  exact h.notMem

/-- Two oppositely oriented paths meeting only at their ends form a cycle,
not just a closed trail: their support tails are disjoint and the router
supplies a path of length at least two. -/
private lemma close_paths {x y : V} {w : G.Walk x y} {q : G.Walk y x}
    (hw : w.IsPath) (hq : q.IsPath) (h2 : 2 ≤ q.length)
    (meet : ∀ z ∈ q.support, z ∈ w.support → z = y ∨ z = x) : (w.append q).IsCycle := by
  apply hw.isCycle_append hq _ (.inr h2)
  apply List.disjoint_left.mpr
  intro z hz₁ hz₂
  obtain rfl | rfl := meet z (List.tail_subset _ hz₂) (List.tail_subset _ hz₁)
  · exact start_not_tail hq hz₂
  · exact start_not_tail hw hz₁

open Classical in
/-- Only the two endpoints of a nondegenerate trimmed interval require a
router call. In the other cases both the fresh set and its charge are zero. -/
lemma one_path (p : PathPiece G) (D : Finset V) (K F : ES V) (B L : ℕ)
    (hK : Disjoint (PathE p) K) (hcap : ∀ z ∈ D, load F z ≤ B)
    (route : ∀ x ∈ p.walk.support, ∀ y ∈ p.walk.support,
      x ∈ eligible D F B → y ∈ eligible D F B → x ≠ y →
      ∃ q : G.Walk x y, q.IsPath ∧ 2 ≤ q.length ∧ q.length ≤ L ∧ q.edges.toFinset ⊆ K \ F ∧
        (∀ z ∈ q.support, z ∈ p.walk.support ∨ z ∈ D → z = x ∨ z = y)) :
    Nonempty (Step p D K F B L) := by
  have edges {E : ES V} (hE : E ⊆ PathE p) : ∀ e ∈ E, e ∈ G.edgeSet :=
    fun _ he => p.walk.edges_subset_edgeSet (List.mem_toFinset.mp (hE he))
  obtain ⟨E, hE, hc, hcov⟩ | ht := trim p (eligible D F B)
  · refine ⟨⟨Pack.singles E (edges hE), ∅, empty_subset _, by simp, by simpa using hcap,
      by simp [load], (Pack.card_singles ..).trans (hc.trans (by decide)), ?_, ?_⟩⟩
    · simpa using hE
    · simpa using hcov
  · -- Request the path from the right end back to the left end.
    obtain ⟨t⟩ := ht
    obtain ⟨q, hq, h2, hL, hfresh, hmeet⟩ := route t.body.dst
      (t.subwalk.support_subset t.body.walk.end_mem_support) t.body.src
      (t.subwalk.support_subset t.body.walk.start_mem_support) t.right_mem t.left_mem t.distinct.symm
    have hcycle := close_paths t.body.isPath hq h2 fun z hz hb =>
      hmeet z hz (.inl (t.subwalk.support_subset hb))
    let C := q.edges.toFinset
    have hC : C ⊆ K := hfresh.trans sdiff_subset
    have hgood : Good G (PathE t.body ∪ C) := .inl ⟨_, t.body.walk.append q, hcycle, by
      simp [PathE, C, Walk.edges_append]⟩
    let S := Pack.singles t.fringe (edges t.fringe_sub)
    let R := Pack.single hgood
    have hsep : Disjoint S.used R.used := by
      simp only [S, R, Pack.used_singles, Pack.used_single]
      exact disjoint_union_right.mpr ⟨t.sep, hK.mono t.fringe_sub hC⟩
    obtain ⟨hcap', hcharge⟩ := connector_budget hq t.right_mem t.left_mem t.distinct.symm
      (fun z hz hD => hmeet z hz (.inr hD)) hcap
    have hbody : PathE t.body ⊆ PathE p := fun _ he =>
      List.mem_toFinset.mpr (t.subwalk.edges_subset (List.mem_toFinset.mp he))
    refine ⟨⟨S.join R hsep, C, hfresh, ?_, hcap', hcharge, ?_, ?_, ?_⟩⟩
    · exact q.edges.toFinset_card_le.trans (q.length_edges ▸ hL)
    · have hs : S.parts.card ≤ 2 := (Pack.card_singles ..).trans t.fringe_card
      have hr : R.parts.card = 1 := by simp [R]
      have := S.card_join R hsep
      omega
    · simp only [S, R, Pack.used_join, Pack.used_singles, Pack.used_single]
      exact union_subset (t.fringe_sub.trans subset_union_left) (union_subset_union hbody Subset.rfl)
    · intro e he hit
      simp only [S, R, Pack.used_join, Pack.used_singles, Pack.used_single]
      exact union_subset_union_right subset_union_left (t.covers e he hit)

end EG.Capped
