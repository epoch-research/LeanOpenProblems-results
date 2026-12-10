import Submission.EG.SingleSlots
import Submission.EG.Body

/-! # Closing the paths of one body color

The return word goes from the port at the *last* vertex back to the port
at the first. Its internal edges need not exhaust the induced reservoir.
-/
namespace EG.Single
open Arms Body Route

variable {S : VSet} {E : Edges} {U : Fin 3 → VSet}

private theorem close_partition (a : Allocation E S U) (i : Fin 3) {m : ℕ} (hm : m ≤ S.card)
    {p : Fin m → List ℕ} {x y : Fin m → ℕ} (d : PathPartition (a.body i) (S \ U i) x y p) :
    ∃ R ⊆ reserve a i, Cover (a.body i ∪ R) (m : ℝ) := by
  classical
  obtain ⟨cy, cx, sep⟩ := choose_copies i x y d.endpoint_load
  let l (j : Fin m) : Slot := (i,y j,cy j)
  let r (j : Fin m) : Slot := (i,x j,cx j)
  let K (j : Fin m) : Finset Slot := {l j, r j}
  have hx (j) : x j ∈ S \ U i := (d.valid j).vertices (List.mem_toFinset.mpr (List.mem_of_head? (d.valid j).first))
  have hy (j) : y j ∈ S \ U i := (d.valid j).vertices (List.mem_toFinset.mpr (List.mem_of_getLast? (d.valid j).last))
  have active (j) : l j ∈ slots S U ∧ r j ∈ slots S U := ⟨mem_slots.mpr (hy j), mem_slots.mpr (hx j)⟩
  have lc (j) : l j ∈ colorSlots S U i := Finset.mem_filter.mpr ⟨(active j).1, rfl⟩
  have rc (j) : r j ∈ colorSlots S U i := Finset.mem_filter.mpr ⟨(active j).2, rfl⟩
  have ks (j) : K j ⊆ colorSlots S U i := Finset.insert_subset (lc j) (Finset.singleton_subset_iff.mpr (rc j))
  let start (j : Fin m) := a.arms.port (l j)
  let stop (j : Fin m) := a.arms.port (r j)
  obtain ⟨q, hq, dq⟩ := (a.good i).route_finset Finset.univ (by simpa using hm) start stop
    (fun j _ => ⟨a.arms.z_mem (hy j) (cy j), a.arms.z_mem (hx j) (cx j)⟩)
    (fun v _ => a.arms.request_load_le_route Finset.univ l r (fun j _ => active j) (fun _ _ _ _ h => sep h) v)
  have path (j) := (hq j (Finset.mem_univ _)).1
  have ret (j) : ReturnPath (reserve a i) (U i) (x j) (y j) (start j) (stop j) (p j) (q j) := by
    refine ⟨{ path j with edges := (path j).edges.trans Finset.subset_union_right },
      Finset.sdiff_disjoint.mono_left (d.valid j).vertices, ?_, ?_⟩
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem (armEdge a.arms.port) (lc j))
    · rw [Sym2.eq_swap (a := stop j) (b := x j)]
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem (armEdge a.arms.port) (rc j))
  let A (j : Fin m) := (K j).image (armEdge a.arms.port)
  have sub (j) : A j ⊆ a.arms.edges := (Finset.image_subset_image (ks j)).trans (armPool_subset a.arms i)
  have mixed (j k) := (a.arms_disjoint_inside i).mono (sub j) (path k).edges
  let used (j : Fin m) := returnEdges (x j) (y j) (start j) (stop j) (q j)
  have formula (j) : used j = A j ∪ pathEdges (q j) := by
    simp only [used, returnEdges, A, K, Finset.image_insert, Finset.image_singleton]
    change {s(y j,start j), s(stop j,x j)} ∪ _ = {s(y j,start j), s(x j,stop j)} ∪ _
    rw [Sym2.eq_swap (a := stop j) (b := x j)]
  have disj : Pairwise fun j k => Disjoint (used j) (used k) := by
    intro j k hjk
    rw [formula j, formula k]
    exact disjoint_unions (arm_images_disjoint a.arms ((ks j).trans (Finset.filter_subset ..))
      ((ks k).trans (Finset.filter_subset ..)) (sep hjk)) (mixed j k) (mixed k j).symm
      (dq j (Finset.mem_univ _) k (Finset.mem_univ _) hjk)
  refine ⟨Finset.univ.biUnion used, Finset.biUnion_subset.mpr (fun j _ => (ret j).edges_subset), ?_⟩
  simpa only [Fintype.card_fin] using d.cover ret (body_disjoint_reserve a i i) (fun {_ _} h => disj h)

/-- Pay for precisely this body and the arms and internal edges actually
used in its returns, at one simple cycle per index of the path partition. -/
theorem close_color (a : Allocation E S U) (i : Fin 3) :
    ∃ m ≤ S.card, ∃ R ⊆ reserve a i, Cover (a.body i ∪ R) (m : ℝ) := by
  obtain ⟨m, hm, p, x, y, d⟩ := bounded_paths (a.body_on i)
  have hn := hm.trans (Finset.card_le_card (Finset.sdiff_subset : S \ U i ⊆ S))
  exact ⟨m, hn, close_partition a i hn d⟩

end EG.Single
