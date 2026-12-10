import Submission.Integration
import Submission.ChildBuckets

/-! # Dense child-bucket compression

Sample all the private buckets and control all residual collisions before
requesting any quotient partition. `Lift.Setup` then supplies the reduction
with its universal lift, and accounts for the saving in the order of the graph.
-/
namespace EG
noncomputable section
open Finset Hierarchy
variable {V : Type*} [Fintype V] [DecidableEq V] {E blue : Edges V} {S : Finset V}

/-- Compress the robust children using only `blue` for the private routers.
The order hypothesis is absolute and refers to `S`, not to the ambient type. -/
theorem exists_compressed (w : Cluster E S (logOrder S.card)) (hn : Child.threshold ≤ S.card)
    (hon : On E S) (hblue : blue ⊆ E)
    (cuts : ∀ K ∈ w.kids, Cut blue K (kappa (logOrder S.card)) ((w.s:ℝ)^20/4)) :
    Nonempty (Compressed w blue) := by
  let L := logOrder S.card
  let U := w.kids.biUnion id
  let R := S \ (w.C ∪ w.Y)
  have q := Child.bounds_at_threshold hn w.scale_lo w.scale_hi
  obtain ⟨ω,hrouter,hcheap⟩ := Child.choose_labels w q cuts
  let B := Child.buckets w.kids ω
  let bad := Child.badPairs E U R ω
  have hU : B.biUnion id = U := Child.buckets_union _ _
  have setup : Lift.Setup E S w.C w.Y B blue (degreeCap L w.s) := by
    refine ⟨hon,w.parent_sub,hblue,Child.buckets_disj _ _ w.disj,fun _ hQ => (Child.mem_buckets.mp hQ).1,?_,?_,?_⟩
    · intro Q hQ; obtain ⟨K,hK,i,rfl⟩ := (Child.mem_buckets.mp hQ).2
      exact (Random.sample_subset _ _ _).trans (w.child_sub K hK)
    · intro Q hQ; obtain ⟨K,hK,i,rfl⟩ := (Child.mem_buckets.mp hQ).2
      exact hrouter K hK i
    · rw [hU]; exact w.inside_deg
  obtain ⟨r⟩ := setup.reduce_pairs bad (by
    intro y hy Q hQ x hx z hz hne hxy hzy
    obtain ⟨K,hK,i,rfl⟩ := (Child.mem_buckets.mp hQ).2
    obtain ⟨hxK,hxi⟩ := Random.mem_sample.mp hx
    obtain ⟨hzK,hzi⟩ := Random.mem_sample.mp hz
    exact Child.badPairs_hit (mem_biUnion.mpr ⟨K,hK,hxK⟩) hy (mem_biUnion.mpr ⟨K,hK,hzK⟩) hne hxy hzy
      ((mem_singleton.mp hxi).trans (mem_singleton.mp hzi).symm))
  refine ⟨⟨B,bad.card,(Child.badPairs_card _ _ _ _).trans hcheap,setup.inside,r,?_⟩⟩
  apply setup.order_saving (Child.buckets_few _ _ w.disj (fun _ hK => q.child_size hK))
  rw [hU]; exact w.union_mass

end
end EG
